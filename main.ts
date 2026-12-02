// Nonogram solver: exact line solving (forward/backward DP) to a fixed point,
// then depth-first search branching on whole-line placements, with a
// work-based (node / line-solve) budget per puzzle. Deterministic: no clock,
// no randomness, fixed iteration orders. Written from the competition brief;
// the line DP is the standard forward/backward placement method.
//
// Grid cells: 0 unknown, 1 filled, 2 empty. main.ts is plain JavaScript in a
// .ts file (Node type-stripping runs it as-is).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// A placement count above this is treated as "too many to enumerate": the
// search then falls back to branching on a single cell.
const ENUM_CAP = 8192;
// Probing is only worthwhile while the grid still has a manageable number
// of unknowns: on the 60-70 puzzles line solving leaves ~all cells unknown
// and a probe pass moves nothing, so it is skipped there entirely.
const PROBE_MAX_UNKNOWN = 2500;
// Depth at which cell probing is applied (0 = root node, 1 = its children).
const PROBE_MAX_DEPTH = 1;
// Hard cap on search nodes per puzzle (a second, work-independent bound).
const NODE_BUDGET = 60000;

class BudgetOut extends Error {
  constructor() { super('budget'); }
}

class Solver {
  constructor(p) {
    this.W = p.W;
    this.H = p.H;
    this.rows = p.rows;
    this.cols = p.cols;
    this.maxL = Math.max(p.W, p.H);
    let maxK = 0;
    for (const c of p.rows) if (c.length > maxK) maxK = c.length;
    for (const c of p.cols) if (c.length > maxK) maxK = c.length;
    this.maxK = maxK;
    const L = this.maxL, K = this.maxK;
    this.prefF = new Int32Array(L + 1);
    this.prefE = new Int32Array(L + 1);
    // fwd[j*(L+1)+i]: first j blocks fit in [0,i). bwd[j*(L+1)+i]: blocks
    // j..k-1 fit in [i,L). cnt: same shape, placement counts (capped).
    this.fwd = new Uint8Array((K + 1) * (L + 1));
    this.bwd = new Uint8Array((K + 1) * (L + 1));
    this.cnt = new Float64Array((K + 1) * (L + 1));
    this.fillMark = new Int32Array(L + 1);
    this.tmpLine = new Int8Array(L);
    this.outLine = new Int8Array(L);
    this.work = 0; // line solves performed
    this.nodes = 0; // search nodes visited
    this.budget = Infinity;
    this.probeTrials = 0;
    // Reusable scratch for probing trials (avoids a grid copy per trial).
    this.trialA = new Int8Array(p.W * p.H);
    this.trialB = new Int8Array(p.W * p.H);
    this.drScratch = new Uint8Array(p.H);
    this.dcScratch = new Uint8Array(p.W);
  }

  // Fill prefix sums of FILLED / EMPTY for a line.
  prefix(line) {
    const L = line.length;
    const pf = this.prefF, pe = this.prefE;
    pf[0] = 0; pe[0] = 0;
    for (let i = 0; i < L; i++) {
      pf[i + 1] = pf[i] + (line[i] === FILLED ? 1 : 0);
      pe[i + 1] = pe[i] + (line[i] === EMPTY ? 1 : 0);
    }
  }

  // Forward/backward feasibility DP for (line, clue). Returns false when no
  // placement fits. Leaves fwd/bwd tables filled for the caller.
  lineDP(line, clue) {
    const L = line.length, k = clue.length;
    this.prefix(line);
    const pf = this.prefF, pe = this.prefE;
    const W1 = L + 1;
    const fwd = this.fwd, bwd = this.bwd;
    for (let i = 0; i <= L; i++) fwd[i] = pf[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      fwd[base] = 0;
      for (let i = 1; i <= L; i++) {
        let ok = 0;
        if (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
        else {
          const s = i - len;
          if (s >= 0 && pe[i] - pe[s] === 0) {
            if (j === 1) ok = fwd[s];
            else if (s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1] === 1) ok = 1;
          }
        }
        fwd[base + i] = ok;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    for (let i = 0; i <= L; i++) bwd[k * W1 + i] = pf[L] - pf[i] === 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W1;
      bwd[base + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let ok = 0;
        if (line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
        else {
          const e = i + len;
          if (e <= L && pe[e] - pe[i] === 0) {
            if (j === k - 1) ok = bwd[k * W1 + e];
            else if (e < L && line[e] !== FILLED && bwd[(j + 1) * W1 + e + 1] === 1) ok = 1;
          }
        }
        bwd[base + i] = ok;
      }
    }
    return true;
  }

  // Solve one line exactly: write the cells forced in every consistent
  // placement into `out` (UNKNOWN where placements disagree). False =
  // contradiction. `line` and `out` are Int8Array views of length L.
  solveLine(line, clue, out) {
    const L = line.length, k = clue.length;
    if (!this.lineDP(line, clue)) return false;
    const W1 = L + 1;
    const fwd = this.fwd, bwd = this.bwd;
    const fm = this.fillMark;
    for (let i = 0; i <= L; i++) fm[i] = 0;
    const pe = this.prefE;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (pe[s + len] - pe[s] !== 0) continue;
        const left = j === 0 ? fwd[s] === 1 : (s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1);
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1 ? bwd[k * W1 + e] === 1 : (e < L && line[e] !== FILLED && bwd[(j + 1) * W1 + e + 1] === 1);
        if (!right) continue;
        fm[s]++; fm[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fm[c];
      const canF = run > 0;
      let canE = 0;
      if (line[c] !== FILLED) {
        for (let j = 0; j <= k; j++) {
          if (fwd[j * W1 + c] === 1 && bwd[j * W1 + c + 1] === 1) { canE = 1; break; }
        }
      }
      if (!canF && !canE) return false;
      out[c] = canF && !canE ? FILLED : (!canF && canE ? EMPTY : UNKNOWN);
      if (line[c] !== UNKNOWN && out[c] !== line[c]) {
        // A known cell must stay as it is (canF/canE above guarantee this,
        // but keep the invariant explicit).
        out[c] = line[c];
      }
    }
    return true;
  }

  // Number of placements of (line, clue) consistent with the known cells,
  // capped at cap (returns cap+1 when the true count exceeds cap). Counts as
  // one unit of work, like a line solve (same DP cost).
  countPlacements(line, clue, cap) {
    if (++this.work > this.budget) throw new BudgetOut();
    const L = line.length, k = clue.length;
    this.prefix(line);
    const pf = this.prefF, pe = this.prefE;
    const W1 = L + 1;
    const cnt = this.cnt;
    for (let i = 0; i <= L; i++) cnt[i] = pf[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      cnt[base] = 0;
      for (let i = 1; i <= L; i++) {
        let v = 0;
        if (line[i - 1] !== FILLED) v = cnt[base + i - 1];
        const s = i - len;
        if (s >= 0 && pe[i] - pe[s] === 0) {
          if (j === 1) v += cnt[s];
          else if (s >= 1 && line[s - 1] !== FILLED) v += cnt[(j - 1) * W1 + s - 1];
        }
        cnt[base + i] = v > cap ? cap + 1 : v;
      }
    }
    return cnt[k * W1 + L];
  }

  // All placements of (line, clue) consistent with known cells, as an array
  // of Int8Array(L) with FILLED/EMPTY everywhere. Assumes count <= cap.
  // Uses the fwd/bwd tables from lineDP for pruning.
  enumeratePlacements(line, clue) {
    const L = line.length, k = clue.length;
    if (!this.lineDP(line, clue)) return [];
    const W1 = L + 1;
    const fwd = this.fwd, bwd = this.bwd;
    const pe = this.prefE, pf = this.prefF;
    const out = [];
    const cur = new Int8Array(L).fill(EMPTY);
    const rec = (j, pos) => {
      if (j === k) {
        // pos is one past the end of the last block (or 0 when k === 0);
        // the cells after the last block must hold no FILLED cell.
        const from = pos > 0 ? pos - 1 : 0;
        if (pf[L] - pf[from] === 0) out.push(cur.slice());
        return;
      }
      const len = clue[j];
      for (let s = pos; s + len <= L; s++) {
        if (pe[s + len] - pe[s] !== 0) continue;
        if (pf[s] - pf[pos] !== 0) continue; // cells [pos,s) must be emptyable
        const left = j === 0 ? fwd[s] === 1 : (s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1);
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1 ? bwd[k * W1 + e] === 1 : (e < L && line[e] !== FILLED && bwd[(j + 1) * W1 + e + 1] === 1);
        if (!right) continue;
        for (let c = s; c < e; c++) cur[c] = FILLED;
        rec(j + 1, e + 1);
        for (let c = s; c < e; c++) cur[c] = EMPTY;
      }
    };
    rec(0, 0);
    return out;
  }

  // Line solving to a fixed point on `grid` (mutated). Dirty tracking: only
  // lines that changed are re-solved. Returns 'solved' | 'stuck' |
  // 'contradiction'. Throws BudgetOut when the work budget is spent.
  // dirtyRows/dirtyCols (Uint8Array) optionally seed which lines to process.
  propagate(grid, dirtyRows = null, dirtyCols = null) {
    const W = this.W, H = this.H;
    const rowDirty = dirtyRows || new Uint8Array(H).fill(1);
    const colDirty = dirtyCols || new Uint8Array(W).fill(1);
    const out = this.outLine, tmp = this.tmpLine;
    for (let more = true; more;) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        const base = y * W;
        for (let x = 0; x < W; x++) if (grid[base + x] === UNKNOWN) unknown++;
        if (unknown === 0) continue;
        if (++this.work > this.budget) throw new BudgetOut();
        const line = grid.subarray(base, base + W);
        if (!this.solveLine(line, this.rows[y], out)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (out[x] !== line[x]) {
            grid[base + x] = out[x];
            colDirty[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          tmp[y] = grid[y * W + x];
          if (tmp[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > this.budget) throw new BudgetOut();
        if (!this.solveLine(tmp.subarray(0, H), this.cols[x], out)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (out[y] !== tmp[y]) {
            grid[y * W + x] = out[y];
            rowDirty[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  verify(grid) {
    const W = this.W, H = this.H;
    const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let y = 0; y < H; y++) {
      if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), this.rows[y])) return false;
    }
    const col = new Int8Array(H);
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
      if (!same(lineClue(col), this.cols[x])) return false;
    }
    return true;
  }

  // Trial: set cell to value in a scratch grid, propagate (dirty only its
  // row/col). Returns {status, grid} where grid is a reusable scratch buffer
  // (consumed before the next trial overwrites it).
  trial(grid, cell, value, scratch) {
    scratch.set(grid);
    scratch[cell] = value;
    const W = this.W, H = this.H;
    const dr = this.drScratch, dc = this.dcScratch;
    dr.fill(0); dc.fill(0);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    this.probeTrials++;
    const status = this.propagate(scratch, dr, dc);
    return { status, grid: scratch };
  }

  // Cell probing on a stuck grid (mutated): try every unknown cell both ways;
  // a value that contradicts is ruled out; cells both trials agree on are
  // set. Returns 'solved' | 'stuck' | 'contradiction'. Throws BudgetOut.
  // The full-grid intersection scan per probed cell is charged to the work
  // budget (it dominates the cost when the grid is mostly unknown).
  probe(grid) {
    const W = this.W, H = this.H;
    const scanCost = (grid.length >> 10) + 1;
    for (let pass = 0; pass < 4; pass++) {
      let moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        this.work += scanCost;
        if (this.work > this.budget) throw new BudgetOut();
        const a = this.trial(grid, cell, FILLED, this.trialA);
        if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
        const b = this.trial(grid, cell, EMPTY, this.trialB);
        if (b.status === 'solved') { grid.set(b.grid); return 'solved'; }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          const s = this.propagate(grid);
          if (s !== 'stuck') return s;
          moved = true;
          continue;
        }
        if (b.status === 'contradiction') {
          grid.set(a.grid);
          const s = this.propagate(grid);
          if (s !== 'stuck') return s;
          moved = true;
          continue;
        }
        // Both stuck: adopt the cells both trials agree on.
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          const s = this.propagate(grid);
          if (s !== 'stuck') return s;
          moved = true;
        }
      }
      if (!moved) return 'stuck';
    }
    return 'stuck';
  }

  // Choose the branch line: the row/column with unknowns and the fewest
  // consistent placements (>1). Returns {row:boolean, index, placements} or
  // {cell} when every line has too many placements to enumerate.
  chooseBranch(grid) {
    const W = this.W, H = this.H;
    let best = null; // {row, index, count}
    let bestCellLine = null; // {row, index, unknowns} for the fallback
    const consider = (line, clue, isRow, index) => {
      let unknowns = 0;
      for (let i = 0; i < line.length; i++) if (line[i] === UNKNOWN) unknowns++;
      if (unknowns === 0) return;
      if (!bestCellLine || unknowns < bestCellLine.unknowns) {
        bestCellLine = { row: isRow, index, unknowns };
      }
      const count = this.countPlacements(line, clue, ENUM_CAP);
      if (count <= 1) return; // cannot happen after a fixpoint; ignore
      if (!best || count < best.count) best = { row: isRow, index, count };
    };
    for (let y = 0; y < H; y++) consider(grid.subarray(y * W, (y + 1) * W), this.rows[y], true, y);
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) this.tmpLine[y] = grid[y * W + x];
      consider(this.tmpLine.subarray(0, H), this.cols[x], false, x);
    }
    if (best && best.count <= ENUM_CAP) {
      let line;
      if (best.row) line = grid.subarray(best.index * W, (best.index + 1) * W);
      else {
        for (let y = 0; y < H; y++) this.tmpLine[y] = grid[y * W + best.index];
        line = this.tmpLine.subarray(0, H);
      }
      const clue = best.row ? this.rows[best.index] : this.cols[best.index];
      const placements = this.enumeratePlacements(line, clue);
      if (placements.length > 0) return { row: best.row, index: best.index, placements };
    }
    // Fallback: branch on the first unknown cell of the least-unknown line.
    if (bestCellLine) {
      const { row, index } = bestCellLine;
      if (row) {
        for (let x = 0; x < W; x++) {
          if (grid[index * W + x] === UNKNOWN) return { cell: index * W + x };
        }
      } else {
        for (let y = 0; y < H; y++) {
          if (grid[y * W + index] === UNKNOWN) return { cell: y * W + index };
        }
      }
    }
    return null;
  }

  applyPlacement(grid, branch, placement) {
    const W = this.W, H = this.H;
    if (branch.row) {
      grid.set(placement, branch.index * W);
    } else {
      for (let y = 0; y < H; y++) grid[y * W + branch.index] = placement[y];
    }
  }

  // Depth-first search. `grid` is owned by this call (mutated). Returns a
  // solved grid or null. Throws BudgetOut when the work budget is spent.
  dfs(grid, depth) {
    if (++this.nodes > NODE_BUDGET) throw new BudgetOut();
    const status = this.propagate(grid);
    if (status === 'contradiction') return null;
    if (status === 'solved') return grid;
    if (depth <= PROBE_MAX_DEPTH) {
      let unknowns = 0;
      for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknowns++;
      if (unknowns <= PROBE_MAX_UNKNOWN) {
        const ps = this.probe(grid);
        if (ps === 'contradiction') return null;
        if (ps === 'solved') return grid;
      }
    }
    const branch = this.chooseBranch(grid);
    if (!branch) return null;
    if (branch.placements) {
      for (const pl of branch.placements) {
        const g2 = grid.slice();
        this.applyPlacement(g2, branch, pl);
        const r = this.dfs(g2, depth + 1);
        if (r) return r;
      }
      return null;
    }
    for (const v of [FILLED, EMPTY]) {
      const g2 = grid.slice();
      g2[branch.cell] = v;
      const r = this.dfs(g2, depth + 1);
      if (r) return r;
    }
    return null;
  }

  // Solve one puzzle. Returns {grid, solved}.
  solvePuzzle(budget) {
    this.budget = budget;
    this.work = 0;
    this.nodes = 0;
    this.probeTrials = 0;
    const W = this.W, H = this.H;
    const grid = new Int8Array(W * H);
    // Keep a propagated-only partial grid as the fallback answer.
    let partial = null;
    try {
      const g0 = new Int8Array(W * H);
      const s0 = this.propagate(g0);
      partial = g0;
      if (s0 === 'solved') return { grid: g0, solved: true };
      if (s0 === 'contradiction') return { grid: g0, solved: false };
    } catch (e) {
      if (!(e instanceof BudgetOut)) throw e;
      partial = grid;
      return { grid: partial, solved: false };
    }
    try {
      const solved = this.dfs(grid, 0);
      if (solved) return { grid: solved, solved: true };
    } catch (e) {
      if (!(e instanceof BudgetOut)) throw e;
    }
    return { grid: partial || grid, solved: false };
  }
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => {
    const t = l.trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = [], cols = [];
  for (let y = 0; y < H; y++) rows.push(clue(lines[1 + y] || '0'));
  for (let x = 0; x < W; x++) cols.push(clue(lines[1 + H + x] || '0'));
  return { W, H, rows, cols };
}

function gridText(p, grid) {
  const lines = [];
  for (let y = 0; y < p.H; y++) {
    let s = '';
    for (let x = 0; x < p.W; x++) s += grid[y * p.W + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

// Work budget (line solves) per puzzle, by area: small puzzles need little,
// large ones get a big share. The total stays far below the 60 s wall on
// the practice set (measured), and the budget is work-based, so two runs
// always produce identical bytes.
function budgetFor(p) {
  const area = p.W * p.H;
  if (area <= 700) return 60000;
  if (area <= 1200) return 150000;
  if (area <= 2200) return 300000;
  // The 60-70 puzzles are not solved by line solving + probing even at
  // 1.2M work (measured: kit reference fails at 2M work too), so they get a
  // small budget and fail fast with a valid partial grid instead of burning
  // the whole wall budget.
  return 50000;
}

const DEBUG = process.env.NONOGRAM_DEBUG === '1';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(puzzle);
  const budget = budgetFor(puzzle);
  const { grid, solved } = solver.solvePuzzle(budget);
  if (DEBUG) {
    process.stderr.write(
      `${id} ${puzzle.W}x${puzzle.H} solved=${solved} work=${solver.work} nodes=${solver.nodes} probes=${solver.probeTrials} budget=${budget}\n`,
    );
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
