[![make.fun](https://make.fun/badge/slug/nonogram-solver-01-run-20261202)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![make.fun](https://make.fun/badge/rank/travallgar1122)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![make.fun](https://make.fun/badge/reward/nonogram-solver-01-run-20261202)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# nonogram-solver-01-run-20261202

A nonogram solver for the [make.fun bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202).
One program answers 10 puzzles (`main.ts`, Node 22, no dependencies, no
network): it reads `/input/<id>/puzzle.txt` and writes
`/output/<id>/solution.txt` for every instance.

## How it works

- **Line solver:** for each row and column, a forward/backward dynamic
  program over the block placements consistent with the cells already
  known; cells identical in every consistent placement are forced. Rows
  and columns are re-solved (dirty-line tracking) until a fixed point.
- **Cell probing:** at shallow search depths, every unknown cell is tried
  both ways with the line solver; a value that contradicts is ruled out,
  and cells both trials agree on are set.
- **Search:** when line solving + probing stall, the search branches on a
  whole line: it picks the row/column with the fewest consistent
  placements and tries each placement in turn (depth-first, with full
  propagation after each choice), falling back to single-cell branching
  when a line has too many placements to enumerate.
- **Budget:** all work is counted in line solves (plus placement counting
  and probing scans), never wall-clock time, so two runs are
  byte-identical. Each puzzle gets a work budget by area; when a puzzle's
  budget is spent, a format-valid partial grid (unknown cells as `.`) is
  returned so every instance is always answered.

## Practice results

On the kit practice set: **score 600,000 (6/10 solved: i001–i006)**,
passed=1, wall ~11 s. The four 60–70 puzzles (i007–i010) are not solved by
this approach: line solving leaves ~all cells unknown there (verified
identical to the kit's own line solver), the smallest line has ~350,000
consistent placements, and the kit's reference search also finds no
solution there within 2M line solves. They are answered with valid
partial grids within a small fail-fast budget.

## Implementation notes

Written from scratch from the competition brief (standard forward/backward
placement DP); no kit or baseline code was copied, so there is no NOTICE
file. Deterministic: no clock reads, no unseeded randomness, fixed
iteration orders.
