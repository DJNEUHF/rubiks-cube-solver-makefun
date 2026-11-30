# rubiks-cube-solver-makefun

Deterministic Kociemba two-phase Rubik's Cube solver in TypeScript, for the make.fun bounty "Build the best Rubik's Cube solver, 29 November 2026" (https://make.fun/bounty/rubiks-cube-solver-01-run-20261129).

`main.ts` reads `/input/<id>/cube.txt` (a 54-letter facelet string, Kociemba order) and writes `/output/<id>/solution.txt` (moves separated by whitespace). It generates its twist/flip/slice and corner/edge pruning tables at startup, then searches phase 1 and phase 2 with IDA*, trying moves in heuristic order. No dependencies, no network, no randomness; the same input always gives the same output.

Self-test: `node main.ts selftest` (Node 22). Also tested in GitHub Actions (see the Actions tab).
