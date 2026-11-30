// Rubik's Cube solver for make.fun bounty rubiks-cube-solver-01-run-20261129
// Deterministic Kociemba two-phase solver, TypeScript only, no dependencies,
// no network, no randomness. Run: node /bot/main.ts  (reads /input/<id>/cube.txt,
// writes /output/<id>/solution.txt). Self-test: node main.ts selftest
import * as fs from "node:fs";
import * as path from "node:path";

type Cube = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const MOVE_NAMES = ["U","U2","U'","R","R2","R'","F","F2","F'","D","D2","D'","L","L2","L'","B","B2","B'"];
const FACE_OF_MOVE = [0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5];
// Kociemba move tables, one clockwise quarter turn of each face (U,R,F,D,L,B).
const CP = [[3,0,1,2,4,5,6,7],[4,1,2,0,7,5,6,3],[1,5,2,3,0,4,6,7],[0,1,2,3,5,6,7,4],[0,2,6,3,4,1,5,7],[0,1,3,7,4,5,2,6]];
const CO = [[0,0,0,0,0,0,0,0],[2,0,0,1,1,0,0,2],[1,2,0,0,2,1,0,0],[0,0,0,0,0,0,0,0],[0,1,2,0,0,2,1,0],[0,0,1,2,0,0,2,1]];
const EP = [[3,0,1,2,4,5,6,7,8,9,10,11],[8,1,2,3,11,5,6,7,4,9,10,0],[0,9,2,3,4,8,6,7,1,5,10,11],[0,1,2,3,5,6,7,4,8,9,10,11],[0,1,10,3,4,5,9,7,8,2,6,11],[0,1,2,11,4,5,6,10,8,9,3,7]];
const EO = [[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1,0,0,1,1]];
const CORNER_FACELET = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const EDGE_FACELET = [[5,10],[7,19],[3,37],[1,46],[32,16],[34,25],[30,43],[28,52],[23,12],[21,41],[50,39],[48,14]];
const CORNER_COLOR = [["U","R","F"],["U","F","L"],["U","L","B"],["U","B","R"],["D","F","R"],["D","L","F"],["D","B","L"],["D","R","B"]];
const EDGE_COLOR = [["U","R"],["U","F"],["U","L"],["U","B"],["D","R"],["D","F"],["D","L"],["D","B"],["F","R"],["F","L"],["B","L"],["B","R"]];
const SOLVED_FACELETS = "UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB";
const FACT = [1,1,2,6,24,120,720,5040,40320];
const BINOM = [[1],[1,1],[1,2,1],[1,3,3,1],[1,4,6,4,1],[1,5,10,10,5,1],[1,6,15,20,15,6,1],[1,7,21,35,35,21,7,1],[1,8,28,56,70,56,28,8,1],[1,9,36,84,126,126,84,36,9,1],[1,10,45,120,210,252,210,120,45,10,1],[1,11,55,165,330,462,462,330,165,55,11,1],[1,12,66,220,495,792,924,792,495,220,66,12,1]];
function solvedCube(): Cube { return { cp: [0,1,2,3,4,5,6,7], co: [0,0,0,0,0,0,0,0], ep: [0,1,2,3,4,5,6,7,8,9,10,11], eo: [0,0,0,0,0,0,0,0,0,0,0,0] }; }
function cloneCube(c: Cube): Cube { return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() }; }
function applyBase(c: Cube, face: number): Cube {
  const cp: number[] = new Array(8); const co: number[] = new Array(8);
  const ep: number[] = new Array(12); const eo: number[] = new Array(12);
  for (let i = 0; i < 8; i++) { const s = CP[face][i]; cp[i] = c.cp[s]; co[i] = (c.co[s] + CO[face][i]) % 3; }
  for (let i = 0; i < 12; i++) { const s = EP[face][i]; ep[i] = c.ep[s]; eo[i] = c.eo[s] ^ EO[face][i]; }
  return { cp, co, ep, eo };
}
function applyMove(c: Cube, move: number): Cube {
  const face = FACE_OF_MOVE[move]; const times = (move % 3) + 1;
  let out = c;
  for (let i = 0; i < times; i++) out = applyBase(out, face);
  return out;
}
function moveIndex(name: string): number { const i = MOVE_NAMES.indexOf(name); if (i < 0) throw new Error("bad move " + name); return i; }
function applyMoveString(c: Cube, s: string): Cube {
  let out = c;
  for (const tok of s.trim().split(/\s+/).filter(Boolean)) out = applyMove(out, moveIndex(tok));
  return out;
}
function invertMoveString(s: string): string {
  return s.trim().split(/\s+/).filter(Boolean).reverse().map((tok) => tok.endsWith("'") ? tok.slice(0, -1) : tok.endsWith("2") ? tok : tok + "'").join(" ");
}
function isSolved(c: Cube): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function faceletToCubie(s: string): Cube {
  const cp: number[] = new Array(8).fill(0); const co: number[] = new Array(8).fill(0);
  const ep: number[] = new Array(12).fill(0); const eo: number[] = new Array(12).fill(0);
  for (let i = 0; i < 8; i++) {
    const cols = [s[CORNER_FACELET[i][0]], s[CORNER_FACELET[i][1]], s[CORNER_FACELET[i][2]]];
    let j = -1;
    for (let k = 0; k < 8; k++) { const cc = CORNER_COLOR[k]; if (cols.includes(cc[0]) && cols.includes(cc[1]) && cols.includes(cc[2])) { j = k; break; } }
    if (j < 0) throw new Error("bad corner at " + i);
    cp[i] = j;
    co[i] = s[CORNER_FACELET[i][0]] === CORNER_COLOR[j][0] ? 0 : s[CORNER_FACELET[i][1]] === CORNER_COLOR[j][0] ? 1 : 2;
  }
  for (let i = 0; i < 12; i++) {
    const cols = [s[EDGE_FACELET[i][0]], s[EDGE_FACELET[i][1]]];
    let j = -1;
    for (let k = 0; k < 12; k++) { const ec = EDGE_COLOR[k]; if (cols.includes(ec[0]) && cols.includes(ec[1])) { j = k; break; } }
    if (j < 0) throw new Error("bad edge at " + i);
    ep[i] = j;
    eo[i] = s[EDGE_FACELET[i][0]] === EDGE_COLOR[j][0] ? 0 : 1;
  }
  return { cp, co, ep, eo };
}
function cubieToFacelet(c: Cube): string {
  const f: string[] = SOLVED_FACELETS.split("");
  for (let i = 0; i < 8; i++) for (let k = 0; k < 3; k++) f[CORNER_FACELET[i][(k + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][k];
  for (let i = 0; i < 12; i++) for (let k = 0; k < 2; k++) f[EDGE_FACELET[i][(k + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][k];
  return f.join("");
}
function twistIdx(c: Cube): number { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; }
function flipIdx(c: Cube): number { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + c.eo[i]; return t; }
function sliceMask(c: Cube): number { let m = 0; for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) m |= (1 << i); return m; }
function binom(n: number, k: number): number { if (k < 0 || k > n || n < 0) return 0; return BINOM[n][k]; }
function sliceIdxFromMask(mask: number): number {
  const pos: number[] = []; for (let i = 0; i < 12; i++) if (mask & (1 << i)) pos.push(i);
  if (pos.length !== 4) return -1;
  return binom(pos[0], 1) + binom(pos[1], 2) + binom(pos[2], 3) + binom(pos[3], 4);
}
function sliceMaskFromIdx(idx: number): number {
  let rem = idx; const pos: number[] = [];
  for (let k = 3; k >= 0; k--) { let p = k; while (p < 12 && binom(p + 1, k + 1) <= rem) p++; pos.push(p); rem -= binom(p, k + 1); }
  pos.sort((a, b) => a - b);
  let mask = 0; for (const p of pos) mask |= (1 << p); return mask;
}
function permIdx(p: number[], n: number): number {
  let idx = 0;
  for (let i = 0; i < n; i++) { let cnt = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++; idx += cnt * FACT[n - 1 - i]; }
  return idx;
}
function decodePerm(idx: number, n: number): number[] {
  const avail: number[] = []; for (let i = 0; i < n; i++) avail.push(i);
  const out: number[] = [];
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const q = Math.floor(idx / f); idx -= q * f; out.push(avail.splice(q, 1)[0]); }
  return out;
}
function decodeTwist(t: number): number[] {
  const co: number[] = new Array(8).fill(0); let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = Math.floor(t / 3); }
  co[7] = (3 - (sum % 3)) % 3; return co;
}
function decodeFlip(t: number): number[] {
  const eo: number[] = new Array(12).fill(0); let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = t % 2; sum += eo[i]; t = Math.floor(t / 2); }
  eo[11] = sum % 2; return eo;
}
// Coordinate move tables, generated from the cubie move tables.
let TWIST_MOVE: number[][] = []; let FLIP_MOVE: number[][] = []; let SLICE_MOVE: number[][] = [];
let CORNER_MOVE: number[][] = []; let EDGEUD_MOVE: number[][] = []; let SLICE_IDX_MOVE: number[][] = [];
let TWIST_PRUN: Int16Array = new Int16Array(0); let FLIP_PRUN: Int16Array = new Int16Array(0);
let SLICE_PRUN: Int16Array = new Int16Array(0); let CORNER_PRUN: Int16Array = new Int16Array(0); let EDGEUD_PRUN: Int16Array = new Int16Array(0);
let SLICE_TWIST_PRUN: Int16Array = new Int16Array(0);
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
function buildPrun(size: number, moveTable: number[][], goal: number): Int16Array {
  const prun = new Int16Array(size).fill(-1); prun[goal] = 0;
  const q: number[] = [goal]; let head = 0;
  while (head < q.length) {
    const cur = q[head++]; const d = prun[cur];
    for (let m = 0; m < moveTable[cur].length; m++) { const nx = moveTable[cur][m]; if (nx >= 0 && prun[nx] < 0) { prun[nx] = d + 1; q.push(nx); } }
  }
  return prun;
}
function buildSliceTwistPrun(): Int16Array {
  const size = 495 * 2187; const prun = new Int16Array(size).fill(-1);
  const goal = 494 * 2187 + 0; prun[goal] = 0;
  const q: number[] = [goal]; let head = 0;
  while (head < q.length) {
    const cur = q[head++]; const d = prun[cur];
    const sIdx = Math.floor(cur / 2187); const tIdx = cur % 2187;
    for (let m = 0; m < 18; m++) {
      const ns = SLICE_IDX_MOVE[sIdx][m]; const nt = TWIST_MOVE[tIdx][m];
      if (ns < 0 || nt < 0) continue;
      const nx = ns * 2187 + nt;
      if (prun[nx] < 0) { prun[nx] = d + 1; q.push(nx); }
    }
  }
  return prun;
}
function buildTables(): void {
  if (TWIST_MOVE.length) return;
  for (let t = 0; t < 2187; t++) {
    const row: number[] = []; const base = solvedCube(); base.co = decodeTwist(t);
    for (let m = 0; m < 18; m++) row.push(twistIdx(applyMove(base, m)));
    TWIST_MOVE.push(row);
  }
  for (let t = 0; t < 2048; t++) {
    const row: number[] = []; const base = solvedCube(); base.eo = decodeFlip(t);
    for (let m = 0; m < 18; m++) row.push(flipIdx(applyMove(base, m)));
    FLIP_MOVE.push(row);
  }
  for (let mask = 0; mask < 4096; mask++) {
    const row: number[] = []; const base = solvedCube();
    base.ep = [0,1,2,3,4,5,6,7,8,9,10,11];
    const slicePos: number[] = []; const otherPos: number[] = [];
    for (let i = 0; i < 12; i++) (mask & (1 << i) ? slicePos : otherPos).push(i);
    if (slicePos.length === 4) { for (let k = 0; k < 4; k++) base.ep[slicePos[k]] = 8 + k; for (let k = 0; k < 8; k++) base.ep[otherPos[k]] = k; }
    for (let m = 0; m < 18; m++) row.push(slicePos.length === 4 ? sliceMask(applyMove(base, m)) : -1);
    SLICE_MOVE.push(row);
  }
  for (let idx = 0; idx < 495; idx++) {
    const row: number[] = []; const mask = sliceMaskFromIdx(idx);
    for (let m = 0; m < 18; m++) row.push(sliceIdxFromMask(SLICE_MOVE[mask][m]));
    SLICE_IDX_MOVE.push(row);
  }
  for (let p = 0; p < 40320; p++) {
    const rowC: number[] = []; const rowE: number[] = [];
    const base = solvedCube(); base.cp = decodePerm(p, 8); base.ep = decodePerm(p, 8).concat([8,9,10,11]);
    for (const m of P2_MOVES) { const nc = applyMove(base, m); rowC.push(permIdx(nc.cp, 8)); rowE.push(permIdx(nc.ep.slice(0, 8), 8)); }
    CORNER_MOVE.push(rowC); EDGEUD_MOVE.push(rowE);
  }
  TWIST_PRUN = buildPrun(2187, TWIST_MOVE, 0);
  FLIP_PRUN = buildPrun(2048, FLIP_MOVE, 0);
  SLICE_PRUN = buildPrun(4096, SLICE_MOVE, 3840);
  CORNER_PRUN = buildPrun(40320, CORNER_MOVE, 0);
  EDGEUD_PRUN = buildPrun(40320, EDGEUD_MOVE, 0);
  SLICE_TWIST_PRUN = buildSliceTwistPrun();
}
function phase1Heuristic(c: Cube): number {
  const tw = twistIdx(c); const fl = flipIdx(c); const mask = sliceMask(c); const sIdx = sliceIdxFromMask(mask);
  let h = Math.max(TWIST_PRUN[tw], FLIP_PRUN[fl], SLICE_PRUN[mask]);
  if (sIdx >= 0) h = Math.max(h, SLICE_TWIST_PRUN[sIdx * 2187 + tw]);
  return h;
}
function phase2Heuristic(c: Cube): number {
  return Math.max(CORNER_PRUN[permIdx(c.cp, 8)], EDGEUD_PRUN[permIdx(c.ep.slice(0, 8), 8)]);
}
const NODE_LIMIT = 900000;
let nodesUsed = 0;
let DEBUG_INFO: { h0: number; p1Bound: number; p1Nodes: number; p1Sols: number; p2H: number; p2Bound: number; p2Nodes: number } = { h0: -1, p1Bound: -1, p1Nodes: 0, p1Sols: 0, p2H: -1, p2Bound: -1, p2Nodes: 0 };
function oppFace(f: number): number { return (f + 3) % 6; }
function dfsPhase1(cube: Cube, depth: number, bound: number, prevMove: number, path: number[], out: number[][]): void {
  if (out.length >= 1 || nodesUsed > NODE_LIMIT) return;
  const h = phase1Heuristic(cube);
  if (h === 0) { out.push(path.slice()); return; }
  if (depth + h > bound || depth >= bound) return;
  const cands: { m: number; cube: Cube; h: number }[] = [];
  for (let m = 0; m < 18; m++) {
    const face = FACE_OF_MOVE[m];
    if (prevMove >= 0) { const pf = FACE_OF_MOVE[prevMove]; if (face === pf) continue; if (face === oppFace(pf) && m < prevMove) continue; }
    const nc = applyMove(cube, m); cands.push({ m, cube: nc, h: phase1Heuristic(nc) });
  }
  cands.sort((a, b) => (a.h - b.h) || (a.m - b.m));
  for (const cand of cands) {
    nodesUsed++;
    path.push(cand.m); dfsPhase1(cand.cube, depth + 1, bound, cand.m, path, out); path.pop();
    if (out.length >= 1 || nodesUsed > NODE_LIMIT) return;
  }
}
function dfsPhase2(cube: Cube, depth: number, bound: number, prevMove: number, path: number[], out: number[][]): void {
  if (out.length >= 1 || nodesUsed > NODE_LIMIT) return;
  const h = phase2Heuristic(cube);
  if (h === 0) { if (isSolved(cube)) out.push(path.slice()); return; }
  if (depth + h > bound || depth >= bound) return;
  const cands: { m: number; cube: Cube; h: number }[] = [];
  for (let i = 0; i < P2_MOVES.length; i++) {
    const m = P2_MOVES[i]; const face = FACE_OF_MOVE[m];
    if (prevMove >= 0) { const pf = FACE_OF_MOVE[prevMove]; if (face === pf) continue; if (face === oppFace(pf) && m < prevMove) continue; }
    const nc = applyMove(cube, m); cands.push({ m, cube: nc, h: phase2Heuristic(nc) });
  }
  cands.sort((a, b) => (a.h - b.h) || (a.m - b.m));
  for (const cand of cands) {
    nodesUsed++;
    path.push(cand.m); dfsPhase2(cand.cube, depth + 1, bound, cand.m, path, out); path.pop();
    if (out.length >= 1 || nodesUsed > NODE_LIMIT) return;
  }
}
function simplify(moves: number[]): number[] {
  const out: number[] = [];
  for (const m of moves) {
    const face = FACE_OF_MOVE[m]; const q = (m % 3) + 1;
    if (out.length && FACE_OF_MOVE[out[out.length - 1]] === face) {
      const pq = (out.pop() as number) % 3 + 1; const total = (pq + q) % 4;
      if (total === 1) out.push(face * 3); else if (total === 2) out.push(face * 3 + 1); else if (total === 3) out.push(face * 3 + 2);
    } else out.push(m);
  }
  return out;
}
function solveCube(start: Cube): string {
  buildTables();
  const h0 = phase1Heuristic(start);
  DEBUG_INFO = { h0, p1Bound: -1, p1Nodes: 0, p1Sols: 0, p2H: -1, p2Bound: -1, p2Nodes: 0 };
  let best: number[] | null = null;
  for (let bound = h0; bound <= 13; bound++) {
    const sols: number[][] = []; nodesUsed = 0; dfsPhase1(start, 0, bound, -1, [], sols);
    DEBUG_INFO.p1Bound = bound; DEBUG_INFO.p1Nodes = nodesUsed; DEBUG_INFO.p1Sols = sols.length;
    if (!sols.length) continue;
    for (const p1 of sols) {
      const mid = applyMoveString(start, p1.map((m) => MOVE_NAMES[m]).join(" "));
      const h2 = phase2Heuristic(mid);
      DEBUG_INFO.p2H = h2;
      for (let b2 = h2; b2 <= 18; b2++) {
        const sols2: number[][] = []; nodesUsed = 0; dfsPhase2(mid, 0, b2, -1, [], sols2);
        DEBUG_INFO.p2Bound = b2; DEBUG_INFO.p2Nodes = nodesUsed;
        if (sols2.length) { const total = simplify(p1.concat(sols2[0])); if (!best || total.length < best.length) best = total; break; }
      }
    }
    if (best) break;
  }
  if (!best) return "";
  return best.map((m) => MOVE_NAMES[m]).join(" ");
}
function solveFacelet(facelets: string): string {
  const s = facelets.trim().toUpperCase();
  if (s.length !== 54 || /[^URFDLB]/.test(s)) throw new Error("cube.txt must hold a 54-letter facelet string");
  if (s === SOLVED_FACELETS) return "";
  return solveCube(faceletToCubie(s));
}
function runMain(): void {
  const args = process.argv.slice(2);
  if (args[0] === "selftest") { runSelftest(); return; }
  const inputDir = args[0] || process.env.INPUT_DIR || "/input";
  const outputDir = args[1] || process.env.OUTPUT_DIR || "/output";
  buildTables();
  let ids: string[] = [];
  const single = path.join(inputDir, "cube.txt");
  if (fs.existsSync(inputDir) && fs.statSync(inputDir).isDirectory()) {
    ids = fs.readdirSync(inputDir).filter((n) => { try { return fs.statSync(path.join(inputDir, n)).isDirectory(); } catch { return false; } }).sort();
  }
  if (!ids.length && fs.existsSync(single)) ids = [""];
  if (!ids.length) { console.error("no instances found under " + inputDir); return; }
  for (const id of ids) {
    const inFile = id ? path.join(inputDir, id, "cube.txt") : single;
    const facelets = fs.readFileSync(inFile, "utf8");
    let solution = "";
    try { solution = solveFacelet(facelets); } catch (e) { console.error("solve failed for " + (id || "(root)") + ": " + String(e)); }
    const outDir = id ? path.join(outputDir, id) : outputDir;
    fs.mkdirSync(outDir, { recursive: true });
    fs.writeFileSync(path.join(outDir, "solution.txt"), solution ? solution + "\n" : "");
    console.log((id || "(root)") + ": " + (solution ? solution.split(/\s+/).length + " moves" : "no solution") + " " + solution);
  }
}
function runSelftest(): void {
  buildTables();
  let ok = true;
  const check = (name: string, cond: boolean) => { console.log((cond ? "PASS" : "FAIL") + " " + name); if (!cond) ok = false; };
  check("solved cube", solveFacelet(SOLVED_FACELETS) === "");
  const rt = cubieToFacelet(faceletToCubie(SOLVED_FACELETS));
  check("roundtrip solved", rt === SOLVED_FACELETS);
  const scrambles = ["R U R' U'", "F R U' R' U' F'", "R U2 B' D L F2 R' U D2 B L2 F' R2 U' B D' F"];
  for (const sc of scrambles) {
    const scrambled = applyMoveString(solvedCube(), sc);
    check("inverse solves " + sc, isSolved(applyMoveString(scrambled, invertMoveString(sc))));
    const sIdx = sliceIdxFromMask(sliceMask(scrambled));
    console.log("prun twist=" + TWIST_PRUN[twistIdx(scrambled)] + " flip=" + FLIP_PRUN[flipIdx(scrambled)] + " slice=" + SLICE_PRUN[sliceMask(scrambled)] + " sliceTwist=" + (sIdx >= 0 ? SLICE_TWIST_PRUN[sIdx * 2187 + twistIdx(scrambled)] : -1) + " corner=" + CORNER_PRUN[permIdx(scrambled.cp, 8)] + " edgeUD=" + EDGEUD_PRUN[permIdx(scrambled.ep.slice(0, 8), 8)]);
    check("roundtrip " + sc, cubieToFacelet(faceletToCubie(cubieToFacelet(scrambled))) === cubieToFacelet(scrambled));
    const sol = solveFacelet(cubieToFacelet(scrambled));
    console.log("debug " + JSON.stringify(DEBUG_INFO));
    const solved = isSolved(applyMoveString(scrambled, sol));
    console.log("scramble: " + sc + " -> solution (" + (sol ? sol.split(/\s+/).length : 0) + " moves): " + sol);
    check("solves " + sc, sol.length > 0 && solved);
  }
  console.log(ok ? "SELFTEST OK" : "SELFTEST FAILED");
  process.exit(ok ? 0 : 1);
}
runMain();
