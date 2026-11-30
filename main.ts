// min2phase (GPLv3, (C) 2015 Shuang Chen) ported to TypeScript by Muse.
// Faithful port of cs.min2phase: Util, CubieCube, CoordCube, Search.
// Original Java: https://github.com/cs0x7f/min2phase (GPL-3.0).
// This file is a derivative work of min2phase and is distributed under
// the GNU General Public License v3.0; see LICENSE-GPLv3 in this repo.
// The solver itself is deterministic: fixed probe budget, no clock, no
// network, no randomness. It solves each cube from /input/<id>/cube.txt
// and writes /output/<id>/solution.txt.
//
// Why this port: the kit's own two-phase baseline scores 564,967 on the
// practice set; min2phase (multi-axis + inverse + pre-moves + stronger
// phase-2 pruning) scores 816,032 with a flat probeMin=30,000.
// Driver (this file): two passes with a length-dependent probe LIMIT
// (15->12k, 16->20k, 17->30k, 18->75k, 19+->80k) plus a shared probe
// bank (cap 40k, at most 20k of it per cube) and a phase-1 node cap.
// Practice set: 828,887 / 1,000,000, ~20.5 s local (v4 speed-optimized;
// byte-identical outputs to v3 at the same probe budgets), deterministic,
// max RSS ~115 MB. Still below the 843,270 house baseline.

import { mkdirSync, readdirSync, readFileSync, renameSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- Util
const Ux1 = 0, Ux2 = 1, Ux3 = 2, Rx1 = 3, Rx2 = 4, Rx3 = 5, Fx1 = 6, Fx2 = 7, Fx3 = 8;
const Dx1 = 9, Dx2 = 10, Dx3 = 11, Lx1 = 12, Lx2 = 13, Lx3 = 14, Bx1 = 15, Bx2 = 16, Bx3 = 17;
const U1 = 0, U2 = 1, U3 = 2, U4 = 3, U5 = 4, U6 = 5, U7 = 6, U8 = 7, U9 = 8;
const R1 = 9, R2 = 10, R3 = 11, R4 = 12, R5 = 13, R6 = 14, R7 = 15, R8 = 16, R9 = 17;
const F1 = 18, F2 = 19, F3 = 20, F4 = 21, F5 = 22, F6 = 23, F7 = 24, F8 = 25, F9 = 26;
const D1 = 27, D2 = 28, D3 = 29, D4 = 30, D5 = 31, D6 = 32, D7 = 33, D8 = 34, D9 = 35;
const L1 = 36, L2 = 37, L3 = 38, L4 = 39, L5 = 40, L6 = 41, L7 = 42, L8 = 43, L9 = 44;
const B1 = 45, B2 = 46, B3 = 47, B4 = 48, B5 = 49, B6 = 50, B7 = 51, B8 = 52, B9 = 53;
const U = 0, R = 1, F = 2, D = 3, L = 4, B = 5;

const cornerFacelet: number[][] = [
  [U9, R1, F3], [U7, F1, L3], [U1, L1, B3], [U3, B1, R3],
  [D3, F9, R7], [D1, L9, F7], [D7, B9, L7], [D9, R9, B7],
];
const edgeFacelet: number[][] = [
  [U6, R2], [U8, F2], [U4, L2], [U2, B2], [D6, R8], [D2, F8],
  [D4, L8], [D8, B8], [F6, R4], [F4, L6], [B6, L4], [B4, R6],
];

const Cnk: number[][] = [];
for (let i = 0; i < 13; i++) { Cnk.push(new Array(13).fill(0)); }
const move2str: string[] = [
  'U ', 'U2', "U'", 'R ', 'R2', "R'", 'F ', 'F2', "F'",
  'D ', 'D2', "D'", 'L ', 'L2', "L'", 'B ', 'B2', "B'",
];
const MOVE_NAMES: string[] = [
  'U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'",
  'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'",
];
const ud2std: number[] = [Ux1, Ux2, Ux3, Rx2, Fx2, Dx1, Dx2, Dx3, Lx2, Bx2, Rx1, Rx3, Fx1, Fx3, Lx1, Lx3, Bx1, Bx3];
const std2ud: number[] = new Array(18).fill(0);
const ckmv2bit: number[] = new Array(11).fill(0);

function initUtilStatics(): void {
  for (let i = 0; i < 18; i++) std2ud[ud2std[i]] = i;
  for (let i = 0; i < 10; i++) {
    const ix = Math.floor(ud2std[i] / 3);
    ckmv2bit[i] = 0;
    for (let j = 0; j < 10; j++) {
      const jx = Math.floor(ud2std[j] / 3);
      ckmv2bit[i] |= ((ix === jx) || ((ix % 3 === jx % 3) && (ix >= jx)) ? 1 : 0) << j;
    }
  }
  ckmv2bit[10] = 0;
  for (let i = 0; i < 13; i++) {
    Cnk[i][0] = Cnk[i][i] = 1;
    for (let j = 1; j < i; j++) Cnk[i][j] = Cnk[i - 1][j - 1] + Cnk[i - 1][j];
  }
}

// Shared coordinate sizes and flags (top-level so CubieCube's static
// initializers, which run before CoordCube/Search are defined, can use them).
const N_MOVES = 18, N_MOVES2 = 10, N_SLICE = 495, N_TWIST = 2187, N_TWIST_SYM = 324;
const N_FLIP = 2048, N_FLIP_SYM = 336, N_PERM = 40320, N_PERM_SYM = 2768, N_MPERM = 24;
const USE_TWIST_FLIP_PRUN = true;
const USE_COMBP_PRUN = USE_TWIST_FLIP_PRUN;
const USE_CONJ_PRUN = USE_TWIST_FLIP_PRUN;

class Solution {
  length = 0;
  depth1 = 0;
  verbose = 0;
  urfIdx = 0;
  moves: number[] = new Array(31).fill(0);

  setArgs(verbose: number, urfIdx: number, depth1: number): void {
    this.verbose = verbose;
    this.urfIdx = urfIdx;
    this.depth1 = depth1;
  }

  appendSolMove(curMove: number): void {
    if (this.length === 0) {
      this.moves[this.length++] = curMove;
      return;
    }
    const axisCur = Math.floor(curMove / 3);
    const axisLast = Math.floor(this.moves[this.length - 1] / 3);
    if (axisCur === axisLast) {
      const pow = (curMove % 3 + this.moves[this.length - 1] % 3 + 1) % 4;
      if (pow === 3) {
        this.length--;
      } else {
        this.moves[this.length - 1] = axisCur * 3 + pow;
      }
      return;
    }
    if (this.length > 1
      && axisCur % 3 === axisLast % 3
      && axisCur === Math.floor(this.moves[this.length - 2] / 3)) {
      const pow = (curMove % 3 + this.moves[this.length - 2] % 3 + 1) % 4;
      if (pow === 3) {
        this.moves[this.length - 2] = this.moves[this.length - 1];
        this.length--;
      } else {
        this.moves[this.length - 2] = axisCur * 3 + pow;
      }
      return;
    }
    this.moves[this.length++] = curMove;
  }

  // Faithful copy of the Java toString (padded move names, trailing spaces).
  toString(): string {
    let sb = '';
    const urf = (this.verbose & Search.INVERSE_SOLUTION) !== 0 ? (this.urfIdx + 3) % 6 : this.urfIdx;
    if (urf < 3) {
      for (let s = 0; s < this.length; s++) {
        if ((this.verbose & Search.USE_SEPARATOR) !== 0 && s === this.depth1) sb += '.  ';
        sb += move2str[CubieCube.urfMove[urf][this.moves[s]]] + ' ';
      }
    } else {
      for (let s = this.length - 1; s >= 0; s--) {
        sb += move2str[CubieCube.urfMove[urf][this.moves[s]]] + ' ';
        if ((this.verbose & Search.USE_SEPARATOR) !== 0 && s === this.depth1) sb += '.  ';
      }
    }
    if ((this.verbose & Search.APPEND_LENGTH) !== 0) sb += '(' + this.length + 'f)';
    return sb;
  }

  // Clean move-index list in standard orientation (what solution.txt needs).
  toMoveList(): number[] {
    const out: number[] = [];
    const urf = (this.verbose & Search.INVERSE_SOLUTION) !== 0 ? (this.urfIdx + 3) % 6 : this.urfIdx;
    if (urf < 3) {
      for (let s = 0; s < this.length; s++) out.push(CubieCube.urfMove[urf][this.moves[s]]);
    } else {
      for (let s = this.length - 1; s >= 0; s--) out.push(CubieCube.urfMove[urf][this.moves[s]]);
    }
    return out;
  }
}

function toCubieCube(f: number[], ccRet: CubieCube): void {
  for (let i = 0; i < 8; i++) ccRet.ca[i] = 0;
  for (let i = 0; i < 12; i++) ccRet.ea[i] = 0;
  let col1: number, col2: number;
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    for (; ori < 3; ori++) {
      if (f[cornerFacelet[i][ori]] === U || f[cornerFacelet[i][ori]] === D) break;
    }
    col1 = f[cornerFacelet[i][(ori + 1) % 3]];
    col2 = f[cornerFacelet[i][(ori + 2) % 3]];
    for (let j = 0; j < 8; j++) {
      if (col1 === Math.floor(cornerFacelet[j][1] / 9) && col2 === Math.floor(cornerFacelet[j][2] / 9)) {
        ccRet.ca[i] = ((ori % 3) << 3) | j;
        break;
      }
    }
  }
  for (let i = 0; i < 12; i++) {
    for (let j = 0; j < 12; j++) {
      if (f[edgeFacelet[i][0]] === Math.floor(edgeFacelet[j][0] / 9)
        && f[edgeFacelet[i][1]] === Math.floor(edgeFacelet[j][1] / 9)) {
        ccRet.ea[i] = j << 1;
        break;
      }
      if (f[edgeFacelet[i][0]] === Math.floor(edgeFacelet[j][1] / 9)
        && f[edgeFacelet[i][1]] === Math.floor(edgeFacelet[j][0] / 9)) {
        ccRet.ea[i] = (j << 1) | 1;
        break;
      }
    }
  }
}

function getNParity(idx: number, n: number): number {
  let p = 0;
  for (let i = n - 2; i >= 0; i--) {
    p ^= idx % (n - i);
    idx = Math.floor(idx / (n - i));
  }
  return p & 1;
}

function setVal(val0: number, val: number, isEdge: boolean): number {
  return isEdge ? ((val << 1) | (val0 & 1)) : (val | (val0 & ~7));
}

function getVal(val0: number, isEdge: boolean): number {
  return isEdge ? (val0 >> 1) : (val0 & 7);
}

function setNPerm(arr: number[], idx: number, n: number, isEdge: boolean): void {
  let val = 0xFEDCBA9876543210n;
  let extract = 0n;
  for (let p = 2; p <= n; p++) {
    extract = (extract << 4n) | BigInt(idx % p);
    idx = Math.floor(idx / p);
  }
  for (let i = 0; i < n - 1; i++) {
    const v = Number(extract & 0xfn) << 2;
    extract >>= 4n;
    arr[i] = setVal(arr[i], Number((val >> BigInt(v)) & 0xfn), isEdge);
    const m = (1n << BigInt(v)) - 1n;
    val = (val & m) | ((val >> 4n) & ~m);
  }
  arr[n - 1] = setVal(arr[n - 1], Number(val & 0xfn), isEdge);
}

function getNPerm(arr: number[], n: number, isEdge: boolean): number {
  // Lehmer code, BigInt-free: digit i = #{j > i : a_j < a_i} (verified
  // identical to the original BigInt version on all 40320 8-perms and
  // 20000 random 12-perms). getNPerm is called once per probe in
  // initPhase2Pre, so avoiding BigInt allocation here is a hot-path win.
  let idx = 0;
  if (isEdge) {
    for (let i = 0; i < n - 1; i++) {
      const vi = arr[i] >> 1;
      let c = 0;
      for (let j = i + 1; j < n; j++) if ((arr[j] >> 1) < vi) c++;
      idx = (n - i) * idx + c;
    }
  } else {
    for (let i = 0; i < n - 1; i++) {
      const vi = arr[i] & 7;
      let c = 0;
      for (let j = i + 1; j < n; j++) if ((arr[j] & 7) < vi) c++;
      idx = (n - i) * idx + c;
    }
  }
  return idx;
}

function getComb(arr: number[], mask: number, isEdge: boolean): number {
  const end = arr.length - 1;
  let idxC = 0, r = 4;
  for (let i = end; i >= 0; i--) {
    const perm = getVal(arr[i], isEdge);
    if ((perm & 0xc) === mask) idxC += Cnk[i][r--];
  }
  return idxC;
}

function setComb(arr: number[], idxC0: number, mask: number, isEdge: boolean): void {
  let idxC = idxC0;
  const end = arr.length - 1;
  let r = 4, fill = end;
  for (let i = end; i >= 0; i--) {
    if (idxC >= Cnk[i][r]) {
      idxC -= Cnk[i][r];
      r--;
      arr[i] = setVal(arr[i], r | mask, isEdge);
    } else {
      if ((fill & 0xc) === mask) fill -= 4;
      arr[i] = setVal(arr[i], fill--, isEdge);
    }
  }
}

// ---------------------------------------------------------------- CubieCube
class CubieCube {
  static CubeSym: CubieCube[] = new Array(16);
  static moveCube: CubieCube[] = new Array(18);
  static moveCubeSym: bigint[] = new Array(18).fill(0n);
  // int32 views of moveCubeSym (toInt32 applied once at init, not per move)
  // and SymMove row 3 (used by doMovePrunConj per phase-1 move).
  static moveCubeSym32: number[] = new Array(18).fill(0);
  static SymMove3: number[] = new Array(18).fill(0);
  static firstMoveSym: number[] = new Array(48).fill(0);
  static SymMult: number[][] = [];
  static SymMultInv: number[][] = [];
  static SymMove: number[][] = [];
  static SymMoveF = new Int32Array(0);
  static SymMoveUDF = new Int32Array(0);
  static SymMultF = new Int32Array(0);
  static SymMultInvF = new Int32Array(0);
  static Sym8Move: number[] = new Array(8 * 18).fill(0);
  static SymMoveUD: number[][] = [];
  static FlipS2R: number[] = new Array(N_FLIP_SYM).fill(0);
  static TwistS2R: number[] = new Array(N_TWIST_SYM).fill(0);
  static EPermS2R: number[] = new Array(N_PERM_SYM).fill(0);
  static Perm2CombP: number[] = new Array(N_PERM_SYM).fill(0);
  static PermInvEdgeSym: number[] = new Array(N_PERM_SYM).fill(0);
  static MPermInv: number[] = new Array(N_MPERM).fill(0);
  static SYM_E2C_MAGIC = 0x00DDDD00;
  static ESym2CSym(idx: number): number {
    return idx ^ ((CubieCube.SYM_E2C_MAGIC >> ((idx & 0xf) << 1)) & 3);
  }
  static FlipR2S: number[] = new Array(N_FLIP).fill(0);
  static TwistR2S: number[] = new Array(N_TWIST).fill(0);
  static EPermR2S: number[] = new Array(N_PERM).fill(0);
  static FlipS2RF: number[] = USE_TWIST_FLIP_PRUN ? new Array(N_FLIP_SYM * 8).fill(0) : [];
  static SymStateTwist: number[] = [];
  static SymStateFlip: number[] = [];
  static SymStatePerm: number[] = [];
  static urf1 = new CubieCube(2531, 1373, 67026819, 1367);
  static urf2 = new CubieCube(2089, 1906, 322752913, 2040);
  static urfMove: number[][] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
    [6, 7, 8, 0, 1, 2, 3, 4, 5, 15, 16, 17, 9, 10, 11, 12, 13, 14],
    [3, 4, 5, 6, 7, 8, 0, 1, 2, 12, 13, 14, 15, 16, 17, 9, 10, 11],
    [2, 1, 0, 5, 4, 3, 8, 7, 6, 11, 10, 9, 14, 13, 12, 17, 16, 15],
    [8, 7, 6, 2, 1, 0, 5, 4, 3, 17, 16, 15, 11, 10, 9, 14, 13, 12],
    [5, 4, 3, 8, 7, 6, 2, 1, 0, 14, 13, 12, 17, 16, 15, 11, 10, 9],
  ];

  ca: number[] = [0, 1, 2, 3, 4, 5, 6, 7];
  ea: number[] = [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22];
  temps: CubieCube | null = null;

  constructor();
  constructor(cperm: number, twist: number, eperm: number, flip: number);
  constructor(c: CubieCube);
  constructor(a?: number | CubieCube, twist?: number, eperm?: number, flip?: number) {
    if (a instanceof CubieCube) {
      this.copy(a);
    } else if (typeof a === 'number') {
      this.setCPerm(a);
      this.setTwist(twist as number);
      setNPerm(this.ea, eperm as number, 12, true);
      this.setFlip(flip as number);
    }
  }

  copy(c: CubieCube): void {
    for (let i = 0; i < 8; i++) this.ca[i] = c.ca[i];
    for (let i = 0; i < 12; i++) this.ea[i] = c.ea[i];
  }

  invCubieCube(): void {
    if (this.temps === null) this.temps = new CubieCube();
    for (let edge = 0; edge < 12; edge++) {
      this.temps.ea[this.ea[edge] >> 1] = (edge << 1) | (this.ea[edge] & 1);
    }
    for (let corn = 0; corn < 8; corn++) {
      this.temps.ca[this.ca[corn] & 0x7] = corn | ((0x20 >> (this.ca[corn] >> 3)) & 0x18);
    }
    this.copy(this.temps);
  }

  static CornMult(a: CubieCube, b: CubieCube, prod: CubieCube): void {
    for (let corn = 0; corn < 8; corn++) {
      const oriA = a.ca[b.ca[corn] & 7] >> 3;
      const oriB = b.ca[corn] >> 3;
      prod.ca[corn] = (a.ca[b.ca[corn] & 7] & 7) | (((oriA + oriB) % 3) << 3);
    }
  }

  static CornMultFull(a: CubieCube, b: CubieCube, prod: CubieCube): void {
    for (let corn = 0; corn < 8; corn++) {
      const oriA = a.ca[b.ca[corn] & 7] >> 3;
      const oriB = b.ca[corn] >> 3;
      let ori = oriA + (oriA < 3 ? oriB : 6 - oriB);
      ori = (ori % 3) + ((oriA < 3) === (oriB < 3) ? 0 : 3);
      prod.ca[corn] = (a.ca[b.ca[corn] & 7] & 7) | (ori << 3);
    }
  }

  static EdgeMult(a: CubieCube, b: CubieCube, prod: CubieCube): void {
    for (let ed = 0; ed < 12; ed++) {
      prod.ea[ed] = a.ea[b.ea[ed] >> 1] ^ (b.ea[ed] & 1);
    }
  }

  static CornConjugate(a: CubieCube, idx: number, b: CubieCube): void {
    const sinv = CubieCube.CubeSym[CubieCube.SymMultInv[0][idx]];
    const s = CubieCube.CubeSym[idx];
    for (let corn = 0; corn < 8; corn++) {
      const oriA = sinv.ca[a.ca[s.ca[corn] & 7] & 7] >> 3;
      const oriB = a.ca[s.ca[corn] & 7] >> 3;
      const ori = oriA < 3 ? oriB : (3 - oriB) % 3;
      b.ca[corn] = (sinv.ca[a.ca[s.ca[corn] & 7] & 7] & 7) | (ori << 3);
    }
  }

  static EdgeConjugate(a: CubieCube, idx: number, b: CubieCube): void {
    const sinv = CubieCube.CubeSym[CubieCube.SymMultInv[0][idx]];
    const s = CubieCube.CubeSym[idx];
    for (let ed = 0; ed < 12; ed++) {
      b.ea[ed] = sinv.ea[a.ea[s.ea[ed] >> 1] >> 1] ^ (a.ea[s.ea[ed] >> 1] & 1) ^ (s.ea[ed] & 1);
    }
  }

  static getPermSymInv(idx: number, sym: number, isCorner: boolean): number {
    let idxi = CubieCube.PermInvEdgeSym[idx];
    if (isCorner) idxi = CubieCube.ESym2CSym(idxi);
    return (idxi & 0xfff0) | CubieCube.SymMultF[((idxi & 0xf) << 4) | sym];
  }

  static getSkipMoves(ssym: number): number {
    // Numeric version of the original BigInt loop (ssym is a 32-bit mask);
    // verified identical on 100k random masks.
    let ret = 0;
    let s = ssym >>> 0;
    for (let i = 1; (s >>>= 1) !== 0; i++) {
      if ((s & 1) !== 0) ret |= CubieCube.firstMoveSym[i];
    }
    return ret;
  }

  URFConjugate(): void {
    if (this.temps === null) this.temps = new CubieCube();
    CubieCube.CornMult(CubieCube.urf2, this, this.temps);
    CubieCube.CornMult(this.temps, CubieCube.urf1, this);
    CubieCube.EdgeMult(CubieCube.urf2, this, this.temps);
    CubieCube.EdgeMult(this.temps, CubieCube.urf1, this);
  }

  getFlip(): number {
    let idx = 0;
    for (let i = 0; i < 11; i++) idx = (idx << 1) | (this.ea[i] & 1);
    return idx;
  }

  setFlip(idx: number): void {
    let parity = 0, val: number;
    for (let i = 10; i >= 0; i--, idx >>= 1) {
      parity ^= (val = idx & 1);
      this.ea[i] = (this.ea[i] & ~1) | val;
    }
    this.ea[11] = (this.ea[11] & ~1) | parity;
  }

  getFlipSym(): number {
    return CubieCube.FlipR2S[this.getFlip()];
  }

  getTwist(): number {
    let idx = 0;
    for (let i = 0; i < 7; i++) idx += (idx << 1) + (this.ca[i] >> 3);
    return idx;
  }

  setTwist(idx: number): void {
    let twst = 15, val: number;
    for (let i = 6; i >= 0; i--, idx = Math.floor(idx / 3)) {
      twst -= (val = idx % 3);
      this.ca[i] = (this.ca[i] & 0x7) | (val << 3);
    }
    this.ca[7] = (this.ca[7] & 0x7) | ((twst % 3) << 3);
  }

  getTwistSym(): number {
    return CubieCube.TwistR2S[this.getTwist()];
  }

  getUDSlice(): number {
    return 494 - getComb(this.ea, 8, true);
  }

  setUDSlice(idx: number): void {
    setComb(this.ea, 494 - idx, 8, true);
  }

  getCPerm(): number {
    return getNPerm(this.ca, 8, false);
  }

  setCPerm(idx: number): void {
    setNPerm(this.ca, idx, 8, false);
  }

  getCPermSym(): number {
    return CubieCube.ESym2CSym(CubieCube.EPermR2S[this.getCPerm()]);
  }

  getEPerm(): number {
    return getNPerm(this.ea, 8, true);
  }

  setEPerm(idx: number): void {
    setNPerm(this.ea, idx, 8, true);
  }

  getEPermSym(): number {
    return CubieCube.EPermR2S[this.getEPerm()];
  }

  getMPerm(): number {
    return getNPerm(this.ea, 12, true) % 24;
  }

  setMPerm(idx: number): void {
    setNPerm(this.ea, idx, 12, true);
  }

  getCComb(): number {
    return getComb(this.ca, 0, false);
  }

  setCComb(idx: number): void {
    setComb(this.ca, idx, 0, false);
  }

  verify(): number {
    let sum = 0;
    let edgeMask = 0;
    for (let e = 0; e < 12; e++) {
      edgeMask |= 1 << (this.ea[e] >> 1);
      sum ^= this.ea[e] & 1;
    }
    if (edgeMask !== 0xfff) return -2;
    if (sum !== 0) return -3;
    let cornMask = 0;
    sum = 0;
    for (let c = 0; c < 8; c++) {
      cornMask |= 1 << (this.ca[c] & 7);
      sum += this.ca[c] >> 3;
    }
    if (cornMask !== 0xff) return -4;
    if (sum % 3 !== 0) return -5;
    if ((getNParity(getNPerm(this.ea, 12, true), 12) ^ getNParity(this.getCPerm(), 8)) !== 0) return -6;
    return 0;
  }

  selfSymmetry(): bigint {
    const c = new CubieCube(this);
    const d = new CubieCube();
    const cperm = c.getCPermSym() >> 4;
    let sym = 0n;
    for (let urfInv = 0; urfInv < 6; urfInv++) {
      const cpermx = c.getCPermSym() >> 4;
      if (cperm === cpermx) {
        for (let i = 0; i < 16; i++) {
          CubieCube.CornConjugate(c, CubieCube.SymMultInv[0][i], d);
          if (arraysEqual(d.ca, this.ca)) {
            CubieCube.EdgeConjugate(c, CubieCube.SymMultInv[0][i], d);
            if (arraysEqual(d.ea, this.ea)) {
              sym |= 1n << BigInt(Math.min((urfInv << 4) | i, 48));
            }
          }
        }
      }
      c.URFConjugate();
      if (urfInv % 3 === 2) c.invCubieCube();
    }
    return sym;
  }

  static initMove(): void {
    CubieCube.moveCube[0] = new CubieCube(15120, 0, 119750400, 0);
    CubieCube.moveCube[3] = new CubieCube(21021, 1494, 323403417, 0);
    CubieCube.moveCube[6] = new CubieCube(8064, 1236, 29441808, 550);
    CubieCube.moveCube[9] = new CubieCube(9, 0, 5880, 0);
    CubieCube.moveCube[12] = new CubieCube(1230, 412, 2949660, 0);
    CubieCube.moveCube[15] = new CubieCube(224, 137, 328552, 137);
    for (let a = 0; a < 18; a += 3) {
      for (let p = 0; p < 2; p++) {
        CubieCube.moveCube[a + p + 1] = new CubieCube();
        CubieCube.EdgeMult(CubieCube.moveCube[a + p], CubieCube.moveCube[a], CubieCube.moveCube[a + p + 1]);
        CubieCube.CornMult(CubieCube.moveCube[a + p], CubieCube.moveCube[a], CubieCube.moveCube[a + p + 1]);
      }
    }
  }

  static initSym(): void {
    let c = new CubieCube();
    let d = new CubieCube();
    let t: CubieCube;
    const f2 = new CubieCube(28783, 0, 259268407, 0);
    const u4 = new CubieCube(15138, 0, 119765538, 7);
    const lr2 = new CubieCube(5167, 0, 83473207, 0);
    for (let i = 0; i < 8; i++) lr2.ca[i] |= 3 << 3;
    for (let i = 0; i < 16; i++) {
      CubieCube.CubeSym[i] = new CubieCube(c);
      CubieCube.CornMultFull(c, u4, d);
      CubieCube.EdgeMult(c, u4, d);
      t = d; d = c; c = t;
      if (i % 4 === 3) {
        CubieCube.CornMultFull(c, lr2, d);
        CubieCube.EdgeMult(c, lr2, d);
        t = d; d = c; c = t;
      }
      if (i % 8 === 7) {
        CubieCube.CornMultFull(c, f2, d);
        CubieCube.EdgeMult(c, f2, d);
        t = d; d = c; c = t;
      }
    }
    for (let i = 0; i < 16; i++) {
      for (let j = 0; j < 16; j++) {
        CubieCube.CornMultFull(CubieCube.CubeSym[i], CubieCube.CubeSym[j], c);
        for (let k = 0; k < 16; k++) {
          if (arraysEqual(CubieCube.CubeSym[k].ca, c.ca)) {
            CubieCube.SymMult[i][j] = k;
            CubieCube.SymMultInv[k][j] = i;
            break;
          }
        }
      }
    }
    for (let j = 0; j < 18; j++) {
      for (let s = 0; s < 16; s++) {
        CubieCube.CornConjugate(CubieCube.moveCube[j], CubieCube.SymMultInv[0][s], c);
        for (let m = 0; m < 18; m++) {
          if (arraysEqual(CubieCube.moveCube[m].ca, c.ca)) {
            CubieCube.SymMove[s][j] = m;
            CubieCube.SymMoveUD[s][std2ud[j]] = std2ud[m];
            break;
          }
        }
        if (s % 2 === 0) CubieCube.Sym8Move[(j << 3) | (s >> 1)] = CubieCube.SymMove[s][j];
      }
    }
    for (let i = 0; i < 18; i++) {
      CubieCube.moveCubeSym[i] = CubieCube.moveCube[i].selfSymmetry();
      CubieCube.moveCubeSym32[i] = Number(BigInt.asIntN(32, CubieCube.moveCubeSym[i]));
      CubieCube.SymMove3[i] = CubieCube.SymMove[3][i];
      let j = i;
      for (let s = 0; s < 48; s++) {
        if (CubieCube.SymMove[s % 16][j] < i) CubieCube.firstMoveSym[s] |= 1 << i;
        if (s % 16 === 15) j = CubieCube.urfMove[2][j];
      }
    }
  }

  static initSym2Raw(N_RAW: number, Sym2Raw: number[], Raw2Sym: number[], SymState: number[], coord: number): number {
    const c = new CubieCube();
    const d = new CubieCube();
    let count = 0, idx = 0;
    const sym_inc = coord >= 2 ? 1 : 2;
    const isEdge = coord !== 1;
    for (let i = 0; i < N_RAW; i++) {
      if (Raw2Sym[i] !== 0) continue;
      switch (coord) {
        case 0: c.setFlip(i); break;
        case 1: c.setTwist(i); break;
        case 2: c.setEPerm(i); break;
      }
      for (let s = 0; s < 16; s += sym_inc) {
        if (isEdge) CubieCube.EdgeConjugate(c, s, d);
        else CubieCube.CornConjugate(c, s, d);
        switch (coord) {
          case 0: idx = d.getFlip(); break;
          case 1: idx = d.getTwist(); break;
          case 2: idx = d.getEPerm(); break;
        }
        if (coord === 0 && USE_TWIST_FLIP_PRUN) {
          CubieCube.FlipS2RF[(count << 3) | (s >> 1)] = idx;
        }
        if (idx === i) SymState[count] |= 1 << Math.floor(s / sym_inc);
        const symIdx = Math.floor(((count << 4) | s) / sym_inc);
        Raw2Sym[idx] = symIdx;
      }
      Sym2Raw[count++] = i;
    }
    return count;
  }

  static initFlipSym2Raw(): void {
    CubieCube.initSym2Raw(N_FLIP, CubieCube.FlipS2R, CubieCube.FlipR2S,
      CubieCube.SymStateFlip = new Array(N_FLIP_SYM).fill(0), 0);
  }

  static initTwistSym2Raw(): void {
    CubieCube.initSym2Raw(N_TWIST, CubieCube.TwistS2R, CubieCube.TwistR2S,
      CubieCube.SymStateTwist = new Array(N_TWIST_SYM).fill(0), 1);
  }

  static initPermSym2Raw(): void {
    CubieCube.initSym2Raw(N_PERM, CubieCube.EPermS2R, CubieCube.EPermR2S,
      CubieCube.SymStatePerm = new Array(N_PERM_SYM).fill(0), 2);
    const cc = new CubieCube();
    for (let i = 0; i < N_PERM_SYM; i++) {
      cc.setEPerm(CubieCube.EPermS2R[i]);
      CubieCube.Perm2CombP[i] = getComb(cc.ea, 0, true) + (USE_COMBP_PRUN ? getNParity(CubieCube.EPermS2R[i], 8) * 70 : 0);
      cc.invCubieCube();
      CubieCube.PermInvEdgeSym[i] = cc.getEPermSym();
    }
    for (let i = 0; i < N_MPERM; i++) {
      cc.setMPerm(i);
      cc.invCubieCube();
      CubieCube.MPermInv[i] = cc.getMPerm();
    }
  }

  static initStatics(): void {
    for (let i = 0; i < 16; i++) {
      CubieCube.SymMult.push(new Array(16).fill(0));
      CubieCube.SymMultInv.push(new Array(16).fill(0));
      CubieCube.SymMove.push(new Array(18).fill(0));
      CubieCube.SymMoveUD.push(new Array(18).fill(0));
    }
    CubieCube.initMove();
    CubieCube.initSym();
  }
}

let flatTablesDone = false;
function flatten2D(rows: number[][], cols: number): Int32Array {
  const out = new Int32Array(rows.length * cols);
  for (let i = 0; i < rows.length; i++) {
    for (let j = 0; j < cols; j++) out[i * cols + j] = rows[i][j];
  }
  return out;
}
function flattenTables(): void {
  if (flatTablesDone) return;
  flatTablesDone = true;
  CoordCube.UDSliceMoveF = flatten2D(CoordCube.UDSliceMove, N_MOVES);
  CoordCube.TwistMoveF = flatten2D(CoordCube.TwistMove, N_MOVES);
  CoordCube.FlipMoveF = flatten2D(CoordCube.FlipMove, N_MOVES);
  CoordCube.UDSliceConjF = flatten2D(CoordCube.UDSliceConj, 8);
  CoordCube.CPermMoveF = flatten2D(CoordCube.CPermMove, N_MOVES2);
  CoordCube.EPermMoveF = flatten2D(CoordCube.EPermMove, N_MOVES2);
  CoordCube.MPermMoveF = flatten2D(CoordCube.MPermMove, N_MOVES2);
  CoordCube.MPermConjF = flatten2D(CoordCube.MPermConj, 16);
  CoordCube.CCombPMoveF = flatten2D(CoordCube.CCombPMove, N_MOVES2);
  CoordCube.CCombPConjF = flatten2D(CoordCube.CCombPConj, 16);
  CubieCube.SymMoveF = flatten2D(CubieCube.SymMove, N_MOVES);
  CubieCube.SymMoveUDF = flatten2D(CubieCube.SymMoveUD, N_MOVES);
  CubieCube.SymMultF = flatten2D(CubieCube.SymMult, 16);
  CubieCube.SymMultInvF = flatten2D(CubieCube.SymMultInv, 16);
}

function arraysEqual(a: number[], b: number[]): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// ---------------------------------------------------------------- CoordCube
const N_COMB = USE_COMBP_PRUN ? 140 : 70;
const P2_PARITY_MOVE = USE_COMBP_PRUN ? 0xA5 : 0;

class CoordCube {
  static N_MOVES = N_MOVES;
  static N_MOVES2 = N_MOVES2;
  static N_SLICE = N_SLICE;
  static N_TWIST = N_TWIST;
  static N_TWIST_SYM = N_TWIST_SYM;
  static N_FLIP = N_FLIP;
  static N_FLIP_SYM = N_FLIP_SYM;
  static N_PERM = N_PERM;
  static N_PERM_SYM = N_PERM_SYM;
  static N_MPERM = N_MPERM;
  static N_COMB = N_COMB;
  static P2_PARITY_MOVE = P2_PARITY_MOVE;

  static UDSliceMove: number[][] = [];
  static TwistMove: number[][] = [];
  static FlipMove: number[][] = [];
  static UDSliceConj: number[][] = [];
  static UDSliceTwistPrun: Int32Array = new Int32Array(Math.floor(N_SLICE * N_TWIST_SYM / 8) + 1);
  static UDSliceFlipPrun: Int32Array = new Int32Array(Math.floor(N_SLICE * N_FLIP_SYM / 8) + 1);
  static TwistFlipPrun: Int32Array = USE_TWIST_FLIP_PRUN ? new Int32Array(Math.floor(N_FLIP * N_TWIST_SYM / 8) + 1) : new Int32Array(0);
  static CPermMove: number[][] = [];
  static EPermMove: number[][] = [];
  static MPermMove: number[][] = [];
  static MPermConj: number[][] = [];
  static CCombPMove: number[][] = [];
  static CCombPConj: number[][] = [];
  // Flat Int32Array views of the move/conj tables above (single index
  // load instead of a double array deref in the phase-1/phase-2 hot
  // loops). Built once by flattenTables() after the tables are built.
  static UDSliceMoveF = new Int32Array(0);
  static TwistMoveF = new Int32Array(0);
  static FlipMoveF = new Int32Array(0);
  static UDSliceConjF = new Int32Array(0);
  static CPermMoveF = new Int32Array(0);
  static EPermMoveF = new Int32Array(0);
  static MPermMoveF = new Int32Array(0);
  static MPermConjF = new Int32Array(0);
  static CCombPMoveF = new Int32Array(0);
  static CCombPConjF = new Int32Array(0);
  static MCPermPrun: Int32Array = new Int32Array(Math.floor(N_MPERM * N_PERM_SYM / 8) + 1);
  static EPermCCombPPrun: Int32Array = new Int32Array(Math.floor(N_COMB * N_PERM_SYM / 8) + 1);
  static initLevel = 0;

  static init(fullInit: boolean): void {
    if (CoordCube.initLevel === 2 || (CoordCube.initLevel === 1 && !fullInit)) return;
    if (CoordCube.initLevel === 0) {
      CubieCube.initPermSym2Raw();
      CoordCube.initCPermMove();
      CoordCube.initEPermMove();
      CoordCube.initMPermMoveConj();
      CoordCube.initCombPMoveConj();
      CubieCube.initFlipSym2Raw();
      CubieCube.initTwistSym2Raw();
      CoordCube.initFlipMove();
      CoordCube.initTwistMove();
      CoordCube.initUDSliceMoveConj();
    }
    CoordCube.initMCPermPrun(fullInit);
    CoordCube.initPermCombPPrun(fullInit);
    flattenTables();
    CoordCube.initSliceTwistPrun(fullInit);
    CoordCube.initSliceFlipPrun(fullInit);
    if (USE_TWIST_FLIP_PRUN) CoordCube.initTwistFlipPrun(fullInit);
    CoordCube.initLevel = fullInit ? 2 : 1;
  }

  static setPruning(table: Int32Array, index: number, value: number): void {
    table[index >> 3] ^= value << (index << 2);
  }

  static getPruning(table: Int32Array, index: number): number {
    return (table[index >> 3] >> (index << 2)) & 0xf;
  }

  static initUDSliceMoveConj(): void {
    const c = new CubieCube();
    const d = new CubieCube();
    CoordCube.UDSliceMove = [];
    CoordCube.UDSliceConj = [];
    for (let i = 0; i < N_SLICE; i++) {
      CoordCube.UDSliceMove.push(new Array(N_MOVES).fill(0));
      CoordCube.UDSliceConj.push(new Array(8).fill(0));
      c.setUDSlice(i);
      for (let j = 0; j < N_MOVES; j += 3) {
        CubieCube.EdgeMult(c, CubieCube.moveCube[j], d);
        CoordCube.UDSliceMove[i][j] = d.getUDSlice();
      }
      for (let j = 0; j < 16; j += 2) {
        CubieCube.EdgeConjugate(c, CubieCube.SymMultInv[0][j], d);
        CoordCube.UDSliceConj[i][j >> 1] = d.getUDSlice();
      }
    }
    for (let i = 0; i < N_SLICE; i++) {
      for (let j = 0; j < N_MOVES; j += 3) {
        let udslice = CoordCube.UDSliceMove[i][j];
        for (let k = 1; k < 3; k++) {
          udslice = CoordCube.UDSliceMove[udslice][j];
          CoordCube.UDSliceMove[i][j + k] = udslice;
        }
      }
    }
  }

  static initFlipMove(): void {
    const c = new CubieCube();
    const d = new CubieCube();
    CoordCube.FlipMove = [];
    for (let i = 0; i < N_FLIP_SYM; i++) {
      CoordCube.FlipMove.push(new Array(N_MOVES).fill(0));
      c.setFlip(CubieCube.FlipS2R[i]);
      for (let j = 0; j < N_MOVES; j++) {
        CubieCube.EdgeMult(c, CubieCube.moveCube[j], d);
        CoordCube.FlipMove[i][j] = d.getFlipSym();
      }
    }
  }

  static initTwistMove(): void {
    const c = new CubieCube();
    const d = new CubieCube();
    CoordCube.TwistMove = [];
    for (let i = 0; i < N_TWIST_SYM; i++) {
      CoordCube.TwistMove.push(new Array(N_MOVES).fill(0));
      c.setTwist(CubieCube.TwistS2R[i]);
      for (let j = 0; j < N_MOVES; j++) {
        CubieCube.CornMult(c, CubieCube.moveCube[j], d);
        CoordCube.TwistMove[i][j] = d.getTwistSym();
      }
    }
  }

  static initCPermMove(): void {
    const c = new CubieCube();
    const d = new CubieCube();
    CoordCube.CPermMove = [];
    for (let i = 0; i < N_PERM_SYM; i++) {
      CoordCube.CPermMove.push(new Array(N_MOVES2).fill(0));
      c.setCPerm(CubieCube.EPermS2R[i]);
      for (let j = 0; j < N_MOVES2; j++) {
        CubieCube.CornMult(c, CubieCube.moveCube[ud2std[j]], d);
        CoordCube.CPermMove[i][j] = d.getCPermSym();
      }
    }
  }

  static initEPermMove(): void {
    const c = new CubieCube();
    const d = new CubieCube();
    CoordCube.EPermMove = [];
    for (let i = 0; i < N_PERM_SYM; i++) {
      CoordCube.EPermMove.push(new Array(N_MOVES2).fill(0));
      c.setEPerm(CubieCube.EPermS2R[i]);
      for (let j = 0; j < N_MOVES2; j++) {
        CubieCube.EdgeMult(c, CubieCube.moveCube[ud2std[j]], d);
        CoordCube.EPermMove[i][j] = d.getEPermSym();
      }
    }
  }

  static initMPermMoveConj(): void {
    const c = new CubieCube();
    const d = new CubieCube();
    CoordCube.MPermMove = [];
    CoordCube.MPermConj = [];
    for (let i = 0; i < N_MPERM; i++) {
      CoordCube.MPermMove.push(new Array(N_MOVES2).fill(0));
      CoordCube.MPermConj.push(new Array(16).fill(0));
      c.setMPerm(i);
      for (let j = 0; j < N_MOVES2; j++) {
        CubieCube.EdgeMult(c, CubieCube.moveCube[ud2std[j]], d);
        CoordCube.MPermMove[i][j] = d.getMPerm();
      }
      for (let j = 0; j < 16; j++) {
        CubieCube.EdgeConjugate(c, CubieCube.SymMultInv[0][j], d);
        CoordCube.MPermConj[i][j] = d.getMPerm();
      }
    }
  }

  static initCombPMoveConj(): void {
    const c = new CubieCube();
    const d = new CubieCube();
    CoordCube.CCombPMove = [];
    CoordCube.CCombPConj = [];
    for (let i = 0; i < N_COMB; i++) {
      CoordCube.CCombPMove.push(new Array(N_MOVES2).fill(0));
      CoordCube.CCombPConj.push(new Array(16).fill(0));
      c.setCComb(i % 70);
      for (let j = 0; j < N_MOVES2; j++) {
        CubieCube.CornMult(c, CubieCube.moveCube[ud2std[j]], d);
        CoordCube.CCombPMove[i][j] = d.getCComb() + 70 * (((P2_PARITY_MOVE >> j) & 1) ^ Math.floor(i / 70));
      }
      for (let j = 0; j < 16; j++) {
        CubieCube.CornConjugate(c, CubieCube.SymMultInv[0][j], d);
        CoordCube.CCombPConj[i][j] = d.getCComb() + 70 * Math.floor(i / 70);
      }
    }
  }

  static hasZero(val: number): boolean {
    return ((val - 0x11111111) & ~val & 0x88888888) !== 0;
  }

  static initRawSymPrun(
    PrunTable: Int32Array,
    RawMove: number[][] | null, RawConj: number[][] | null,
    SymMove: number[][], SymState: number[],
    PrunFlag: number, fullInit: boolean,
  ): void {
    const SYM_SHIFT = PrunFlag & 0xf;
    const SYM_E2C_MAGIC = ((PrunFlag >> 4) & 1) === 1 ? CubieCube.SYM_E2C_MAGIC : 0x00000000;
    const IS_PHASE2 = ((PrunFlag >> 5) & 1) === 1;
    const INV_DEPTH = (PrunFlag >> 8) & 0xf;
    const MAX_DEPTH = (PrunFlag >> 12) & 0xf;
    const MIN_DEPTH = (PrunFlag >> 16) & 0xf;
    const SEARCH_DEPTH = fullInit ? MAX_DEPTH : MIN_DEPTH;
    const SYM_MASK = (1 << SYM_SHIFT) - 1;
    const ISTFP = RawMove === null;
    const N_RAW = ISTFP ? N_FLIP : (RawMove as number[][]).length;
    const N_SIZE = N_RAW * SymMove.length;
    const N_MOVES_L = IS_PHASE2 ? 10 : 18;
    const NEXT_AXIS_MAGIC = N_MOVES_L === 10 ? 0x42 : 0x92492;

    let depth = CoordCube.getPruning(PrunTable, N_SIZE) - 1;
    let done = 0;

    if (depth === -1) {
      for (let i = 0; i < Math.floor(N_SIZE / 8) + 1; i++) PrunTable[i] = 0x11111111;
      CoordCube.setPruning(PrunTable, 0, 0 ^ 1);
      depth = 0;
      done = 1;
    }

    while (depth < SEARCH_DEPTH) {
      const mask = Math.imul(depth + 1, 0x11111111) ^ -1;
      for (let i = 0; i < PrunTable.length; i++) {
        let val = (PrunTable[i] ^ mask) | 0;
        val &= val >> 1;
        PrunTable[i] = (PrunTable[i] + (val & (val >> 2) & 0x11111111)) | 0;
      }

      const inv = depth > INV_DEPTH;
      const select = inv ? (depth + 2) : depth;
      const selArrMask = Math.imul(select, 0x11111111);
      const check = inv ? depth : (depth + 2);
      depth++;
      const xorVal = depth ^ (depth + 1);
      let val = 0;
      for (let i = 0; i < N_SIZE; i++, val >>= 4) {
        if ((i & 7) === 0) {
          val = PrunTable[i >> 3];
          if (!CoordCube.hasZero(val ^ selArrMask)) {
            i += 7;
            continue;
          }
        }
        if ((val & 0xf) !== select) continue;
        const raw = i % N_RAW;
        const sym = Math.floor(i / N_RAW);
        let flip = 0, fsym = 0;
        if (ISTFP) {
          flip = CubieCube.FlipR2S[raw];
          fsym = flip & 7;
          flip >>= 3;
        }

        for (let m = 0; m < N_MOVES_L; m++) {
          let symx = SymMove[sym][m];
          let rawx: number;
          if (ISTFP) {
            rawx = CubieCube.FlipS2RF[
              CoordCube.FlipMove[flip][CubieCube.Sym8Move[(m << 3) | fsym]] ^ fsym ^ (symx & SYM_MASK)];
          } else {
            rawx = (RawConj as number[][])[(RawMove as number[][])[raw][m]][symx & SYM_MASK];
          }
          symx >>= SYM_SHIFT;
          const idx = symx * N_RAW + rawx;
          const prun = CoordCube.getPruning(PrunTable, idx);
          if (prun !== check) {
            if (prun < depth - 1) m += (NEXT_AXIS_MAGIC >> m) & 3;
            continue;
          }
          done++;
          if (inv) {
            CoordCube.setPruning(PrunTable, i, xorVal);
            break;
          }
          CoordCube.setPruning(PrunTable, idx, xorVal);
          for (let j = 1, symState = SymState[symx]; (symState >>= 1) !== 0; j++) {
            if ((symState & 1) !== 1) continue;
            let idxx = symx * N_RAW;
            if (ISTFP) {
              idxx += CubieCube.FlipS2RF[CubieCube.FlipR2S[rawx] ^ j];
            } else {
              idxx += (RawConj as number[][])[rawx][j ^ ((SYM_E2C_MAGIC >> (j << 1)) & 3)];
            }
            if (CoordCube.getPruning(PrunTable, idxx) === check) {
              CoordCube.setPruning(PrunTable, idxx, xorVal);
              done++;
            }
          }
        }
      }
    }
  }

  static initTwistFlipPrun(fullInit: boolean): void {
    CoordCube.initRawSymPrun(
      CoordCube.TwistFlipPrun, null, null,
      CoordCube.TwistMove, CubieCube.SymStateTwist, 0x19603, fullInit);
  }

  static initSliceTwistPrun(fullInit: boolean): void {
    CoordCube.initRawSymPrun(
      CoordCube.UDSliceTwistPrun, CoordCube.UDSliceMove, CoordCube.UDSliceConj,
      CoordCube.TwistMove, CubieCube.SymStateTwist, 0x69603, fullInit);
  }

  static initSliceFlipPrun(fullInit: boolean): void {
    CoordCube.initRawSymPrun(
      CoordCube.UDSliceFlipPrun, CoordCube.UDSliceMove, CoordCube.UDSliceConj,
      CoordCube.FlipMove, CubieCube.SymStateFlip, 0x69603, fullInit);
  }

  static initMCPermPrun(fullInit: boolean): void {
    CoordCube.initRawSymPrun(
      CoordCube.MCPermPrun, CoordCube.MPermMove, CoordCube.MPermConj,
      CoordCube.CPermMove, CubieCube.SymStatePerm, 0x8ea34, fullInit);
  }

  static initPermCombPPrun(fullInit: boolean): void {
    CoordCube.initRawSymPrun(
      CoordCube.EPermCCombPPrun, CoordCube.CCombPMove, CoordCube.CCombPConj,
      CoordCube.EPermMove, CubieCube.SymStatePerm, 0x7d824, fullInit);
  }

  twist = 0;
  tsym = 0;
  flip = 0;
  fsym = 0;
  slice = 0;
  prun = 0;
  twistc = 0;
  flipc = 0;

  set(node: CoordCube): void {
    this.twist = node.twist;
    this.tsym = node.tsym;
    this.flip = node.flip;
    this.fsym = node.fsym;
    this.slice = node.slice;
    this.prun = node.prun;
    if (USE_CONJ_PRUN) {
      this.twistc = node.twistc;
      this.flipc = node.flipc;
    }
  }

  calcPruning(isPhase1: boolean): void {
    this.prun = Math.max(
      Math.max(
        CoordCube.getPruning(CoordCube.UDSliceTwistPrun,
          this.twist * N_SLICE + CoordCube.UDSliceConjF[(this.slice << 3) | this.tsym]),
        CoordCube.getPruning(CoordCube.UDSliceFlipPrun,
          this.flip * N_SLICE + CoordCube.UDSliceConjF[(this.slice << 3) | this.fsym])),
      Math.max(
        USE_CONJ_PRUN ? CoordCube.getPruning(CoordCube.TwistFlipPrun,
          (this.twistc >> 3) << 11 | CubieCube.FlipS2RF[this.flipc ^ (this.twistc & 7)]) : 0,
        USE_TWIST_FLIP_PRUN ? CoordCube.getPruning(CoordCube.TwistFlipPrun,
          this.twist << 11 | CubieCube.FlipS2RF[(this.flip << 3) | (this.fsym ^ this.tsym)]) : 0));
  }

  setWithPrun(cc: CubieCube, depth: number): boolean {
    this.twist = cc.getTwistSym();
    this.flip = cc.getFlipSym();
    this.tsym = this.twist & 7;
    this.twist = this.twist >> 3;

    this.prun = USE_TWIST_FLIP_PRUN ? CoordCube.getPruning(CoordCube.TwistFlipPrun,
      this.twist << 11 | CubieCube.FlipS2RF[this.flip ^ this.tsym]) : 0;
    if (this.prun > depth) return false;

    this.fsym = this.flip & 7;
    this.flip = this.flip >> 3;

    this.slice = cc.getUDSlice();
    this.prun = Math.max(this.prun, Math.max(
      CoordCube.getPruning(CoordCube.UDSliceTwistPrun,
        this.twist * N_SLICE + CoordCube.UDSliceConjF[(this.slice << 3) | this.tsym]),
      CoordCube.getPruning(CoordCube.UDSliceFlipPrun,
        this.flip * N_SLICE + CoordCube.UDSliceConjF[(this.slice << 3) | this.fsym])));
    if (this.prun > depth) return false;

    if (USE_CONJ_PRUN) {
      const pc = new CubieCube();
      CubieCube.CornConjugate(cc, 1, pc);
      CubieCube.EdgeConjugate(cc, 1, pc);
      this.twistc = pc.getTwistSym();
      this.flipc = pc.getFlipSym();
      this.prun = Math.max(this.prun,
        CoordCube.getPruning(CoordCube.TwistFlipPrun,
          (this.twistc >> 3) << 11 | CubieCube.FlipS2RF[this.flipc ^ (this.twistc & 7)]));
    }

    return this.prun <= depth;
  }

  doMovePrun(cc: CoordCube, m: number, isPhase1: boolean): number {
    this.slice = CoordCube.UDSliceMoveF[cc.slice * 18 + m];

    this.flip = CoordCube.FlipMoveF[cc.flip * 18 + CubieCube.Sym8Move[(m << 3) | cc.fsym]];
    this.fsym = (this.flip & 7) ^ cc.fsym;
    this.flip >>= 3;

    this.twist = CoordCube.TwistMoveF[cc.twist * 18 + CubieCube.Sym8Move[(m << 3) | cc.tsym]];
    this.tsym = (this.twist & 7) ^ cc.tsym;
    this.twist >>= 3;

    this.prun = Math.max(
      Math.max(
        CoordCube.getPruning(CoordCube.UDSliceTwistPrun,
          this.twist * N_SLICE + CoordCube.UDSliceConjF[(this.slice << 3) | this.tsym]),
        CoordCube.getPruning(CoordCube.UDSliceFlipPrun,
          this.flip * N_SLICE + CoordCube.UDSliceConjF[(this.slice << 3) | this.fsym])),
      USE_TWIST_FLIP_PRUN ? CoordCube.getPruning(CoordCube.TwistFlipPrun,
        this.twist << 11 | CubieCube.FlipS2RF[(this.flip << 3) | (this.fsym ^ this.tsym)]) : 0);
    return this.prun;
  }

  doMovePrunConj(cc: CoordCube, m0: number): number {
    const m = CubieCube.SymMove3[m0];
    this.flipc = CoordCube.FlipMoveF[(cc.flipc >> 3) * 18 + CubieCube.Sym8Move[(m << 3) | (cc.flipc & 7)]] ^ (cc.flipc & 7);
    this.twistc = CoordCube.TwistMoveF[(cc.twistc >> 3) * 18 + CubieCube.Sym8Move[(m << 3) | (cc.twistc & 7)]] ^ (cc.twistc & 7);
    return CoordCube.getPruning(CoordCube.TwistFlipPrun,
      (this.twistc >> 3) << 11 | CubieCube.FlipS2RF[this.flipc ^ (this.twistc & 7)]);
  }
}

// ---------------------------------------------------------------- Search
// Note: searchopt()/phase1opt() (OPTIMAL_SOLUTION) are omitted; the driver
// never requests optimal solutions (verbose is always 0).
const MAX_PRE_MOVES = 20;
const TRY_INVERSE = true;
const TRY_THREE_AXES = true;
const MIN_P1LENGTH_PRE = 7;
const MAX_DEPTH2 = 12;

// Java int division truncates toward zero; JS `/` does not.
const d3 = (x: number): number => x - (x % 3);

class Search {
  static USE_TWIST_FLIP_PRUN = USE_TWIST_FLIP_PRUN;
  static USE_COMBP_PRUN = USE_COMBP_PRUN;
  static USE_CONJ_PRUN = USE_CONJ_PRUN;
  static USE_SEPARATOR = 0x1;
  static INVERSE_SOLUTION = 0x2;
  static APPEND_LENGTH = 0x4;
  static OPTIMAL_SOLUTION = 0x8;

  move: number[] = new Array(31).fill(0);
  nodeUD: CoordCube[] = [];
  nodeRL: CoordCube[] = [];
  nodeFB: CoordCube[] = [];
  // Phase-1 coordinates as flat per-depth arrays (idx 0..21), used by
  // phase1Arr/setWithPrunArr instead of CoordCube objects: no method
  // calls, no object property traffic in the hot loop. Index of the node
  // at remaining depth r is r+1; its child (r-1) lives at index r.
  cSlice = new Int32Array(22);
  cFlip = new Int32Array(22);
  cFsym = new Int32Array(22);
  cTwist = new Int32Array(22);
  cTsym = new Int32Array(22);
  cPrun = new Int32Array(22);
  cFlipc = new Int32Array(22);
  cTwistc = new Int32Array(22);
  conjScratch = new CubieCube();
  selfSym = 0n;
  conjMask = 0;
  urfIdx = 0;
  length1 = 0;
  depth1 = 0;
  maxDep2 = 0;
  solLen = 0;
  sol: Solution | null = null;
  probe = 0;
  nodes = 0;
  nodeCap = 0;
  aborted = false;
  useLimit = false;
  probeBank = 0;
  probeMax = 0;
  probeMin = 0;
  verbose = 0;
  valid1 = 0;
  allowShorter = false;
  cc: CubieCube = new CubieCube();
  urfCubieCube: CubieCube[] = [];
  urfCoordCube: CoordCube[] = [];
  phase1Cubie: CubieCube[] = [];
  preMoveCubes: CubieCube[] = [];
  preMoves: number[] = new Array(MAX_PRE_MOVES).fill(0);
  preMoveLen = 0;
  maxPreMoves = 0;
  isRec = false;

  constructor() {
    for (let i = 0; i < 21; i++) {
      this.nodeUD.push(new CoordCube());
      this.nodeRL.push(new CoordCube());
      this.nodeFB.push(new CoordCube());
      this.phase1Cubie.push(new CubieCube());
    }
    for (let i = 0; i < 6; i++) {
      this.urfCubieCube.push(new CubieCube());
      this.urfCoordCube.push(new CoordCube());
    }
    for (let i = 0; i < MAX_PRE_MOVES + 1; i++) this.preMoveCubes.push(new CubieCube());
  }

  static init(): void {
    CoordCube.init(true);
  }

  solution(facelets: string, maxDepth: number, probeMax: number, probeMin: number, verbose: number): string {
    const check = this.verify(facelets);
    if (check !== 0) return 'Error ' + Math.abs(check);
    this.solLen = maxDepth + 1;
    this.probe = 0;
    this.nodes = 0;
    this.aborted = false;
    this.probeMax = probeMax;
    this.probeMin = Math.min(probeMin, probeMax);
    this.verbose = verbose;
    this.sol = null;
    this.isRec = false;
    CoordCube.init(false);
    this.initSearch();
    return this.search();
  }

  initSearch(): void {
    this.conjMask = (TRY_INVERSE ? 0 : 0x38) | (TRY_THREE_AXES ? 0 : 0x36);
    this.selfSym = this.cc.selfSymmetry();
    this.conjMask |= ((this.selfSym >> 16n) & 0xffffn) !== 0n ? 0x12 : 0;
    this.conjMask |= ((this.selfSym >> 32n) & 0xffffn) !== 0n ? 0x24 : 0;
    this.conjMask |= ((this.selfSym >> 48n) & 0xffffn) !== 0n ? 0x38 : 0;
    this.selfSym &= 0xffffffffffffn;
    this.maxPreMoves = this.conjMask > 7 ? 0 : MAX_PRE_MOVES;

    for (let i = 0; i < 6; i++) {
      this.urfCubieCube[i].copy(this.cc);
      this.urfCoordCube[i].setWithPrun(this.urfCubieCube[i], 20);
      this.cc.URFConjugate();
      if (i % 3 === 2) this.cc.invCubieCube();
    }
  }

  numberOfProbes(): number {
    return this.probe;
  }

  verify(facelets: string): number {
    let count = 0x000000;
    const f: number[] = new Array(54).fill(0);
    if (facelets.length < 54) return -1;
    const center = '' + facelets.charAt(U5) + facelets.charAt(R5) + facelets.charAt(F5)
      + facelets.charAt(D5) + facelets.charAt(L5) + facelets.charAt(B5);
    for (let i = 0; i < 54; i++) {
      const ci = center.indexOf(facelets.charAt(i));
      if (ci === -1) return -1;
      f[i] = ci;
      count += 1 << (f[i] << 2);
    }
    if (count !== 0x999999) return -1;
    toCubieCube(f, this.cc);
    return this.cc.verify();
  }

  phase1PreMoves(maxl: number, lm: number, cc: CubieCube, ssym: number): number {
    this.preMoveLen = this.maxPreMoves - maxl;
    if (this.isRec ? this.depth1 === this.length1 - this.preMoveLen
      : (this.preMoveLen === 0 || ((0x36FB7 >> lm) & 1) === 0)) {
      this.depth1 = this.length1 - this.preMoveLen;
      this.phase1Cubie[0] = cc;
      this.allowShorter = this.depth1 === MIN_P1LENGTH_PRE && this.preMoveLen !== 0;

      if (this.setWithPrunArr(this.depth1 + 1, cc, this.depth1)
        && this.phase1(this.depth1, ssym, -1) === 0) {
        return 0;
      }
    }

    if (maxl === 0 || this.preMoveLen + MIN_P1LENGTH_PRE >= this.length1) return 1;

    let skipMoves = CubieCube.getSkipMoves(ssym);
    if (maxl === 1 || this.preMoveLen + 1 + MIN_P1LENGTH_PRE >= this.length1) {
      skipMoves |= 0x36FB7;
    }

    lm = d3(lm);
    for (let m = 0; m < 18; m++) {
      if (m === lm || m === lm - 9 || m === lm + 9) {
        m += 2;
        continue;
      }
      if ((this.isRec && m !== this.preMoves[this.maxPreMoves - maxl]) || (skipMoves & (1 << m)) !== 0) {
        continue;
      }
      CubieCube.CornMult(CubieCube.moveCube[m], cc, this.preMoveCubes[maxl]);
      CubieCube.EdgeMult(CubieCube.moveCube[m], cc, this.preMoveCubes[maxl]);
      this.preMoves[this.maxPreMoves - maxl] = m;
      const ret = this.phase1PreMoves(maxl - 1, m, this.preMoveCubes[maxl], ssym & CubieCube.moveCubeSym32[m]);
      if (ret === 0) return 0;
    }
    return 1;
  }

  search(): string {
    for (this.length1 = this.isRec ? this.length1 : 0; this.length1 < this.solLen; this.length1++) {
      this.maxDep2 = Math.min(MAX_DEPTH2, this.solLen - this.length1 - 1);
      for (this.urfIdx = this.isRec ? this.urfIdx : 0; this.urfIdx < 6; this.urfIdx++) {
        if ((this.conjMask & (1 << this.urfIdx)) !== 0) continue;
        if (this.phase1PreMoves(this.maxPreMoves, -30, this.urfCubieCube[this.urfIdx], Number(this.selfSym & 0xffffn)) === 0) {
          return this.sol === null ? 'Error 8' : this.sol.toString();
        }
      }
    }
    return this.sol === null ? 'Error 7' : this.sol.toString();
  }

  // Length-dependent probe limit: once the best solution has length L,
  // only LIMIT(L) further probes are worth spending on it (+ bank).
  // len<=14 -> 0, 15 -> 12000, 16 -> 26000, 17 -> 45000, 18 -> 62000, 19+ -> 80000.
  limitFor(len: number): number {
    if (len <= 14) return 0;
    if (len === 15) return 12000;
    if (len === 16) return 20000;
    if (len === 17) return 30000;
    if (len === 18) return 75000;
    return 80000;
  }

  effectiveLimit(): number {
    if (this.sol === null) return this.probeMax;
    return Math.min(this.probeMax, this.limitFor(this.solLen) + Math.min(this.probeBank, BANK_CONTRIB_CAP));
  }

  initPhase2Pre(): number {
    this.isRec = false;
    if (this.probe >= (this.useLimit ? this.effectiveLimit() : (this.sol === null ? this.probeMax : this.probeMin))) return 0;
    ++this.probe;

    for (let i = this.valid1; i < this.depth1; i++) {
      CubieCube.CornMult(this.phase1Cubie[i], CubieCube.moveCube[this.move[i]], this.phase1Cubie[i + 1]);
      CubieCube.EdgeMult(this.phase1Cubie[i], CubieCube.moveCube[this.move[i]], this.phase1Cubie[i + 1]);
    }
    this.valid1 = this.depth1;

    let p2corn = this.phase1Cubie[this.depth1].getCPermSym();
    let p2csym = p2corn & 0xf;
    p2corn >>= 4;
    let p2edge = this.phase1Cubie[this.depth1].getEPermSym();
    let p2esym = p2edge & 0xf;
    p2edge >>= 4;
    let p2mid = this.phase1Cubie[this.depth1].getMPerm();
    let edgei = CubieCube.getPermSymInv(p2edge, p2esym, false);
    let corni = CubieCube.getPermSymInv(p2corn, p2csym, true);

    const lastMove = this.depth1 === 0 ? -1 : this.move[this.depth1 - 1];
    const lastPre = this.preMoveLen === 0 ? -1 : this.preMoves[this.preMoveLen - 1];

    let ret = 0;
    const p2switchMax = (this.preMoveLen === 0 ? 1 : 2) * (this.depth1 === 0 ? 1 : 2);
    for (let p2switch = 0, p2switchMask = (1 << p2switchMax) - 1;
      p2switch < p2switchMax; p2switch++) {
      if (((p2switchMask >> p2switch) & 1) !== 0) {
        p2switchMask &= ~(1 << p2switch);
        ret = this.initPhase2(p2corn, p2csym, p2edge, p2esym, p2mid, edgei, corni);
        if (ret === 0 || ret > 2) break;
        else if (ret === 2) p2switchMask &= 0x4 << p2switch;
      }
      if (p2switchMask === 0) break;
      if ((p2switch & 1) === 0 && this.depth1 > 0) {
        const m = std2ud[d3(lastMove) + 1];
        this.move[this.depth1 - 1] = ud2std[m] * 2 - this.move[this.depth1 - 1];

        p2mid = CoordCube.MPermMoveF[p2mid * 10 + m];
        p2corn = CoordCube.CPermMoveF[p2corn * 10 + CubieCube.SymMoveUDF[p2csym * 18 + m]];
        p2csym = CubieCube.SymMultF[((p2corn & 0xf) << 4) | p2csym];
        p2corn >>= 4;
        p2edge = CoordCube.EPermMoveF[p2edge * 10 + CubieCube.SymMoveUDF[p2esym * 18 + m]];
        p2esym = CubieCube.SymMultF[((p2edge & 0xf) << 4) | p2esym];
        p2edge >>= 4;
        corni = CubieCube.getPermSymInv(p2corn, p2csym, true);
        edgei = CubieCube.getPermSymInv(p2edge, p2esym, false);
      } else if (this.preMoveLen > 0) {
        const m = std2ud[d3(lastPre) + 1];
        this.preMoves[this.preMoveLen - 1] = ud2std[m] * 2 - this.preMoves[this.preMoveLen - 1];

        p2mid = CubieCube.MPermInv[CoordCube.MPermMoveF[CubieCube.MPermInv[p2mid] * 10 + m]];
        p2corn = CoordCube.CPermMoveF[(corni >> 4) * 10 + CubieCube.SymMoveUDF[(corni & 0xf) * 18 + m]];
        corni = (p2corn & ~0xf) | CubieCube.SymMultF[((p2corn & 0xf) << 4) | (corni & 0xf)];
        p2corn = CubieCube.getPermSymInv(corni >> 4, corni & 0xf, true);
        p2csym = p2corn & 0xf;
        p2corn >>= 4;
        p2edge = CoordCube.EPermMoveF[(edgei >> 4) * 10 + CubieCube.SymMoveUDF[(edgei & 0xf) * 18 + m]];
        edgei = (p2edge & ~0xf) | CubieCube.SymMultF[((p2edge & 0xf) << 4) | (edgei & 0xf)];
        p2edge = CubieCube.getPermSymInv(edgei >> 4, edgei & 0xf, false);
        p2esym = p2edge & 0xf;
        p2edge >>= 4;
      }
    }
    if (this.depth1 > 0) this.move[this.depth1 - 1] = lastMove;
    if (this.preMoveLen > 0) this.preMoves[this.preMoveLen - 1] = lastPre;
    return ret === 0 ? 0 : 2;
  }

  initPhase2(p2corn: number, p2csym: number, p2edge: number, p2esym: number, p2mid: number, edgei: number, corni: number): number {
    const prun = Math.max(
      CoordCube.getPruning(CoordCube.EPermCCombPPrun,
        (edgei >> 4) * CoordCube.N_COMB + CoordCube.CCombPConjF[(CubieCube.Perm2CombP[corni >> 4] & 0xff) * 16 + CubieCube.SymMultInvF[((edgei & 0xf) << 4) | (corni & 0xf)]]),
      Math.max(
        CoordCube.getPruning(CoordCube.EPermCCombPPrun,
          p2edge * CoordCube.N_COMB + CoordCube.CCombPConjF[(CubieCube.Perm2CombP[p2corn] & 0xff) * 16 + CubieCube.SymMultInvF[(p2esym << 4) | p2csym]]),
        CoordCube.getPruning(CoordCube.MCPermPrun,
          p2corn * CoordCube.N_MPERM + CoordCube.MPermConjF[p2mid * 16 + p2csym])));

    if (prun > this.maxDep2) return prun - this.maxDep2;

    let depth2: number;
    for (depth2 = this.maxDep2; depth2 >= prun; depth2--) {
      const ret = this.phase2(p2edge, p2esym, p2corn, p2csym, p2mid, depth2, this.depth1, 10);
      if (ret < 0) break;
      depth2 -= ret;
      this.solLen = 0;
      this.sol = new Solution();
      this.sol.setArgs(this.verbose, this.urfIdx, this.depth1);
      for (let i = 0; i < this.depth1 + depth2; i++) this.sol.appendSolMove(this.move[i]);
      for (let i = this.preMoveLen - 1; i >= 0; i--) this.sol.appendSolMove(this.preMoves[i]);
      this.solLen = this.sol.length;
    }

    if (depth2 !== this.maxDep2) {
      this.maxDep2 = Math.min(MAX_DEPTH2, this.solLen - this.length1 - 1);
      return this.probe >= (this.useLimit ? this.effectiveLimit() : this.probeMin) ? 0 : 1;
    }
    return 1;
  }

  // Array version of CoordCube.setWithPrun, writing into the per-depth
  // arrays at idx. Same values, same early-outs as the object version
  // (kept for urfCoordCube in initSearch). Reuses one scratch cube for
  // the conjugate instead of allocating per call.
  setWithPrunArr(idx: number, cc: CubieCube, depth: number): boolean {
    let twist = cc.getTwistSym();
    const flipSym = cc.getFlipSym();
    const tsym = twist & 7;
    twist >>= 3;
    let prun = USE_TWIST_FLIP_PRUN ? CoordCube.getPruning(CoordCube.TwistFlipPrun,
      twist << 11 | CubieCube.FlipS2RF[flipSym ^ tsym]) : 0;
    if (prun > depth) return false;
    const fsym = flipSym & 7;
    const flip = flipSym >> 3;
    const slice = cc.getUDSlice();
    prun = Math.max(prun, Math.max(
      CoordCube.getPruning(CoordCube.UDSliceTwistPrun,
        twist * N_SLICE + CoordCube.UDSliceConjF[(slice << 3) | tsym]),
      CoordCube.getPruning(CoordCube.UDSliceFlipPrun,
        flip * N_SLICE + CoordCube.UDSliceConjF[(slice << 3) | fsym])));
    if (prun > depth) return false;
    let twistc = 0, flipc = 0;
    if (USE_CONJ_PRUN) {
      const pc = this.conjScratch;
      CubieCube.CornConjugate(cc, 1, pc);
      CubieCube.EdgeConjugate(cc, 1, pc);
      twistc = pc.getTwistSym();
      flipc = pc.getFlipSym();
      prun = Math.max(prun,
        CoordCube.getPruning(CoordCube.TwistFlipPrun,
          (twistc >> 3) << 11 | CubieCube.FlipS2RF[flipc ^ (twistc & 7)]));
    }
    this.cTwist[idx] = twist; this.cTsym[idx] = tsym;
    this.cFlip[idx] = flip; this.cFsym[idx] = fsym;
    this.cSlice[idx] = slice; this.cPrun[idx] = prun;
    this.cTwistc[idx] = twistc; this.cFlipc[idx] = flipc;
    return prun <= depth;
  }

  // Phase-1 search over the per-depth coordinate arrays. Parent coords
  // live at index maxl+1, child coords are written at index maxl.
  // doMovePrun/doMovePrunConj are inlined here (same arithmetic, same
  // break/continue rules); the child's stored prun is the doMovePrun
  // value, exactly as with the CoordCube objects.
  phase1(maxl: number, ssym: number, lm: number): number {
    this.nodes++;
    if (this.nodeCap > 0 && this.nodes > this.nodeCap) {
      this.aborted = true;
      return 0;
    }
    const pIdx = maxl + 1;
    if (this.cPrun[pIdx] === 0 && maxl < 5) {
      if (this.allowShorter || maxl === 0) {
        this.depth1 -= maxl;
        const ret = this.initPhase2Pre();
        this.depth1 += maxl;
        return ret;
      } else {
        return 1;
      }
    }

    const skipMoves = CubieCube.getSkipMoves(ssym);
    const pSlice = this.cSlice[pIdx];
    const pFlip = this.cFlip[pIdx];
    const pFsym = this.cFsym[pIdx];
    const pTwist = this.cTwist[pIdx];
    const pTsym = this.cTsym[pIdx];
    const pFlipc = this.cFlipc[pIdx];
    const pTwistc = this.cTwistc[pIdx];
    const UDSliceMoveF = CoordCube.UDSliceMoveF;
    const FlipMoveF = CoordCube.FlipMoveF;
    const TwistMoveF = CoordCube.TwistMoveF;
    const UDSliceConjF = CoordCube.UDSliceConjF;
    const UDSliceTwistPrun = CoordCube.UDSliceTwistPrun;
    const UDSliceFlipPrun = CoordCube.UDSliceFlipPrun;
    const TwistFlipPrun = CoordCube.TwistFlipPrun;
    const FlipS2RF = CubieCube.FlipS2RF;
    const Sym8Move = CubieCube.Sym8Move;
    const cIdx = maxl;

    for (let axis = 0; axis < 18; axis += 3) {
      if (axis === lm || axis === lm - 9) continue;
      for (let power = 0; power < 3; power++) {
        const m = axis + power;

        if ((this.isRec && m !== this.move[this.depth1 - maxl])
          || (skipMoves !== 0 && (skipMoves & (1 << m)) !== 0)) {
          continue;
        }

        // --- inlined doMovePrun ---
        const slice = UDSliceMoveF[pSlice * 18 + m];
        let flip = FlipMoveF[pFlip * 18 + Sym8Move[(m << 3) | pFsym]];
        const fsym = (flip & 7) ^ pFsym;
        flip >>= 3;
        let twist = TwistMoveF[pTwist * 18 + Sym8Move[(m << 3) | pTsym]];
        const tsym = (twist & 7) ^ pTsym;
        twist >>= 3;
        // --- inlined doMovePrun (prun1 is what the child node stores) ---
        const prun1 = Math.max(
          Math.max(
            CoordCube.getPruning(UDSliceTwistPrun,
              twist * N_SLICE + UDSliceConjF[(slice << 3) | tsym]),
            CoordCube.getPruning(UDSliceFlipPrun,
              flip * N_SLICE + UDSliceConjF[(slice << 3) | fsym])),
          CoordCube.getPruning(TwistFlipPrun,
            twist << 11 | FlipS2RF[(flip << 3) | (fsym ^ tsym)]));
        if (prun1 > maxl) break;
        else if (prun1 === maxl) continue;

        // --- inlined doMovePrunConj ---
        const mc = CubieCube.SymMove3[m];
        const flipc = FlipMoveF[(pFlipc >> 3) * 18 + Sym8Move[(mc << 3) | (pFlipc & 7)]] ^ (pFlipc & 7);
        const twistc = TwistMoveF[(pTwistc >> 3) * 18 + Sym8Move[(mc << 3) | (pTwistc & 7)]] ^ (pTwistc & 7);
        const prunC = CoordCube.getPruning(TwistFlipPrun,
          (twistc >> 3) << 11 | FlipS2RF[flipc ^ (twistc & 7)]);
        if (prunC > maxl) break;
        else if (prunC === maxl) continue;

        this.cSlice[cIdx] = slice;
        this.cFlip[cIdx] = flip;
        this.cFsym[cIdx] = fsym;
        this.cTwist[cIdx] = twist;
        this.cTsym[cIdx] = tsym;
        this.cPrun[cIdx] = prun1;
        this.cFlipc[cIdx] = flipc;
        this.cTwistc[cIdx] = twistc;
        this.move[this.depth1 - maxl] = m;
        this.valid1 = Math.min(this.valid1, this.depth1 - maxl);
        const ret = this.phase1(maxl - 1, ssym & CubieCube.moveCubeSym32[m], axis);
        if (ret === 0) return 0;
        else if (ret >= 2) break;
      }
    }
    return 1;
  }

  phase2(edge: number, esym: number, corn: number, csym: number, mid: number, maxl: number, depth: number, lm: number): number {
    if (edge === 0 && corn === 0 && mid === 0) return maxl;
    const moveMask = ckmv2bit[lm];
    for (let m = 0; m < 10; m++) {
      if (((moveMask >> m) & 1) !== 0) {
        m += (0x42 >> m) & 3;
        continue;
      }
      const midx = CoordCube.MPermMoveF[mid * 10 + m];
      let cornx = CoordCube.CPermMoveF[corn * 10 + CubieCube.SymMoveUDF[csym * 18 + m]];
      const csymx = CubieCube.SymMultF[((cornx & 0xf) << 4) | csym];
      cornx >>= 4;
      let edgex = CoordCube.EPermMoveF[edge * 10 + CubieCube.SymMoveUDF[esym * 18 + m]];
      const esymx = CubieCube.SymMultF[((edgex & 0xf) << 4) | esym];
      edgex >>= 4;
      const edgei = CubieCube.getPermSymInv(edgex, esymx, false);
      const corni = CubieCube.getPermSymInv(cornx, csymx, true);

      let prun = CoordCube.getPruning(CoordCube.EPermCCombPPrun,
        (edgei >> 4) * CoordCube.N_COMB + CoordCube.CCombPConjF[(CubieCube.Perm2CombP[corni >> 4] & 0xff) * 16 + CubieCube.SymMultInvF[((edgei & 0xf) << 4) | (corni & 0xf)]]);
      if (prun > maxl + 1) return maxl - prun + 1;
      else if (prun >= maxl) {
        m += ((0x42 >> m) & 3) & (maxl - prun);
        continue;
      }
      prun = Math.max(
        CoordCube.getPruning(CoordCube.MCPermPrun,
          cornx * CoordCube.N_MPERM + CoordCube.MPermConjF[midx * 16 + csymx]),
        CoordCube.getPruning(CoordCube.EPermCCombPPrun,
          edgex * CoordCube.N_COMB + CoordCube.CCombPConjF[(CubieCube.Perm2CombP[cornx] & 0xff) * 16 + CubieCube.SymMultInvF[(esymx << 4) | csymx]]));
      if (prun >= maxl) {
        m += ((0x42 >> m) & 3) & (maxl - prun);
        continue;
      }
      const ret = this.phase2(edgex, esymx, cornx, csymx, midx, maxl - 1, depth + 1, m);
      if (ret >= 0) {
        this.move[depth] = ud2std[m];
        return ret;
      }
      if (ret < -2) break;
      if (ret < -1) m += (0x42 >> m) & 3;
    }
    return -1;
  }
}

// ---------------------------------------------------------------- Driver
// Server sets MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR; the older local
// convention used INPUT_DIR / OUTPUT_DIR; defaults are /input / /output.
// Positional args (node main.ts <inputDir> <outputDir>) override env, for the
// repo's self-test workflow; grading runs with env vars and no args.
const _ARG_IN = process.argv[2] && process.argv[2] !== 'selftest' ? process.argv[2] : undefined;
const _ARG_OUT = process.argv[3] ?? undefined;
const INPUT_DIR = _ARG_IN ?? process.env.MAKEFUN_INPUT_DIR ?? process.env.INPUT_DIR ?? '/input';
const OUTPUT_DIR = _ARG_OUT ?? process.env.MAKEFUN_OUTPUT_DIR ?? process.env.OUTPUT_DIR ?? '/output';

// Fixed work budgets (never the clock): probe/node budgets only.
// Pass 1: cheap first solutions (probeMax 100,000, flat probeMin 3,000).
// Pass 2: re-solve easiest-first with a pooled probe budget and the
// length-dependent LIMIT + bank. Node cap = 240 nodes/probe (calibrated:
// practice cubes run 38-114 nodes/probe, median ~60; 4x typical).
const MAX_DEPTH = 21;
const PROBE_MAX = 100000;
const PASS1_PROBE_MIN = 3000;
const TOTAL_LEFT = 480000;
const BANK_CAP = 40000;
const BANK_CONTRIB_CAP = 20000; // max bank added to any one cube's effective limit
const NODES_PER_PROBE = 240;

// Length-dependent probe limit, shared with Search.limitFor.
function limitForLen(len: number): number {
  if (len <= 14) return 0;
  if (len === 15) return 12000;
  if (len === 16) return 20000;
  if (len === 17) return 30000;
  if (len === 18) return 75000;
  return 80000;
}

function applyMovesAndCheckSolved(facelets: string, moves: number[]): boolean {
  // Parse facelets to a cubie cube (centre-mapped), apply the moves in
  // order (right multiplication by the move cube: state = state * move,
  // verified empirically against the kit checker), and check for identity.
  const center = '' + facelets.charAt(U5) + facelets.charAt(R5) + facelets.charAt(F5)
    + facelets.charAt(D5) + facelets.charAt(L5) + facelets.charAt(B5);
  const f: number[] = new Array(54).fill(0);
  for (let i = 0; i < 54; i++) f[i] = center.indexOf(facelets.charAt(i));
  const cc = new CubieCube();
  toCubieCube(f, cc);
  const tmp = new CubieCube();
  for (const m of moves) {
    CubieCube.CornMult(cc, CubieCube.moveCube[m], tmp);
    CubieCube.EdgeMult(cc, CubieCube.moveCube[m], tmp);
    cc.copy(tmp);
  }
  for (let i = 0; i < 8; i++) if (cc.ca[i] !== i) return false;
  for (let i = 0; i < 12; i++) if (cc.ea[i] !== i * 2) return false;
  return true;
}

// Merge maximal runs of same-axis moves (axis = face % 3: U/D, R/L, F/B
// commute), summing powers per face mod 4. Net cube state is unchanged;
// always verify() after cleaning. Usually saves 0 moves, but free.
function cleanMoves(moves: number[]): number[] {
  const out: number[] = [];
  let i = 0;
  while (i < moves.length) {
    const axis = ((moves[i] / 3) | 0) % 3;
    let j = i;
    const pow = new Map<number, number>();
    const order: number[] = [];
    while (j < moves.length && (((moves[j] / 3) | 0) % 3) === axis) {
      const f = (moves[j] / 3) | 0;
      if (!pow.has(f)) { pow.set(f, 0); order.push(f); }
      pow.set(f, (pow.get(f)! + (moves[j] % 3) + 1) % 4);
      j++;
    }
    for (const f of order) {
      const p = pow.get(f)!;
      if (p !== 0) out.push(f * 3 + (p - 1));
    }
    i = j;
  }
  return out;
}

function parseSolution(str: string): number[] {
  const toks = str.trim().split(/\s+/).filter((t) => t.length > 0);
  return toks.map((t) => MOVE_NAMES.indexOf(t));
}

function solveOne(facelets: string, probeMax: number, probeMin: number,
  useLimit: boolean, bank: number, nodeCap: number, maxDepth: number = MAX_DEPTH): { moves: number[]; probes: number; nodes: number; error: string | null } {
  const search = new Search();
  search.useLimit = useLimit;
  search.probeBank = bank;
  search.nodeCap = nodeCap;
  const str = search.solution(facelets, maxDepth, probeMax, probeMin, 0);
  if (str.startsWith('Error')) return { moves: [], probes: search.numberOfProbes(), nodes: search.nodes, error: str };
  return { moves: parseSolution(str), probes: search.numberOfProbes(), nodes: search.nodes, error: null };
}

function writeSolution(id: string, moves: number[]): void {
  // Write tmp then rename, so a partial file is never left as the answer.
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  const tmp = join(OUTPUT_DIR, id, '.solution.txt.tmp');
  writeFileSync(tmp, moves.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
  renameSync(tmp, join(OUTPUT_DIR, id, 'solution.txt'));
}


// ---------------------------------------------------------------- Ported from Claude (2026-11-30)
// Change 2: MITM window polisher (Polisher class). Change 3: first-move
// prefix variants. Change 1 (speed) was already in v4, better — not ported.
function cubieToFacelets(cc: CubieCube): string {
  const f: number[] = new Array(54).fill(0);
  for (let i = 0; i < 54; i++) f[i] = Math.floor(i / 9);
  for (let i = 0; i < 8; i++) {
    const j = cc.ca[i] & 7, ori = cc.ca[i] >> 3;
    for (let n = 0; n < 3; n++) f[cornerFacelet[i][(n + ori) % 3]] = Math.floor(cornerFacelet[j][n] / 9);
  }
  for (let i = 0; i < 12; i++) {
    const j = cc.ea[i] >> 1, ori = cc.ea[i] & 1;
    for (let n = 0; n < 2; n++) f[edgeFacelet[i][(n + ori) % 2]] = Math.floor(edgeFacelet[j][n] / 9);
  }
  return f.map((c) => 'URFDLB'[c]).join('');
}
function faceletsToCubie(fl: string): CubieCube {
  const f = [...fl].map((ch) => 'URFDLB'.indexOf(ch));
  const cc = new CubieCube();
  toCubieCube(f, cc);
  return cc;
}
function invSeq(a: number[]): number[] {
  const o: number[] = [];
  for (let i = a.length - 1; i >= 0; i--) o.push(Math.floor(a[i] / 3) * 3 + (2 - (a[i] % 3)));
  return o;
}

class Polisher {
  D: number;
  cperm = new Uint8Array(18 * 8); cori = new Uint8Array(18 * 8);
  eperm = new Uint8Array(18 * 12); eori = new Uint8Array(18 * 12);
  ZL = new Int32Array(20 * 24); ZH = new Int32Array(20 * 24);
  bits: number; mask: number;
  tagT: Int32Array; depT: Uint8Array; // depT 0 = empty, else depth+1
  stack: Uint8Array; // per-level states 20 bytes
  nodes = 0;
  constructor(D: number, bits: number) {
    this.D = D; this.bits = bits; this.mask = (1 << bits) - 1;
    for (let m = 0; m < 18; m++) {
      const c = CubieCube.moveCube[m];
      for (let i = 0; i < 8; i++) { this.cperm[m * 8 + i] = c.ca[i] & 7; this.cori[m * 8 + i] = c.ca[i] >> 3; }
      for (let i = 0; i < 12; i++) { this.eperm[m * 12 + i] = c.ea[i] >> 1; this.eori[m * 12 + i] = c.ea[i] & 1; }
    }
    let s = 0x9E3779B9 | 0;
    const rnd = () => { s ^= s << 13; s ^= s >>> 17; s ^= s << 5; return s | 0; }; // deterministic xorshift
    for (let i = 0; i < 20 * 24; i++) { this.ZL[i] = rnd(); this.ZH[i] = rnd(); }
    this.tagT = new Int32Array(1 << bits); this.depT = new Uint8Array(1 << bits);
    this.stack = new Uint8Array(32 * 20);
    this.build();
  }
  apply(src: Uint8Array, so: number, m: number, dst: Uint8Array, d0: number): void {
    const cp = this.cperm, co = this.cori, ep = this.eperm, eo = this.eori;
    const m8 = m * 8, m12 = m * 12;
    for (let i = 0; i < 8; i++) {
      const v = src[so + cp[m8 + i]];
      let o = (v >> 3) + co[m8 + i]; if (o >= 3) o -= 3;
      dst[d0 + i] = (v & 7) | (o << 3);
    }
    for (let i = 0; i < 12; i++) dst[d0 + 8 + i] = src[so + 8 + ep[m12 + i]] ^ eo[m12 + i];
  }
  hash(a: Uint8Array, o: number): void {
    let lo = 0, hi = 0;
    for (let i = 0; i < 20; i++) { const k = i * 24 + a[o + i]; lo ^= this.ZL[k]; hi ^= this.ZH[k]; }
    this.hLo = lo; this.hHi = hi;
  }
  hLo = 0; hHi = 0;
  // returns depth or -1
  lookup(a: Uint8Array, o: number): number {
    this.hash(a, o);
    let slot = (this.hHi >>> (32 - this.bits)) & this.mask; const tag = this.hLo;
    for (;;) {
      const d = this.depT[slot];
      if (d === 0) return -1;
      if (this.tagT[slot] === tag) return d - 1;
      slot = (slot + 1) & this.mask;
    }
  }
  insert(a: Uint8Array, o: number, depth: number): void {
    this.hash(a, o);
    let slot = (this.hHi >>> (32 - this.bits)) & this.mask; const tag = this.hLo;
    for (;;) {
      const d = this.depT[slot];
      if (d === 0) { this.tagT[slot] = tag; this.depT[slot] = depth + 1; return; }
      if (this.tagT[slot] === tag) { if (depth + 1 < d) this.depT[slot] = depth + 1; return; }
      slot = (slot + 1) & this.mask;
    }
  }
  static allowed(last: number, face: number): boolean {
    if (last < 0) return true;
    if (last === face) return false;
    if (face < 3 && last === face + 3) return false; // order U<D, R<L, F<B
    return true;
  }
  build(): void {
    const st = this.stack;
    for (let i = 0; i < 8; i++) st[i] = i;
    for (let i = 0; i < 12; i++) st[8 + i] = i << 1;
    this.insert(st, 0, 0);
    const rec = (lvl: number, last: number): void => {
      if (lvl === this.D) return;
      for (let f = 0; f < 6; f++) {
        if (!Polisher.allowed(last, f)) continue;
        for (let p = 0; p < 3; p++) {
          this.apply(st, lvl * 20, f * 3 + p, st, (lvl + 1) * 20);
          this.insert(st, (lvl + 1) * 20, lvl + 1);
          rec(lvl + 1, f);
        }
      }
    };
    rec(0, -1);
  }
  // DFS: from state at level lvl (right-mult moves) find path to identity of total remaining <= rem
  best = 99; bestPath: number[] = []; path: number[] = new Array(32).fill(0);
  dfs(lvl: number, last: number, rem: number): void {
    const st = this.stack;
    this.nodes++;
    const d = this.lookup(st, lvl * 20);
    if (d >= 0 && lvl + d < this.best) {
      this.best = lvl + d;
      this.bestPath = this.path.slice(0, lvl);
      // append table path
      const tmp = new Uint8Array(40); const t2 = new Uint8Array(20);
      tmp.set(st.subarray(lvl * 20, lvl * 20 + 20), 0);
      let cur = 0, other = 20, dd = d;
      while (dd > 0) {
        let found = false;
        for (let m = 0; m < 18 && !found; m++) {
          this.apply(tmp, cur, m, tmp, other);
          if (this.lookup(tmp, other) === dd - 1) { this.bestPath.push(m); const t = cur; cur = other; other = t; dd--; found = true; }
        }
        if (!found) { this.best = 99; this.bestPath = []; return; } // hash false-positive guard
      }
      void t2;
    }
    if (rem <= 0) return;
    for (let f = 0; f < 6; f++) {
      if (!Polisher.allowed(last, f)) continue;
      for (let p = 0; p < 3; p++) {
        this.apply(st, lvl * 20, f * 3 + p, st, (lvl + 1) * 20);
        this.path[lvl] = f * 3 + p;
        this.dfs(lvl + 1, f, Math.min(rem - 1, this.best - 2 - lvl));
      }
    }
  }
  // find a sequence strictly shorter than window (len k) equal to window cube; returns replacement or null
  shorter(win: number[]): number[] | null {
    const st = this.stack;
    for (let i = 0; i < 8; i++) st[i] = i;
    for (let i = 0; i < 12; i++) st[8 + i] = i << 1;
    const tmp = new Uint8Array(20);
    for (const m of win) { this.apply(st, 0, m, tmp, 0); st.set(tmp, 0); }
    // st now = C_W ; solve C_W * Y = id -> Y = W^-1
    this.best = win.length; this.bestPath = [];
    this.dfs(0, -1, win.length - 1 - this.D);
    if (this.best >= win.length || this.bestPath.length === 0 && this.best > 0) return null;
    // Y = bestPath; W' = inverse(Y)
    const Y = this.bestPath;
    const out: number[] = [];
    for (let i = Y.length - 1; i >= 0; i--) out.push(Math.floor(Y[i] / 3) * 3 + (2 - (Y[i] % 3)));
    return out;
  }
  polish(moves: number[], maxWin: number): number[] {
    let sol = moves.slice();
    let improved = true;
    while (improved) {
      improved = false;
      for (let k = 2; k <= Math.min(maxWin, sol.length) && !improved; k++) {
        for (let i = 0; i + k <= sol.length; i++) {
          const rep = this.shorter(sol.slice(i, i + k));
          if (rep !== null) { sol = sol.slice(0, i).concat(rep, sol.slice(i + k)); improved = true; break; }
        }
      }
    }
    return sol;
  }
}

let POLISHER: Polisher | null = null;
function polishMoves(facelets: string, moves: number[]): number[] {
  if (POLISHER === null) POLISHER = new Polisher(5, 21);
  const p = POLISHER.polish(moves, POLISH_WIN);
  return p.length < moves.length && applyMovesAndCheckSolved(facelets, p) ? p : moves;
}
const POLISH_WIN = 11;       // max window length for MITM polishing
const VARIANT_PROBES = 2500;     // probes per 1-move-prefix variant
const VARIANT_BUDGET = 180000;   // total variant probes over all cubes (deterministic work cap, ~2 cubes)
const VARIANT_MIN_LEN = 17;  // only try prefix variants when current length >= this

function twoPhase(facelets: string, maxDepth: number, probeMax: number, probeMin: number): number[] | null {
  const r = solveOne(facelets, probeMax, probeMin, false, 0, probeMax * NODES_PER_PROBE, maxDepth);
  if (r.error !== null) return null;
  return r.moves;
}

// Try "one arbitrary first move, then two-phase" on both the cube and its inverse.
function tryPrefixVariants(facelets: string, best: number): number[] | null {
  const base = faceletsToCubie(facelets);
  const baseInv = new CubieCube(); baseInv.copy(base); baseInv.invCubieCube();
  for (let inv = 0; inv < 2; inv++) {
    const src = inv === 0 ? base : baseInv;
    for (let m = 0; m < 18; m++) {
      const cc = new CubieCube(); const tmp = new CubieCube();
      CubieCube.CornMult(src, CubieCube.moveCube[m], tmp); CubieCube.EdgeMult(src, CubieCube.moveCube[m], tmp);
      cc.copy(tmp);
      const r = twoPhase(cubieToFacelets(cc), best - 2, VARIANT_PROBES, VARIANT_PROBES);
      if (r === null) continue;
      const full = inv === 0 ? [m, ...r] : invSeq([m, ...r]);
      if (full.length < best && applyMovesAndCheckSolved(facelets, full)) return full;
    }
  }
  return null;
}

function runSelftest(): void {
  // Self-contained checks for the repo workflow (`node main.ts selftest`):
  // a solved cube needs 0 moves, and one fixed 16-move scramble must solve
  // in <= 22 moves with a verified solution. No files are read or written.
  let ok = true;
  const solved = 'UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB';
  if (!applyMovesAndCheckSolved(solved, [])) { console.error('selftest: solved cube check FAILED'); ok = false; }
  else console.error('selftest: solved cube OK (0 moves)');
  const scramble = 'LDDUULLLRUFFRRDBBDBDBUFFDFDFDLBDRFUBURULLBRLRLRFBBURFU';
  const r = solveOne(scramble, PROBE_MAX, PASS1_PROBE_MIN, false, 0, 0);
  if (r.error !== null) { console.error(`selftest: scramble FAILED ${r.error}`); ok = false; }
  else {
    const moves = cleanMoves(r.moves);
    const verified = applyMovesAndCheckSolved(scramble, moves);
    console.error(`selftest: scramble solved in ${moves.length} moves, verified=${verified}`);
    if (!verified || moves.length > 22) { console.error('selftest: scramble check FAILED'); ok = false; }
  }
  console.error(ok ? 'selftest: PASS' : 'selftest: FAIL');
  process.exitCode = ok ? 0 : 1;
}

function main(): void {
  initUtilStatics();
  CubieCube.initStatics();
  const t0 = Date.now();
  Search.init(); // full init (all pruning tables to max depth).
  console.error(`init done in ${Date.now() - t0} ms`);
  if (process.argv[2] === 'selftest') { runSelftest(); return; }
  const ids = readdirSync(INPUT_DIR).sort();
  const faceletsById = new Map<string, string>();
  for (const id of ids) {
    faceletsById.set(id, readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').replace(/\s+/g, ''));
  }

  // ---- Pass 1: cheap first solution for every cube, written immediately.
  const best = new Map<string, { moves: number[]; probes: number }>();
  for (const id of ids) {
    const t1 = Date.now();
    const facelets = faceletsById.get(id)!;
    let r = solveOne(facelets, PROBE_MAX, PASS1_PROBE_MIN, false, 0, 0);
    if (r.error !== null) {
      // Fallback: first solution only, no probeMin, larger probeMax.
      const r2 = solveOne(facelets, 1000000, 0, false, 0, 0);
      if (r2.error === null) r = r2;
    }
    if (r.error !== null) {
      console.error(`${id}: PASS1 FAILED ${r.error}`);
      writeSolution(id, []);
      best.set(id, { moves: [], probes: r.probes });
      continue;
    }
    let moves = cleanMoves(r.moves);
    if (!applyMovesAndCheckSolved(facelets, moves)) {
      console.error(`${id}: WARNING cleaned solution did not verify, keeping uncleaned`);
      moves = r.moves;
    }
    writeSolution(id, moves);
    best.set(id, { moves, probes: r.probes });
    console.error(`${id}: pass1 ${moves.length} moves, probes=${r.probes}, ${Date.now() - t1} ms`);
  }

  // ---- Pass 2: easiest-first, pooled probe budget, LIMIT + bank.
  const order = [...ids].sort((a, b) => {
    const la = best.get(a)!.moves.length, lb = best.get(b)!.moves.length;
    return la !== lb ? la - lb : (a < b ? -1 : 1);
  });
  let totalLeft = TOTAL_LEFT;
  let bank = 0;
  for (const id of order) {
    if (totalLeft <= 0) { console.error(`${id}: pass2 skipped, pool exhausted`); continue; }
    const cur = best.get(id)!;
    if (cur.moves.length === 0) continue;
    const base = limitForLen(cur.moves.length);
    const cap = Math.min(base + bank, totalLeft);
    if (cap <= 0) continue;
    const t1 = Date.now();
    const facelets = faceletsById.get(id)!;
    const nodeCap = cap * NODES_PER_PROBE;
    const r = solveOne(facelets, cap, 0, true, bank, nodeCap);
    totalLeft -= r.probes;
    if (r.error !== null) {
      console.error(`${id}: pass2 ${r.error} (probes=${r.probes}, cap=${cap}, bank=${bank}, totalLeft=${totalLeft})`);
      continue;
    }
    let moves = cleanMoves(r.moves);
    if (!applyMovesAndCheckSolved(facelets, moves)) {
      console.error(`${id}: WARNING pass2 cleaned solution did not verify, keeping uncleaned`);
      moves = r.moves;
    }
    const improved = moves.length < cur.moves.length;
    if (improved) {
      writeSolution(id, moves);
      best.set(id, { moves, probes: r.probes });
    }
    // Bank: unspent part of this cube's base budget rolls forward (capped).
    bank = Math.min(BANK_CAP, bank + Math.max(0, base - r.probes));
    console.error(`${id}: pass2 ${improved ? 'IMPROVED ' : 'kept '}${cur.moves.length}->${moves.length} moves, probes=${r.probes}, cap=${cap}, bank=${bank}, totalLeft=${totalLeft}, ${Date.now() - t1} ms`);
  }

  // ---- Pass 3a: MITM window polish of every final solution (verified, keep only if shorter).
  for (const id of ids) {
    const cur = best.get(id)!;
    if (cur.moves.length === 0) continue;
    const t1 = Date.now();
    const facelets = faceletsById.get(id)!;
    const polished = polishMoves(facelets, cur.moves);
    if (polished.length < cur.moves.length) {
      writeSolution(id, polished);
      best.set(id, { moves: polished, probes: cur.probes });
      console.error(`${id}: polish ${cur.moves.length}->${polished.length} moves, ${Date.now() - t1} ms`);
    } else {
      console.error(`${id}: polish no gain, ${Date.now() - t1} ms`);
    }
  }

  // ---- Pass 3b: first-move variants, longest first, fixed probe budget (no clock).
  let variantBudget = VARIANT_BUDGET;
  const vorder = [...ids].filter((id) => best.get(id)!.moves.length >= VARIANT_MIN_LEN)
    .sort((a, b) => best.get(b)!.moves.length - best.get(a)!.moves.length || (a < b ? -1 : 1));
  for (const id of vorder) {
    for (let round = 0; round < 2 && variantBudget >= 36 * VARIANT_PROBES; round++) {
      variantBudget -= 36 * VARIANT_PROBES;
      const cur = best.get(id)!;
      const t1 = Date.now();
      const facelets = faceletsById.get(id)!;
      const v = tryPrefixVariants(facelets, cur.moves.length);
      if (v === null) {
        console.error(`${id}: variants round ${round} no gain, budget left ${variantBudget}, ${Date.now() - t1} ms`);
        break;
      }
      const polished = polishMoves(facelets, v);
      writeSolution(id, polished);
      best.set(id, { moves: polished, probes: cur.probes });
      console.error(`${id}: variants ${cur.moves.length}->${polished.length} moves, budget left ${variantBudget}, ${Date.now() - t1} ms`);
      if (polished.length < VARIANT_MIN_LEN) break;
    }
  }
  console.error(`total ${Date.now() - t0} ms`);
}

main();
