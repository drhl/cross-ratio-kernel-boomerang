#!/usr/bin/env python3
"""
09_export_groestl512_sat_cnf.py
===============================================================================
Zero-Dependency Tower-Field Algebraic SAT DIMACS CNF Exporter & Soundness Suite
for Five-Full-Round Official SHA-3 Finalist Groestl-512 (P1024 & Q1024) Across
All 3^{K_S3} Middle-Layer Edge States (Section V-C).

Encodes the exact 5-round forced-shift boomerang equations over the composite
tower field GF(2^8)/0x11B ~= F_4[z]/(z^2 + z + 0xbc)[y]/(y^2 + y + 0xb0) where
Tr_{GF(2^8)/GF(2)}(x) is literally bit 7 of the tower basis:
  - Field multiplication: 27 AND gates
  - Field inversion:      36 AND gates (689 clauses)
  - Trace Tr(1/p) == 0:   22 AND gates (423 clauses)
  - Full 5R P1024 dc=3 (K_S3 = 30, all 3^{30} states):
      * Monolithic (all b):         27,048 vars, 112,947 clauses (6,038 ANDs)
      * Per split-b cube (+traces): 26,281 vars, 109,823 clauses (5,822 ANDs)
      * Per split-b cube (compact): 20,399 vars,  87,231 clauses (4,470 ANDs)

Usage:
  python -B code/09_export_groestl512_sat_cnf.py --self-test
  python -B code/09_export_groestl512_sat_cnf.py --variant P --dc 3 --dump-dimacs p1024_dc3.cnf
===============================================================================
"""
from __future__ import annotations
import argparse
import itertools
import json
import os
import sys
import time
import numpy as np

# =============================================================================
# 1. SELF-CONTAINED GF(2^8)/0x11B, FIPS 197 S_AES, GROESTL B_G & TOWER FIELD
# =============================================================================
def _gf_mul_11b(a: int, b: int) -> int:
    r = 0
    for _ in range(8):
        if b & 1:
            r ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return r


MUL = np.array([[_gf_mul_11b(a, b) for b in range(256)] for a in range(256)], dtype=np.uint8)
INV = np.zeros(256, dtype=np.uint8)
for _a in range(1, 256):
    INV[_a] = int(np.where(MUL[_a] == 1)[0][0])


def _aes_aff_lin(x: int) -> int:
    out = 0
    for i in range(8):
        bit = (
            (x >> i)
            ^ (x >> ((i + 4) % 8))
            ^ (x >> ((i + 5) % 8))
            ^ (x >> ((i + 6) % 8))
            ^ (x >> ((i + 7) % 8))
        ) & 1
        out ^= bit << i
    return out


A_LIN = np.array([_aes_aff_lin(x) for x in range(256)], dtype=np.uint8)
A_LIN_INV = np.argsort(A_LIN).astype(np.uint8)
S_AES = np.array([int(A_LIN[INV[x]]) ^ 0x63 for x in range(256)], dtype=np.uint8)
S_AES_INV = np.argsort(S_AES).astype(np.uint8)
assert int(S_AES[0x00]) == 0x63 and int(S_AES[0x53]) == 0xED and int(S_AES[0xFF]) == 0x16

TR = np.zeros(256, dtype=np.uint8)
for _x in range(256):
    _t, _c = 0, _x
    for _ in range(8):
        _t ^= _c
        _c = int(MUL[_c, _c])
    TR[_x] = _t

W1, W2 = 0xBC, 0xBD
assert (int(MUL[W1, W1]) ^ W1 ^ 1) == 0 and (int(MUL[W2, W2]) ^ W2 ^ 1) == 0
L_W1 = A_LIN[MUL[W1, A_LIN_INV]]
L_W2 = A_LIN[MUL[W2, A_LIN_INV]]

_BG_ROW = [2, 2, 3, 4, 5, 3, 5, 7]
B_G = np.array([[_BG_ROW[(c - r) % 8] for c in range(8)] for r in range(8)], dtype=np.uint8)
_BGI_ROW = [0x13, 0x5A, 0x54, 0x72, 0x50, 0xDF, 0x45, 0x53]
B_G_INV = np.array([[_BGI_ROW[(c - r) % 8] for c in range(8)] for r in range(8)], dtype=np.uint8)
for _i in range(8):
    for _j in range(8):
        _acc = 0
        for _k in range(8):
            _acc ^= int(MUL[B_G[_i, _k], B_G_INV[_k, _j]])
        assert _acc == (1 if _i == _j else 0)

SHIFTS_1024 = {"P": [0, 1, 2, 3, 4, 5, 6, 11], "Q": [1, 3, 5, 11, 0, 2, 4, 6]}
AES_MC = np.array([[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]], dtype=np.uint8)
AES_IMC = np.array([[14, 11, 13, 9], [9, 14, 11, 13], [13, 9, 14, 11], [11, 13, 9, 14]], dtype=np.uint8)

# Composite tower isomorphism T: GF(2^8)/0x11B -> F_4[z]/(z^2+z+0xbc)[y]/(y^2+y+0xb0)
_TOWER_W = 0xBC
_TOWER_Z = 0x5C
_TOWER_WZ = int(MUL[_TOWER_W, _TOWER_Z])
_TOWER_Y = 0xF2
assert (int(MUL[_TOWER_Z, _TOWER_Z]) ^ _TOWER_Z ^ _TOWER_W) == 0
assert (int(MUL[_TOWER_Y, _TOWER_Y]) ^ _TOWER_Y ^ _TOWER_WZ) == 0
TOWER_BASIS = [
    1, _TOWER_W, _TOWER_Z, _TOWER_WZ,
    _TOWER_Y, int(MUL[_TOWER_W, _TOWER_Y]), int(MUL[_TOWER_Z, _TOWER_Y]), int(MUL[_TOWER_WZ, _TOWER_Y]),
]
assert [int(TR[b]) for b in TOWER_BASIS] == [0, 0, 0, 0, 0, 0, 0, 1]

MAT_B = np.array([[(TOWER_BASIS[c] >> r) & 1 for c in range(8)] for r in range(8)], dtype=np.uint8)


def _gf2_inv8(mat: np.ndarray) -> np.ndarray:
    aug = np.hstack([mat.copy(), np.eye(8, dtype=np.uint8)])
    for col in range(8):
        piv = col + int(np.where(aug[col:, col] == 1)[0][0])
        aug[[col, piv]] = aug[[piv, col]]
        for r in range(8):
            if r != col and aug[r, col]:
                aug[r] ^= aug[col]
    inv = aug[:, 8:].copy()
    assert np.array_equal((mat @ inv) & 1, np.eye(8, dtype=np.uint8))
    return inv


MAT_T = _gf2_inv8(MAT_B)  # standard basis -> tower basis


def lut_to_gf2_mat(lut: np.ndarray) -> np.ndarray:
    assert int(lut[0]) == 0
    mat = np.array([[(int(lut[1 << c]) >> r) & 1 for c in range(8)] for r in range(8)], dtype=np.uint8)
    for x in range(256):
        v = np.array([(x >> i) & 1 for i in range(8)], dtype=np.uint8)
        y = (mat @ v) & 1
        val = sum(int(y[i]) << i for i in range(8))
        assert val == int(lut[x])
    return mat


MAT_A = lut_to_gf2_mat(A_LIN)
MAT_AI = lut_to_gf2_mat(A_LIN_INV)
MAT_MUL_STD = [lut_to_gf2_mat(MUL[c]) for c in range(256)]
MAT_LW1 = lut_to_gf2_mat(L_W1)
MAT_LW2 = lut_to_gf2_mat(L_W2)


def byte_to_tower(x: int) -> int:
    v = np.array([(x >> i) & 1 for i in range(8)], dtype=np.uint8)
    u = (MAT_T @ v) & 1
    return sum(int(u[i]) << i for i in range(8))


assert byte_to_tower(0xBC) == 0b00000010 and byte_to_tower(0xBD) == 0b00000011


# =============================================================================
# 2. OFFICIAL SHA-3 ROUND-3 GROESTL-512("") KAT GATE
# =============================================================================
def _g_arc_mat(r: int, variant: str) -> np.ndarray:
    rc = np.zeros((8, 16), dtype=np.uint8)
    if variant == "P":
        for j in range(16):
            rc[0, j] = (j << 4) ^ r
    else:
        rc[:, :] = 0xFF
        for j in range(16):
            rc[7, j] = ((j << 4) ^ r) ^ 0xFF
    return rc


def _g_shift_batch(st: np.ndarray, variant: str, inv: bool = False) -> np.ndarray:
    sh = SHIFTS_1024[variant]
    out = np.empty_like(st)
    for r in range(8):
        out[:, r, :] = np.roll(st[:, r, :], sh[r] if inv else -sh[r], axis=1)
    return out


def _g_mix_batch(st: np.ndarray, inv: bool = False) -> np.ndarray:
    mat = B_G_INV if inv else B_G
    out = np.zeros_like(st)
    for i in range(8):
        acc = np.zeros((st.shape[0], 16), dtype=np.uint8)
        for j in range(8):
            acc ^= MUL[mat[i, j], st[:, j, :]]
        out[:, i, :] = acc
    return out


def groestl1024_perm(P: np.ndarray, variant: str = "P", rounds: int = 14) -> np.ndarray:
    st = P.copy()
    for r in range(rounds):
        st ^= _g_arc_mat(r, variant)
        st = S_AES[st]
        st = _g_shift_batch(st, variant, inv=False)
        st = _g_mix_batch(st, inv=False)
    return st


def verify_official_groestl512_tv() -> None:
    h_bytes = bytearray(128)
    h_bytes[126] = 0x02
    h = np.frombuffer(bytes(h_bytes), dtype=np.uint8).reshape(16, 8).T[None, :, :].copy()
    m_bytes = bytearray(128)
    m_bytes[0] = 0x80
    m_bytes[127] = 0x01
    m = np.frombuffer(bytes(m_bytes), dtype=np.uint8).reshape(16, 8).T[None, :, :].copy()
    h = groestl1024_perm(h ^ m, "P", 14) ^ groestl1024_perm(m, "Q", 14) ^ h
    fin = groestl1024_perm(h, "P", 14) ^ h
    digest = fin[0].T.tobytes()[64:].hex()
    expected = (
        "6d3ad29d279110eef3adbd66de2a0345a77baede1557f5d099fce0c03d6dc2ba"
        "8e6d4a6633dfbd66053c20faa87d1a11f39a7fbe4a6c2f009801370308fc4ad8"
    )
    assert digest == expected, f"Groestl-512('') mismatch: {digest}"


# =============================================================================
# 3. MINIMAL-CLAUSE TSEITIN CNF BUILDER (TOWER-FIELD ARITHMETIC)
# =============================================================================
class CNFBuilder:
    def __init__(self) -> None:
        self.nvars = 1  # var 1 is reserved constant TRUE
        self.clauses: list[list[int]] = [[1]]
        self.TRUE = 1
        self.FALSE = -1
        self.and_count = 0

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def new_vec(self, width: int = 8) -> tuple[int, ...]:
        return tuple(self.new_var() for _ in range(width))

    def const_vec(self, val: int, width: int = 8) -> tuple[int, ...]:
        return tuple(self.TRUE if ((val >> i) & 1) else self.FALSE for i in range(width))

    def add_clause(self, lits: list[int]) -> None:
        clean = []
        seen = set()
        for l in lits:
            if l == self.TRUE:
                return
            if l == self.FALSE:
                continue
            if -l in seen:
                return
            if l not in seen:
                seen.add(l)
                clean.append(l)
        self.clauses.append(clean)

    def assert_eq(self, a: int, b: int) -> None:
        if a == b:
            return
        self.add_clause([-a, b])
        self.add_clause([a, -b])

    def assert_vec_eq(self, va: tuple[int, ...], vb: tuple[int, ...]) -> None:
        for a, b in zip(va, vb):
            self.assert_eq(a, b)

    def assert_nonzero(self, v: tuple[int, ...]) -> None:
        self.add_clause(list(v))

    def assert_vec_neq(self, va: tuple[int, ...], vb: tuple[int, ...]) -> None:
        ds = [self.xor2(a, b) for a, b in zip(va, vb)]
        self.assert_nonzero(tuple(ds))

    def assert_vec_neq_const(self, v: tuple[int, ...], const_val: int) -> None:
        lits = [-v[i] if ((const_val >> i) & 1) else v[i] for i in range(len(v))]
        self.add_clause(lits)

    def and2(self, a: int, b: int) -> int:
        if a == self.FALSE or b == self.FALSE:
            return self.FALSE
        if a == self.TRUE:
            return b
        if b == self.TRUE:
            return a
        if a == b:
            return a
        if a == -b:
            return self.FALSE
        z = self.new_var()
        self.and_count += 1
        self.add_clause([-z, a])
        self.add_clause([-z, b])
        self.add_clause([-a, -b, z])
        return z

    def xor2(self, a: int, b: int) -> int:
        if a == self.FALSE:
            return b
        if b == self.FALSE:
            return a
        if a == self.TRUE:
            return -b
        if b == self.TRUE:
            return -a
        if a == b:
            return self.FALSE
        if a == -b:
            return self.TRUE
        z = self.new_var()
        self.add_clause([-a, -b, -z])
        self.add_clause([-a, b, z])
        self.add_clause([a, -b, z])
        self.add_clause([a, b, -z])
        return z

    def xor_list(self, lits: list[int]) -> int:
        neg = False
        counts: dict[int, int] = {}
        for l in lits:
            if l == self.FALSE:
                continue
            if l == self.TRUE:
                neg = not neg
                continue
            if l < 0:
                neg = not neg
                l = -l
            counts[l] = counts.get(l, 0) ^ 1
        active = [v for v, p in counts.items() if p == 1]
        if not active:
            return self.TRUE if neg else self.FALSE
        if len(active) == 1:
            return -active[0] if neg else active[0]
        while len(active) > 1:
            if len(active) == 2:
                z = self.xor2(active[0], active[1])
                active = [z]
            else:
                a, b, c = active[0], active[1], active[2]
                z = self.new_var()
                self.add_clause([-a, -b, -c, z])
                self.add_clause([-a, -b, c, -z])
                self.add_clause([-a, b, -c, -z])
                self.add_clause([-a, b, c, z])
                self.add_clause([a, -b, -c, -z])
                self.add_clause([a, -b, c, z])
                self.add_clause([a, b, -c, z])
                self.add_clause([a, b, c, -z])
                active = active[3:] + [z]
        return -active[0] if neg else active[0]

    def vec_xor(self, va: tuple[int, ...], vb: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(self.xor2(a, b) for a, b in zip(va, vb))

    def apply_mat(self, mat: np.ndarray, v: tuple[int, ...]) -> tuple[int, ...]:
        out = []
        for r in range(mat.shape[0]):
            lits = [v[c] for c in range(mat.shape[1]) if mat[r, c]]
            out.append(self.xor_list(lits))
        return tuple(out)

    # ---- Composite Tower Field Arithmetic (GF(4) -> GF(16) -> GF(256)) ----
    def gf4_mul(self, a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        p0 = self.and2(a[0], b[0])
        p1 = self.and2(a[1], b[1])
        p2 = self.and2(self.xor2(a[0], a[1]), self.xor2(b[0], b[1]))
        return (self.xor2(p0, p1), self.xor2(p2, p0))

    def gf4_mul_w(self, a: tuple[int, int]) -> tuple[int, int]:
        return (a[1], self.xor2(a[0], a[1]))

    def gf4_sq(self, a: tuple[int, int]) -> tuple[int, int]:
        return (self.xor2(a[0], a[1]), a[1])

    def gf16_mul(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        al, ah = (a[0], a[1]), (a[2], a[3])
        bl, bh = (b[0], b[1]), (b[2], b[3])
        m0 = self.gf4_mul(al, bl)
        m1 = self.gf4_mul(ah, bh)
        m2 = self.gf4_mul((self.xor2(al[0], ah[0]), self.xor2(al[1], ah[1])),
                          (self.xor2(bl[0], bh[0]), self.xor2(bl[1], bh[1])))
        wm1 = self.gf4_mul_w(m1)
        return (self.xor2(m0[0], wm1[0]), self.xor2(m0[1], wm1[1]),
                self.xor2(m2[0], m0[0]), self.xor2(m2[1], m0[1]))

    def gf16_mul_bit3(self, a: tuple[int, ...], b: tuple[int, ...]) -> int:
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        p0_0 = self.and2(a0, b0)
        p0_2 = self.and2(self.xor2(a0, a1), self.xor2(b0, b1))
        s0 = self.xor2(a0, a2)
        s1 = self.xor2(b0, b2)
        p2_0 = self.and2(s0, s1)
        p2_2 = self.and2(self.xor_list([a0, a1, a2, a3]), self.xor_list([b0, b1, b2, b3]))
        return self.xor_list([p0_0, p0_2, p2_0, p2_2])

    def gf16_inv(self, a: tuple[int, ...]) -> tuple[int, ...]:
        al, ah = (a[0], a[1]), (a[2], a[3])
        s = (self.xor2(al[0], ah[0]), self.xor2(al[1], ah[1]))
        t = self.gf4_mul(al, s)
        wah2 = self.gf4_mul_w(self.gf4_sq(ah))
        d = (self.xor2(t[0], wah2[0]), self.xor2(t[1], wah2[1]))
        di = self.gf4_sq(d)
        ol = self.gf4_mul(di, s)
        oh = self.gf4_mul(di, ah)
        return (ol[0], ol[1], oh[0], oh[1])

    def gf16_sq(self, a: tuple[int, ...]) -> tuple[int, ...]:
        al, ah = (a[0], a[1]), (a[2], a[3])
        al2 = self.gf4_sq(al)
        ah2 = self.gf4_sq(ah)
        wah2 = self.gf4_mul_w(ah2)
        return (self.xor2(al2[0], wah2[0]), self.xor2(al2[1], wah2[1]), ah2[0], ah2[1])

    def gf16_mul_lam(self, a: tuple[int, ...]) -> tuple[int, ...]:
        al, ah = (a[0], a[1]), (a[2], a[3])
        w2_ah = self.gf4_mul_w(self.gf4_mul_w(ah))
        w_sum = self.gf4_mul_w((self.xor2(al[0], ah[0]), self.xor2(al[1], ah[1])))
        return (w2_ah[0], w2_ah[1], w_sum[0], w_sum[1])

    def gf256_mul_tower(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        al, ah = a[:4], a[4:]
        bl, bh = b[:4], b[4:]
        m0 = self.gf16_mul(al, bl)
        m1 = self.gf16_mul(ah, bh)
        m2 = self.gf16_mul(tuple(self.xor2(al[i], ah[i]) for i in range(4)),
                           tuple(self.xor2(bl[i], bh[i]) for i in range(4)))
        lm1 = self.gf16_mul_lam(m1)
        return tuple(self.xor2(m0[i], lm1[i]) for i in range(4)) + tuple(self.xor2(m2[i], m0[i]) for i in range(4))

    def gf256_inv_tower(self, a: tuple[int, ...]) -> tuple[int, ...]:
        al, ah = a[:4], a[4:]
        s = tuple(self.xor2(al[i], ah[i]) for i in range(4))
        t = self.gf16_mul(al, s)
        lah2 = self.gf16_mul_lam(self.gf16_sq(ah))
        d = tuple(self.xor2(t[i], lah2[i]) for i in range(4))
        di = self.gf16_inv(d)
        ol = self.gf16_mul(di, s)
        oh = self.gf16_mul(di, ah)
        return ol + oh

    def gf256_tr_inv_bit_tower(self, p: tuple[int, ...]) -> int:
        al, ah = p[:4], p[4:]
        s = tuple(self.xor2(al[i], ah[i]) for i in range(4))
        t = self.gf16_mul(al, s)
        lah2 = self.gf16_mul_lam(self.gf16_sq(ah))
        d = tuple(self.xor2(t[i], lah2[i]) for i in range(4))
        di = self.gf16_inv(d)
        return self.gf16_mul_bit3(di, ah)

    def eval_with_fixed_inputs(self, fixed_assign: dict[int, bool]) -> tuple[bool, dict[int, bool]]:
        val = dict(fixed_assign)
        val[1] = True
        changed = True
        while changed:
            changed = False
            for cl in self.clauses:
                sat = False
                unassigned = []
                for l in cl:
                    v = abs(l)
                    if v in val:
                        if val[v] == (l > 0):
                            sat = True
                            break
                    else:
                        unassigned.append(l)
                if sat:
                    continue
                if not unassigned:
                    return False, val
                if len(unassigned) == 1:
                    ul = unassigned[0]
                    val[abs(ul)] = (ul > 0)
                    changed = True
        for cl in self.clauses:
            if not any((abs(l) in val and val[abs(l)] == (l > 0)) for l in cl):
                return False, val
        return True, val


# =============================================================================
# 4. EXACT 5-ROUND SPN TOWER-FIELD SAT ENCODER
# =============================================================================
def get_groestl_da_graph(variant: str, dc: int):
    sh = SHIFTS_1024[variant]
    C_fwd = {(0 - sh[rf]) % 16: rf for rf in range(8)}
    C_bwd = {(dc + sh[rb]) % 16: rb for rb in range(8)}
    da = []
    fr = {i: [] for i in range(8)}
    br = {i: [] for i in range(8)}
    for r in range(8):
        for c_s3, rf in C_fwd.items():
            cm_b = (c_s3 - sh[r]) % 16
            if cm_b in C_bwd:
                rb = C_bwd[cm_b]
                idx = len(da)
                da.append((r, rf, rb))
                fr[rf].append(idx)
                br[rb].append(idx)
    assert all(len(fr[i]) < 8 for i in range(8)) and all(len(br[i]) < 8 for i in range(8)), (
        f"dc={dc} is NOT a forced shift!"
    )
    return da, fr, br


def build_5r_spn_exact_cnf(
    N_rows: int,
    M_mat: np.ndarray,
    Mi_mat: np.ndarray,
    da: list[tuple[int, int, int]],
    fr: dict[int, list[int]],
    br: dict[int, list[int]],
    r0: int,
    r5: int,
    fixed_b: int | None = None,
    use_proven_b_neq_bp: bool = False,
    add_implied_ddt_traces: bool = True,
    add_sym_break: bool = True,
) -> tuple[CNFBuilder, dict]:
    cnf = CNFBuilder()
    b = cnf.const_vec(fixed_b, 8) if fixed_b is not None else cnf.new_vec(8)
    bp = cnf.new_vec(8)
    c = cnf.new_vec(8)
    cp = cnf.new_vec(8)
    if fixed_b is None:
        cnf.assert_nonzero(b)
    cnf.assert_nonzero(bp)
    cnf.assert_nonzero(c)
    cnf.assert_nonzero(cp)
    if use_proven_b_neq_bp:
        cnf.assert_vec_neq(b, bp)

    y2 = [cnf.new_vec(8) for _ in range(N_rows)]
    z4 = [cnf.new_vec(8) for _ in range(N_rows)]
    for i in range(N_rows):
        cnf.assert_nonzero(y2[i])
        cnf.assert_nonzero(z4[i])

    y2_t = [cnf.apply_mat(MAT_T, y2[rf]) for rf in range(N_rows)]
    y2_ai_t = [cnf.apply_mat((MAT_T @ MAT_AI) & 1, y2[rf]) for rf in range(N_rows)]
    z4_t = [cnf.apply_mat(MAT_T, z4[rb]) for rb in range(N_rows)]

    K = len(da)
    s1 = [cnf.new_var() for _ in range(K)]
    s2 = [cnf.new_var() for _ in range(K)]
    t_w1, t_w2 = byte_to_tower(W1), byte_to_tower(W2)

    df4_terms: list[list[tuple[int, ...]]] = [[] for _ in range(N_rows)]
    for e, (r, rf, rb) in enumerate(da):
        mat_u_t = (MAT_T @ MAT_MUL_STD[int(M_mat[r, rf])]) & 1
        mat_vp_t = (MAT_T @ MAT_AI @ MAT_MUL_STD[int(Mi_mat[r, rb])]) & 1
        u_t = cnf.apply_mat(mat_u_t, y2[rf])
        vp_t = cnf.apply_mat(mat_vp_t, z4[rb])
        p_t = cnf.gf256_mul_tower(u_t, vp_t)
        cnf.add_clause([-cnf.gf256_tr_inv_bit_tower(p_t)])

        for bit_i in range(8):
            cnf.add_clause([-s1[e], p_t[bit_i] if ((t_w1 >> bit_i) & 1) else -p_t[bit_i]])
            cnf.add_clause([-s2[e], p_t[bit_i] if ((t_w2 >> bit_i) & 1) else -p_t[bit_i]])
        cnf.add_clause([-s1[e], -s2[e]])

        m_out = MAT_MUL_STD[int(M_mat[rb, r])]
        m_in = MAT_MUL_STD[int(Mi_mat[r, rb])]
        d1_t = cnf.apply_mat((MAT_T @ m_out @ MAT_LW1 @ m_in) & 1, z4[rb])
        d2_t = cnf.apply_mat((MAT_T @ m_out @ MAT_LW2 @ m_in) & 1, z4[rb])
        df4_terms[rb].append(tuple(cnf.and2(s1[e], bit) for bit in d1_t))
        df4_terms[rb].append(tuple(cnf.and2(s2[e], bit) for bit in d2_t))

    dt2_std_list = []
    for rf in range(N_rows):
        rho_base = 0
        for e in fr[rf]:
            r, _, _ = da[e]
            rho_base ^= int(MUL[Mi_mat[rf, r], M_mat[r, rf]])
        rb_t = byte_to_tower(rho_base)
        edge_consts_t = []
        for e in fr[rf]:
            r, _, _ = da[e]
            ce = int(MUL[Mi_mat[rf, r], M_mat[r, rf]])
            edge_consts_t.append((e, byte_to_tower(int(MUL[W1, ce])), byte_to_tower(int(MUL[W2, ce]))))
        rho_bits = []
        for bit_i in range(8):
            lits = []
            if (rb_t >> bit_i) & 1:
                lits.append(cnf.TRUE)
            for (e, c1t, c2t) in edge_consts_t:
                if (c1t >> bit_i) & 1:
                    lits.append(s1[e])
                if (c2t >> bit_i) & 1:
                    lits.append(s2[e])
            rho_bits.append(cnf.xor_list(lits))
        rho_t = tuple(rho_bits)
        if use_proven_b_neq_bp:
            cnf.assert_vec_neq_const(rho_t, 0)
            cnf.assert_vec_neq_const(rho_t, 1)
        dt2_t = cnf.gf256_mul_tower(rho_t, y2_t[rf])
        dt2_std_list.append(cnf.apply_mat(MAT_B, dt2_t))

    df4_t_list = []
    for rb in range(N_rows):
        rho_b_base = 0
        for e in br[rb]:
            r, _, _ = da[e]
            rho_b_base ^= int(MUL[M_mat[rb, r], Mi_mat[r, rb]])
        base_t = cnf.apply_mat((MAT_T @ MAT_MUL_STD[rho_b_base]) & 1, z4[rb])
        out_bits = []
        for bit_i in range(8):
            lits = [base_t[bit_i]] + [term[bit_i] for term in df4_terms[rb]]
            out_bits.append(cnf.xor_list(lits))
        df4_t_list.append(tuple(out_bits))

    u2_1_t_list = []
    for rf in range(N_rows):
        m_in2 = MAT_MUL_STD[int(M_mat[rf, r0])]
        in2_t = cnf.apply_mat(MAT_T, cnf.apply_mat(m_in2, b))
        in2p_t = cnf.apply_mat(MAT_T, cnf.apply_mat(m_in2, bp))
        dt2_ai_t = cnf.apply_mat((MAT_T @ MAT_AI) & 1, dt2_std_list[rf])

        if add_implied_ddt_traces:
            p_f1 = cnf.gf256_mul_tower(in2_t, y2_ai_t[rf])
            cnf.add_clause([-cnf.gf256_tr_inv_bit_tower(p_f1)])
            p_f2 = cnf.gf256_mul_tower(in2p_t, y2_ai_t[rf])
            cnf.add_clause([-cnf.gf256_tr_inv_bit_tower(p_f2)])

        u1_t = cnf.new_vec(8)
        u2_1_t_list.append(u1_t)
        if add_sym_break and fixed_b is not None:
            in2_val_t = byte_to_tower(int(MUL[M_mat[rf, r0], fixed_b]))
            msb_idx = in2_val_t.bit_length() - 1
            cnf.add_clause([-u1_t[msb_idx]])

        u2_t = cnf.vec_xor(u1_t, in2_t)
        v1_t = cnf.gf256_inv_tower(u1_t)
        v2_t = cnf.gf256_inv_tower(u2_t)
        cnf.assert_vec_eq(cnf.vec_xor(v1_t, v2_t), y2_ai_t[rf])

        u3_t = cnf.gf256_inv_tower(cnf.vec_xor(v1_t, dt2_ai_t))
        u4_t = cnf.gf256_inv_tower(cnf.vec_xor(v2_t, dt2_ai_t))
        cnf.assert_vec_eq(cnf.vec_xor(u3_t, u4_t), in2p_t)

    v4_1_t_list = []
    for rb in range(N_rows):
        m_out4 = MAT_MUL_STD[int(Mi_mat[rb, r5])]
        out4_ai_t = cnf.apply_mat((MAT_T @ MAT_AI) & 1, cnf.apply_mat(m_out4, c))
        out4p_ai_t = cnf.apply_mat((MAT_T @ MAT_AI) & 1, cnf.apply_mat(m_out4, cp))

        if add_implied_ddt_traces:
            p_b1 = cnf.gf256_mul_tower(z4_t[rb], out4_ai_t)
            cnf.add_clause([-cnf.gf256_tr_inv_bit_tower(p_b1)])
            p_b2 = cnf.gf256_mul_tower(z4_t[rb], out4p_ai_t)
            cnf.add_clause([-cnf.gf256_tr_inv_bit_tower(p_b2)])

        v1_t = cnf.new_vec(8)
        v4_1_t_list.append(v1_t)
        u1_t = cnf.gf256_inv_tower(v1_t)
        u3_t = cnf.gf256_inv_tower(cnf.vec_xor(v1_t, out4_ai_t))
        cnf.assert_vec_eq(cnf.vec_xor(u1_t, u3_t), z4_t[rb])

        v2_t = cnf.gf256_inv_tower(cnf.vec_xor(u1_t, df4_t_list[rb]))
        v4_t = cnf.gf256_inv_tower(cnf.vec_xor(u3_t, df4_t_list[rb]))
        cnf.assert_vec_eq(cnf.vec_xor(v2_t, v4_t), out4p_ai_t)

    varmap = {
        "b": b, "bp": bp, "c": c, "cp": cp,
        "y2": y2, "z4": z4, "s1": s1, "s2": s2,
        "u2_1_t": u2_1_t_list, "v4_1_t": v4_1_t_list,
    }
    return cnf, varmap


def dump_dimacs(cnf: CNFBuilder, path: str) -> None:
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"p cnf {cnf.nvars} {len(cnf.clauses)}\n")
        for cl in cnf.clauses:
            f.write(" ".join(str(l) for l in cl) + " 0\n")


# =============================================================================
# 5. EXHAUSTIVE ZERO-DEPENDENCY --SELF-TEST (7 SOUNDNESS GATES)
# =============================================================================
def run_self_test(verbose: bool = True) -> dict:
    t0 = time.time()
    verify_official_groestl512_tv()

    # Gate 2: inv_tower 256/256
    cnf_inv = CNFBuilder()
    x_v = cnf_inv.new_vec(8)
    y_v = cnf_inv.apply_mat(MAT_B, cnf_inv.gf256_inv_tower(cnf_inv.apply_mat(MAT_T, x_v)))
    for x in range(256):
        ok, full = cnf_inv.eval_with_fixed_inputs({x_v[i]: bool((x >> i) & 1) for i in range(8)})
        assert ok and sum((1 << i) for i in range(8) if full[y_v[i]]) == int(INV[x])
    assert cnf_inv.and_count == 36

    # Gate 3: Tr(1/p) 255/255
    cnf_tr = CNFBuilder()
    p_v = cnf_tr.new_vec(8)
    tr_bit = cnf_tr.gf256_tr_inv_bit_tower(cnf_tr.apply_mat(MAT_T, p_v))
    for p in range(1, 256):
        ok, full = cnf_tr.eval_with_fixed_inputs({p_v[i]: bool((p >> i) & 1) for i in range(8)})
        assert ok and int(full[tr_bit]) == int(TR[INV[p]])
    assert cnf_tr.and_count == 22

    # Gate 4: S3 edge gadget across all 65,025 (u, v) x 4 (s1, s2) = 260,100 cases
    cnf_e = CNFBuilder()
    u_v, v_v = cnf_e.new_vec(8), cnf_e.new_vec(8)
    s1_e, s2_e = cnf_e.new_var(), cnf_e.new_var()
    p_t = cnf_e.gf256_mul_tower(cnf_e.apply_mat(MAT_T, u_v), cnf_e.apply_mat((MAT_T @ MAT_AI) & 1, v_v))
    cnf_e.add_clause([-cnf_e.gf256_tr_inv_bit_tower(p_t)])
    t_w1, t_w2 = byte_to_tower(W1), byte_to_tower(W2)
    for bi in range(8):
        cnf_e.add_clause([-s1_e, p_t[bi] if ((t_w1 >> bi) & 1) else -p_t[bi]])
        cnf_e.add_clause([-s2_e, p_t[bi] if ((t_w2 >> bi) & 1) else -p_t[bi]])
    cnf_e.add_clause([-s1_e, -s2_e])

    U_all = np.repeat(np.arange(1, 256, dtype=np.uint8), 255)
    V_all = np.tile(np.arange(1, 256, dtype=np.uint8), 255)
    N_all = len(U_all)
    known = {1: np.ones(N_all, dtype=bool)}
    for i in range(8):
        known[u_v[i]] = ((U_all >> i) & 1).astype(bool)
        known[v_v[i]] = ((V_all >> i) & 1).astype(bool)
    s_vars = {s1_e, s2_e}
    det_clauses = [cl for cl in cnf_e.clauses if len(cl) >= 2 and not any(abs(l) in s_vars for l in cl)]
    by_maxv: dict[int, list[list[int]]] = {}
    for cl in det_clauses:
        mv = max(abs(l) for l in cl)
        if mv not in known:
            by_maxv.setdefault(mv, []).append(cl)
    for mv in sorted(by_maxv.keys()):
        pos_req = np.zeros(N_all, dtype=bool)
        neg_req = np.zeros(N_all, dtype=bool)
        for cl in by_maxv[mv]:
            other_false = np.ones(N_all, dtype=bool)
            pol = None
            for l in cl:
                if abs(l) == mv:
                    pol = (l > 0)
                else:
                    arr = known[abs(l)]
                    other_false &= (~arr) if l > 0 else arr
            if pol:
                pos_req |= other_false
            else:
                neg_req |= other_false
        assert not np.any(pos_req & neg_req) and np.all(pos_req | neg_req)
        known[mv] = pos_req
    P_true = MUL[U_all, A_LIN_INV[V_all]]
    DDT_pos_all = (TR[INV[P_true]] == 0)
    tot_ddt_sat = 0
    tot_bct6_sat = 0
    for (sv1, sv2) in ((False, False), (True, False), (False, True), (True, True)):
        known[s1_e] = np.full(N_all, sv1, dtype=bool)
        known[s2_e] = np.full(N_all, sv2, dtype=bool)
        sat_all = np.ones(N_all, dtype=bool)
        for cl in cnf_e.clauses:
            cl_sat = np.zeros(N_all, dtype=bool)
            for l in cl:
                arr = known[abs(l)]
                cl_sat |= arr if l > 0 else (~arr)
            sat_all &= cl_sat
        exp = np.zeros(N_all, dtype=bool) if (sv1 and sv2) else (P_true == W1 if sv1 else (P_true == W2 if sv2 else DDT_pos_all))
        assert np.array_equal(sat_all, exp)
        if not sv1 and not sv2:
            tot_ddt_sat = int(np.sum(sat_all))
        else:
            tot_bct6_sat += int(np.sum(sat_all))
    assert tot_ddt_sat == 32385 and tot_bct6_sat == 510

    # Gates 5 & 6: Positive controls on 5R Rijndael-256 dc=2 (k6=0) and dc=0 (k6=1)
    sh8 = (0, 1, 3, 4)
    XS = np.arange(256, dtype=np.uint8)

    def _check_r256_pos(dc_r: int, wit_b: int, wit_bp: int, wit_c: int, wit_cp: int, is_k6_1: bool) -> None:
        C_fwd = {(0 - sh8[rf]) % 8: rf for rf in range(4)}
        C_bwd = {(dc_r + sh8[rb]) % 8: rb for rb in range(4)}
        da_r = []; fr_r = {i: [] for i in range(4)}; br_r = {i: [] for i in range(4)}
        for r in range(4):
            for c_s3, rf in C_fwd.items():
                cm_b = (c_s3 - sh8[r]) % 8
                if cm_b in C_bwd:
                    rb = C_bwd[cm_b]
                    idx = len(da_r); da_r.append((r, rf, rb)); fr_r[rf].append(idx); br_r[rb].append(idx)
        rho_f = [0] * 4; rho_b = [0] * 4
        for i in range(4):
            for e in fr_r[i]:
                rho_f[i] ^= int(MUL[AES_IMC[i, da_r[e][0]], AES_MC[da_r[e][0], i]])
            for e in br_r[i]:
                rho_b[i] ^= int(MUL[AES_MC[i, da_r[e][0]], AES_IMC[da_r[e][0], i]])

        found_sol = None
        cand_specials = [(None, None)] if not is_k6_1 else [(e, w) for e in range(len(da_r)) for w in (W1, W2)]
        for (e_sp, w_sp) in cand_specials:
            rf_cur = list(rho_f)
            if e_sp is not None:
                r_s, rf_s, _ = da_r[e_sp]
                rf_cur[rf_s] ^= int(MUL[AES_IMC[rf_s, r_s], MUL[w_sp, AES_MC[r_s, rf_s]]])
            y2_opts = []
            ok_s2 = True
            for rf in range(4):
                in2 = int(MUL[AES_MC[rf, 0], wit_b]); in2p = int(MUL[AES_MC[rf, 0], wit_bp])
                y1s = S_AES[XS]; y2s = S_AES[XS ^ in2]; mid = y1s ^ y2s; dt = MUL[rf_cur[rf], mid]
                ap = S_AES_INV[y1s ^ dt] ^ S_AES_INV[y2s ^ dt]
                xs_ok = np.where(ap == in2p)[0]
                msb_idx = byte_to_tower(in2).bit_length() - 1
                opts = [(int(mid[xv]), int(xv)) for xv in xs_ok if ((byte_to_tower(int(xv)) >> msb_idx) & 1) == 0]
                if not opts:
                    ok_s2 = False; break
                y2_opts.append(opts)
            if not ok_s2:
                continue
            z4_opts = []
            ok_s4 = True
            for rb in range(4):
                out4 = int(MUL[AES_IMC[rb, 0], wit_c]); out4p = int(MUL[AES_IMC[rb, 0], wit_cp])
                x1s = S_AES_INV[XS]; x3s = S_AES_INV[XS ^ out4]; zmid = x1s ^ x3s
                df_fn = MUL[rho_b[rb], XS].copy()
                if e_sp is not None and da_r[e_sp][2] == rb:
                    r_s, _, rb_s = da_r[e_sp]
                    Lw = L_W1 if w_sp == W1 else L_W2
                    df_fn ^= MUL[AES_MC[rb_s, r_s], Lw[MUL[AES_IMC[r_s, rb_s], XS]]]
                cp_s = S_AES[x1s ^ df_fn[zmid]] ^ S_AES[x3s ^ df_fn[zmid]]
                ys_ok = np.where(cp_s == out4p)[0]
                opts = [(int(zmid[yv]), int(A_LIN_INV[int(yv) ^ 0x63])) for yv in ys_ok]
                if not opts:
                    ok_s4 = False; break
                z4_opts.append(opts)
            if not ok_s4:
                continue
            for yc in itertools.product(*y2_opts):
                y2_s = [x[0] for x in yc]; u2_s = [x[1] for x in yc]
                for zc in itertools.product(*z4_opts):
                    z4_s = [x[0] for x in zc]; v4_s = [x[1] for x in zc]
                    ok_e = True
                    for ei, (r, rf, rb) in enumerate(da_r):
                        pv = int(MUL[int(MUL[AES_MC[r, rf], y2_s[rf]]), A_LIN_INV[int(MUL[AES_IMC[r, rb], z4_s[rb]])]])
                        if ei == e_sp:
                            if pv != w_sp:
                                ok_e = False; break
                        elif TR[INV[pv]] != 0:
                            ok_e = False; break
                    if ok_e:
                        found_sol = (e_sp, w_sp, y2_s, u2_s, z4_s, v4_s)
                        break
                if found_sol:
                    break
            if found_sol:
                break
        assert found_sol is not None
        e_sp, w_sp, y2_sol, u2_sol, z4_sol, v4_sol = found_sol
        cnf_pos, vm_pos = build_5r_spn_exact_cnf(
            4, AES_MC, AES_IMC, da_r, fr_r, br_r, 0, 0,
            fixed_b=wit_b, use_proven_b_neq_bp=True, add_implied_ddt_traces=True, add_sym_break=True,
        )
        asn = {}
        def set_v(vec, val):
            for i, l in enumerate(vec):
                if abs(l) > 1:
                    asn[abs(l)] = bool((val >> i) & 1) if l > 0 else not bool((val >> i) & 1)
        set_v(vm_pos["bp"], wit_bp); set_v(vm_pos["c"], wit_c); set_v(vm_pos["cp"], wit_cp)
        for i in range(4):
            set_v(vm_pos["y2"][i], y2_sol[i]); set_v(vm_pos["z4"][i], z4_sol[i])
            set_v(vm_pos["u2_1_t"][i], byte_to_tower(u2_sol[i]))
            set_v(vm_pos["v4_1_t"][i], byte_to_tower(v4_sol[i]))
        for e in range(len(da_r)):
            asn[vm_pos["s1"][e]] = (e == e_sp and w_sp == W1)
            asn[vm_pos["s2"][e]] = (e == e_sp and w_sp == W2)
        ok_pos, _ = cnf_pos.eval_with_fixed_inputs(asn)
        assert ok_pos
        asn_bad = dict(asn)
        asn_bad[vm_pos["y2"][0][0]] = not asn_bad[vm_pos["y2"][0][0]]
        ok_bad, _ = cnf_pos.eval_with_fixed_inputs(asn_bad)
        assert not ok_bad

    _check_r256_pos(2, 0x08, 0x43, 0x01, 0x0A, is_k6_1=False)
    _check_r256_pos(0, 0x10, 0x58, 0x08, 0xDC, is_k6_1=True)

    # Gate 7: Exact 5R P1024 dc=3 (K_S3=30, all 3^30 states) CNF size verification
    da3, fr3, br3 = get_groestl_da_graph("P", 3)
    cnf_full, _ = build_5r_spn_exact_cnf(
        8, B_G, B_G_INV, da3, fr3, br3, 0, 0,
        fixed_b=None, use_proven_b_neq_bp=False, add_implied_ddt_traces=True, add_sym_break=False,
    )
    cnf_cube, _ = build_5r_spn_exact_cnf(
        8, B_G, B_G_INV, da3, fr3, br3, 0, 0,
        fixed_b=1, use_proven_b_neq_bp=True, add_implied_ddt_traces=True, add_sym_break=True,
    )
    cnf_notr, _ = build_5r_spn_exact_cnf(
        8, B_G, B_G_INV, da3, fr3, br3, 0, 0,
        fixed_b=1, use_proven_b_neq_bp=True, add_implied_ddt_traces=False, add_sym_break=True,
    )
    stats = {
        "inv_tower_ands": cnf_inv.and_count,
        "tr_inv_ands": cnf_tr.and_count,
        "s3_edge_verified_cases": 260100,
        "p1024_dc3_monolithic": {"vars": cnf_full.nvars, "clauses": len(cnf_full.clauses), "ands": cnf_full.and_count},
        "p1024_dc3_split_b_traces": {"vars": cnf_cube.nvars, "clauses": len(cnf_cube.clauses), "ands": cnf_cube.and_count},
        "p1024_dc3_split_b_compact": {"vars": cnf_notr.nvars, "clauses": len(cnf_notr.clauses), "ands": cnf_notr.and_count},
        "elapsed_s": round(time.time() - t0, 2),
    }
    assert stats["p1024_dc3_monolithic"]["vars"] == 27048 and stats["p1024_dc3_monolithic"]["clauses"] == 112947
    assert stats["p1024_dc3_split_b_compact"]["vars"] == 20399 and stats["p1024_dc3_split_b_compact"]["clauses"] == 87231
    if verbose:
        print("=" * 88)
        print("TOWER-FIELD ALGEBRAIC SAT CNF EXPORTER — ALL 7 SOUNDNESS GATES PASSED")
        print(f"  inv_tower: {cnf_inv.and_count} ANDs (256/256) | Tr(1/p): {cnf_tr.and_count} ANDs (255/255)")
        print("  S3 edge gadget: 260,100/260,100 exact (32,385 DDT + 510 BCT=6)")
        print("  5R Rijndael-256 positive controls: dc=2 (k6=0) & dc=0 (k6=1) 100% SAT (perturbed UNSAT)")
        print(f"  5R P1024 dc=3 (K_S3=30) monolithic:       {cnf_full.nvars:,d} vars, {len(cnf_full.clauses):,d} clauses ({cnf_full.and_count:,d} ANDs)")
        print(f"  5R P1024 dc=3 (K_S3=30) split-b (+trace): {cnf_cube.nvars:,d} vars, {len(cnf_cube.clauses):,d} clauses ({cnf_cube.and_count:,d} ANDs)")
        print(f"  5R P1024 dc=3 (K_S3=30) split-b compact:  {cnf_notr.nvars:,d} vars, {len(cnf_notr.clauses):,d} clauses ({cnf_notr.and_count:,d} ANDs)")
        print(f"  Elapsed: {stats['elapsed_s']}s (exit 0)")
        print("=" * 88)
    return stats


def main() -> None:
    ap = argparse.ArgumentParser(description="Zero-dependency tower-field DIMACS CNF exporter for 5R Groestl-512 (Section V-C).")
    ap.add_argument("--variant", choices=["P", "Q"], default="P")
    ap.add_argument("--dc", type=int, default=3)
    ap.add_argument("--r0", type=int, default=0)
    ap.add_argument("--r5", type=int, default=0)
    ap.add_argument("--fixed-b", type=int, default=None, help="Optional fixed b in 1..255 for split-b cube export.")
    ap.add_argument("--use-proven-b-neq-bp", action="store_true")
    ap.add_argument("--no-implied-traces", action="store_true")
    ap.add_argument("--dump-dimacs", type=str, default=None, help="Output path for standard DIMACS CNF file.")
    ap.add_argument("--self-test", action="store_true", help="Run all 7 algebraic soundness gates (default if no --dump-dimacs).")
    args = ap.parse_args()

    if args.self_test or not args.dump_dimacs:
        run_self_test(verbose=True)
        if not args.dump_dimacs:
            return

    verify_official_groestl512_tv()
    da, fr, br = get_groestl_da_graph(args.variant, args.dc)
    cnf, _ = build_5r_spn_exact_cnf(
        8, B_G, B_G_INV, da, fr, br, args.r0, args.r5,
        fixed_b=args.fixed_b,
        use_proven_b_neq_bp=args.use_proven_b_neq_bp,
        add_implied_ddt_traces=(not args.no_implied_traces),
        add_sym_break=(args.fixed_b is not None),
    )
    dump_dimacs(cnf, args.dump_dimacs)
    print(f"Wrote DIMACS CNF ({cnf.nvars:,d} vars, {len(cnf.clauses):,d} clauses) -> {args.dump_dimacs}")


if __name__ == "__main__":
    main()
