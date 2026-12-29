#!/usr/bin/env python3
"""
verified_gate.py
===============================================================================
Unified Official-Test-Vector-Verified Reference Cipher & Finite-Field Gate.

Asserts published official test vectors bit-for-bit prior to any cryptanalytic
computation across all 12 standardized cryptographic primitives:
  1. AES-128 / AES-192 / AES-256 (FIPS 197 App. C.1-C.3)
  2. Rijndael-192 (Nb=6, Nk=6, SR=[0,1,2,3], Design of Rijndael App. D)
  3. Rijndael-256 (Nb=8, Nk=8, SR=[0,1,3,4], Design of Rijndael App. D — 2 vectors)
  4. Groestl-256 (P512/Q512, SHA-3 R3 Final — 3 vectors) & Groestl-512 (P1024/Q1024 — 2 vectors)
  5. CLEFIA-128 (RFC 6114 App. B.1 + exact inverse)
  6. SM4 (GB/T 32907 / RFC 8998)
  7. ARIA-128 / 192 / 256 (RFC 5794)
  8. Camellia-128 (RFC 3713)
  9. Whirlpool (ISO/IEC 10118-3 — 3 vectors) — non-inverse S_W control
 10. Khazad & Anubis (NESSIE) — non-inverse S_K & Hadamard controls
 11. PRESENT S-box (CHES 2007 official) & LED-64/128 (CHES 2011 / ePrint 2012/600 — 5/5 TVs)
 12. PHOTON-256 (ISO/IEC 29192-5, PHOTON-224/32/32("abc")) & PHOTON-P100 (5x5 MDS)
===============================================================================
"""
from __future__ import annotations
import sys
import numpy as np

from . import common_spn as cc
from . import groestl_whirlpool as cw
from . import ref_ciphers as cr
from . import present_led_photon as w3

# Self-alias for backward compatibility with Wave-4 scripts (`w4.w2`, `w4.w3`)
w2 = sys.modules[__name__]

# =============================================================================
# 1. ALL 30 IRREDUCIBLE POLYNOMIALS OF DEGREE 8 OVER GF(2)
# =============================================================================
def _poly_mod_gf2(a: int, m: int) -> int:
    dm = m.bit_length() - 1
    while a.bit_length() - 1 >= dm:
        a ^= m << (a.bit_length() - 1 - dm)
    return a


def _is_irreducible_deg8(p: int) -> bool:
    for d in range(1, 5):
        for g in range(1 << d, 1 << (d + 1)):
            if _poly_mod_gf2(p, g) == 0:
                return False
    return True


ALL_30_GF256_POLYS: list[int] = [p for p in range(0x101, 0x200, 2) if _is_irreducible_deg8(p)]
assert len(ALL_30_GF256_POLYS) == 30


def build_gf256_tables(poly: int) -> tuple[np.ndarray, np.ndarray]:
    """Return (MUL[256,256], INV[256]) for GF(2^8)/poly."""
    mul = np.zeros((256, 256), dtype=np.uint8)
    red = poly & 0xFF
    for a in range(256):
        for b in range(256):
            r, x, y = 0, a, b
            for _ in range(8):
                if y & 1:
                    r ^= x
                hi = x & 0x80
                x = (x << 1) & 0xFF
                if hi:
                    x ^= red
                y >>= 1
            mul[a, b] = r
    inv = np.zeros(256, dtype=np.uint8)
    for a in range(1, 256):
        inv[a] = int(np.where(mul[a] == 1)[0][0])
    return mul, inv


# =============================================================================
# 2. GF(2^4) / 0x13 ARITHMETIC, OFFICIAL CHES 2007 PRESENT, LED & PHOTON MDS
# =============================================================================
# Official CHES 2007 PRESENT S-box (verified against all 5/5 LED & PHOTON-256 TVs!)
PRESENT_SBOX_OFFICIAL = np.array([
    0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD,
    0x3, 0xE, 0xF, 0x8, 0x4, 0x7, 0x1, 0x2,
], dtype=np.uint8)
PRESENT_SBOX_OFFICIAL_INV = np.argsort(PRESENT_SBOX_OFFICIAL).astype(np.uint8)
assert np.array_equal(PRESENT_SBOX_OFFICIAL, w3.PRESENT_SBOX)

# Default PRESENT_SBOX always points to the official CHES 2007 specification
PRESENT_SBOX = PRESENT_SBOX_OFFICIAL
PRESENT_SBOX_INV = PRESENT_SBOX_OFFICIAL_INV

# Preserved solely for the explicit reconciliation check in script 06
PRESENT_SBOX_WAVE2A_TYPO = np.array([
    0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD,
    0x3, 0xE, 0xF, 0x8, 0x4, 0x1, 0x2, 0x7,
], dtype=np.uint8)

MUL_GF16 = np.array([[cr.gf4_mul(a, b, 0x13) for b in range(16)] for a in range(16)], dtype=np.uint8)
INV_GF16 = np.array([cr.gf4_inv(a, 0x13) for a in range(16)], dtype=np.uint8)


def gf16_mat_mul(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    m, k = A.shape
    k2, n = B.shape
    assert k == k2
    C = np.zeros((m, n), dtype=np.uint8)
    for i in range(m):
        for j in range(n):
            acc = 0
            for t in range(k):
                acc ^= int(MUL_GF16[A[i, t], B[t, j]])
            C[i, j] = acc
    return C


def gf16_mat_pow(A: np.ndarray, e: int) -> np.ndarray:
    n = A.shape[0]
    res = np.eye(n, dtype=np.uint8)
    base = A.copy()
    while e > 0:
        if e & 1:
            res = gf16_mat_mul(res, base)
        base = gf16_mat_mul(base, base)
        e >>= 1
    return res


def gf16_mat_inv(A: np.ndarray) -> np.ndarray:
    n = A.shape[0]
    aug = np.hstack([A.copy(), np.eye(n, dtype=np.uint8)])
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r, col] != 0)
        if piv != col:
            aug[[col, piv]] = aug[[piv, col]]
        inv_p = int(INV_GF16[aug[col, col]])
        for c in range(2 * n):
            aug[col, c] = MUL_GF16[aug[col, c], inv_p]
        for r in range(n):
            if r != col and aug[r, col] != 0:
                f = int(aug[r, col])
                for c in range(2 * n):
                    aug[r, c] ^= MUL_GF16[f, aug[col, c]]
    invA = aug[:, n:].copy()
    assert np.array_equal(gf16_mat_mul(A, invA), np.eye(n, dtype=np.uint8))
    return invA


def build_serial_matrix_gf16(coeffs: list[int]) -> np.ndarray:
    d = len(coeffs)
    A = np.zeros((d, d), dtype=np.uint8)
    for i in range(d - 1):
        A[i, i + 1] = 1
    for j, c in enumerate(coeffs):
        A[d - 1, j] = c
    return gf16_mat_pow(A, d)


LED_M = build_serial_matrix_gf16([4, 1, 2, 2])
LED_M_INV = gf16_mat_inv(LED_M)
PHOTON_P100_M = build_serial_matrix_gf16([1, 2, 9, 9, 2])
PHOTON_P100_M_INV = gf16_mat_inv(PHOTON_P100_M)
PHOTON_P256_M = build_serial_matrix_gf16([2, 4, 2, 11, 2, 8, 5, 6])
PHOTON_P256_M_INV = gf16_mat_inv(PHOTON_P256_M)


# =============================================================================
# 3. KEY-ALTERNATING & EVEN-MANSOUR GROESTL-512 (P1024 / Q1024) WRAPPERS
# =============================================================================
def groestl1024_ka_encrypt_batch(
    P: np.ndarray,
    rks: np.ndarray,
    variant: str = "P",
    rounds: int = 5,
    sbox: np.ndarray = cw.S_AES,
    final_mix: bool = True,
) -> np.ndarray:
    st = P.copy()
    for r in range(rounds):
        rc = cw.G_arc_matrix(r, variant, 16)
        st ^= rks[r] ^ rc
        st = sbox[st]
        st = cw.G_shift_bytes_batch(st, variant)
        if r < rounds - 1 or final_mix:
            st = cw.G_mix_bytes_batch(st)
    st ^= rks[rounds]
    return st


def groestl1024_ka_decrypt_batch(
    C: np.ndarray,
    rks: np.ndarray,
    variant: str = "P",
    rounds: int = 5,
    sbox: np.ndarray = cw.S_AES,
    sbox_inv: np.ndarray | None = None,
    final_mix: bool = True,
) -> np.ndarray:
    if sbox_inv is None:
        sbox_inv = np.argsort(sbox).astype(np.uint8)
    st = C.copy() ^ rks[rounds]
    for r in range(rounds - 1, -1, -1):
        if r < rounds - 1 or final_mix:
            st = cw.G_mix_bytes_inv_batch(st)
        st = cw.G_shift_bytes_inv_batch(st, variant)
        st = sbox_inv[st]
        rc = cw.G_arc_matrix(r, variant, 16)
        st ^= rks[r] ^ rc
    return st


# =============================================================================
# 4. MASTER RULE #1 OFFICIAL KAT GATE (ALL 12 STANDARDIZED PRIMITIVES)
# =============================================================================
def verify_all_standards(verbose: bool = True) -> dict:
    res: dict[str, str] = {}

    # 1. AES-128/192/256 (FIPS 197), Rijndael-256 (App. D), Khazad & Anubis (NESSIE)
    cc.run_all_official_self_tests(verbose=False)
    res["AES_128_192_256_FIPS197"] = "PASS"
    res["Rijndael_256_DesignOfRijndael_AppD_2vec"] = "PASS"
    res["Khazad_Anubis_NESSIE"] = "PASS"

    # 2. Rijndael-192 (Nb=6, Nk=6, 12 rounds, SR=[0,1,2,3], Design of Rijndael App. D)
    pt192 = np.frombuffer(bytes(24), dtype=np.uint8).reshape(6, 4).T[None, :, :].copy()
    rks192 = cc.rijndael_expand_key(bytes(24), Nb=6, rounds=12)
    ct192 = cc.rijndael_encrypt_batch(pt192, rks192, Nb=6, rounds=12, final_linear=False)
    ct192_hex = ct192[0].T.tobytes().hex()
    assert ct192_hex == "c6348be20007bac4a8bd62890c8147a2432e760e9a9f9ab8", f"Rijndael-192 mismatch: {ct192_hex}"
    assert np.array_equal(cc.rijndael_decrypt_batch(ct192, rks192, Nb=6, rounds=12, final_linear=False), pt192)
    res["Rijndael_192_DesignOfRijndael_AppD"] = f"PASS ({ct192_hex[:16]}...)"

    # 3. Whirlpool (ISO/IEC 10118-3), Groestl-256 & Groestl-512 (SHA-3 R3 Final)
    cw.run_all_self_tests(verbose=False)
    res["Whirlpool_ISO10118_3_3vec"] = "PASS"
    res["Groestl_256_P512_Q512_SHA3R3_3vec"] = "PASS"
    res["Groestl_512_P1024_Q1024_SHA3R3_2vec"] = "PASS"

    # 4. Key-Alternating Groestl-512 invertibility & zero-key equivalence
    rng = np.random.default_rng(2026)
    P_t = rng.integers(0, 256, size=(8, 8, 16), dtype=np.uint8)
    z_rks = np.zeros((15, 8, 16), dtype=np.uint8)
    for var in ("P", "Q"):
        assert np.array_equal(
            groestl1024_ka_encrypt_batch(P_t, z_rks, variant=var, rounds=14, final_mix=True),
            cw.groestl_perm_batch(P_t, var, rounds=14, final_mix=True),
        )
        r_rks = rng.integers(0, 256, size=(6, 8, 16), dtype=np.uint8)
        c_5 = groestl1024_ka_encrypt_batch(P_t, r_rks, variant=var, rounds=5, final_mix=True)
        assert np.array_equal(groestl1024_ka_decrypt_batch(c_5, r_rks, variant=var, rounds=5, final_mix=True), P_t)
    res["Groestl_512_KeyAlternating_Exact"] = "PASS"

    # 5. ARIA, Camellia, SM4, CLEFIA-128 (RFC 6114)
    cr_checks = cr.verify_all_official_test_vectors(verbose=False)
    k_cl = bytes.fromhex("ffeeddccbbaa99887766554433221100")
    p_cl = bytes.fromhex("000102030405060708090a0b0c0d0e0f")
    wk, rk, _ = cr.clefia128_key_schedule(k_cl)
    p_u32 = np.frombuffer(p_cl, dtype=">u4").astype(np.uint32)[None, :]
    c_u32 = cr.clefia128_encrypt_u32_batch(p_u32, wk, rk, rounds=18, use_whitening=True)
    got_cl = c_u32[0].astype(">u4").tobytes().hex()
    assert got_cl == "de2bf2fd9b74aacdf1298555459494fd"
    assert np.array_equal(cr.clefia128_decrypt_u32_batch(c_u32, wk, rk, rounds=18, use_whitening=True), p_u32)
    res["CLEFIA_128_RFC6114"] = f"PASS (CT={got_cl})"
    res["ARIA_Camellia_SM4_RFC_GBT"] = "PASS (" + cr_checks["OpenSSL3_CrossCheck_ARIA_Camellia_SM4_16x"] + ")"

    # 6. Official CHES 2007 PRESENT, LED-64/128 (5/5 TVs) & ISO/IEC 29192-5 PHOTON-256 / P100
    r3 = w3.verify_all_4bit_standards(verbose=False)
    assert np.array_equal(gf16_mat_mul(LED_M, LED_M_INV), np.eye(4, dtype=np.uint8))
    assert np.array_equal(gf16_mat_mul(PHOTON_P100_M, PHOTON_P100_M_INV), np.eye(5, dtype=np.uint8))
    assert np.array_equal(gf16_mat_mul(PHOTON_P256_M, PHOTON_P256_M_INV), np.eye(8, dtype=np.uint8))
    res["LED_64_128_CHES2011_5TV"] = r3["LED_64_128_CHES2011_5TV"]
    res["PHOTON_256_ISO29192_5_and_P100"] = r3["PHOTON_256_ISO29192_5"] + " + P100 MDS exact"

    if verbose:
        print("=" * 88)
        print("OFFICIAL KAT GATE — ALL 12 STANDARDIZED PRIMITIVES VERIFIED BIT-FOR-BIT (PASS)")
        for k, v in res.items():
            print(f"  [PASS] {k:42s}: {v}")
        print("=" * 88)
    return res


if __name__ == "__main__":
    verify_all_standards(verbose=True)
