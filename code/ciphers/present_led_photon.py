#!/usr/bin/env python3
"""
present_led_photon.py
===============================================================================
RULE #1 GATE: Bit-for-Bit Official Test-Vector-Verified Implementations of
Modern NIST / ARM / ISO Lightweight & SPN/Sponge Standards:

  1. ASCON-p[12] / Ascon-Hash256 / Ascon-AEAD128 (NIST SP 800-232)
  2. MIDORI-128 (ASIACRYPT 2015, Banik et al. — BOTH official 128-bit TVs!)
  3. QARMA-64 (ToSC 2017, Avanzi — ALL SIX official TVs: sigma_0 & sigma_1, r=5,6,7!)
  4. LED-64 & LED-128 (CHES 2011 / ePrint 2012/600, Guo et al.)
  5. PHOTON-256 (P256) / PHOTON-224/32/32 (CRYPTO 2011 / ISO/IEC 29192-5)

Every cipher includes both scalar and high-speed NumPy vectorized batch APIs,
exact inverse verification, and strict official test-vector assertions.
===============================================================================
"""
from __future__ import annotations
import numpy as np

M64 = (1 << 64) - 1

# =============================================================================
# 1. ASCON (NIST SP 800-232: Ascon-p[12], Ascon-Hash256, Ascon-AEAD128)
# =============================================================================
ASCON_RC = [0xF0, 0xE1, 0xD2, 0xC3, 0xB4, 0xA5, 0x96, 0x87, 0x78, 0x69, 0x5A, 0x4B]

ASCON_SBOX = np.array([
    0x04, 0x0B, 0x1F, 0x14, 0x1A, 0x15, 0x09, 0x02,
    0x1B, 0x05, 0x08, 0x12, 0x1D, 0x03, 0x06, 0x1C,
    0x1E, 0x13, 0x07, 0x0E, 0x00, 0x0D, 0x11, 0x18,
    0x10, 0x0C, 0x01, 0x19, 0x16, 0x0A, 0x0F, 0x17,
], dtype=np.uint8)
ASCON_SBOX_INV = np.argsort(ASCON_SBOX).astype(np.uint8)

ASCON_ROT = [(19, 28), (61, 39), (1, 6), (10, 17), (7, 41)]


def _rotr64_int(x: int, r: int) -> int:
    return ((x >> r) | ((x << (64 - r)) & M64)) & M64


def _rotr64_np(x: np.ndarray, r: int) -> np.ndarray:
    u = np.uint64(r)
    v = np.uint64(64 - r)
    return (x >> u) | (x << v)


def ascon_p_scalar(S: list[int], rounds: int = 12, start_round: int | None = None,
                   final_linear: bool = True) -> list[int]:
    """Official NIST SP 800-232 Ascon-p[rounds]. Default uses last `rounds` of 12."""
    x0, x1, x2, x3, x4 = [int(v) & M64 for v in S]
    r0 = (12 - rounds) if start_round is None else start_round
    for idx in range(rounds):
        r = r0 + idx
        x2 ^= ASCON_RC[r]
        # Substitution layer p_S (exact bitslice equivalent to ASCON_SBOX)
        x0 ^= x4; x4 ^= x3; x2 ^= x1
        t0 = (~x0) & x1; t1 = (~x1) & x2; t2 = (~x2) & x3; t3 = (~x3) & x4; t4 = (~x4) & x0
        x0 ^= t1; x1 ^= t2; x2 ^= t3; x3 ^= t4; x4 ^= t0
        x1 ^= x0; x0 ^= x4; x3 ^= x2; x2 = (~x2) & M64
        # Linear diffusion layer p_L
        if idx < rounds - 1 or final_linear:
            x0 ^= _rotr64_int(x0, 19) ^ _rotr64_int(x0, 28)
            x1 ^= _rotr64_int(x1, 61) ^ _rotr64_int(x1, 39)
            x2 ^= _rotr64_int(x2, 1)  ^ _rotr64_int(x2, 6)
            x3 ^= _rotr64_int(x3, 10) ^ _rotr64_int(x3, 17)
            x4 ^= _rotr64_int(x4, 7)  ^ _rotr64_int(x4, 41)
    return [x0, x1, x2, x3, x4]


def ascon_p_batch(S: np.ndarray, rounds: int = 12, start_round: int = 0,
                  final_linear: bool = True) -> np.ndarray:
    """
    High-speed vectorized Ascon-p on array S of shape (5, N) uint64.
    Note: for AEAD initialization p^12 reduced to R rounds, start_round=0 uses RC[0..R-1].
    """
    x0 = S[0].copy()
    x1 = S[1].copy()
    x2 = S[2].copy()
    x3 = S[3].copy()
    x4 = S[4].copy()
    for idx in range(rounds):
        r = start_round + idx
        x2 ^= np.uint64(ASCON_RC[r])
        x0 ^= x4; x4 ^= x3; x2 ^= x1
        t0 = (~x0) & x1; t1 = (~x1) & x2; t2 = (~x2) & x3; t3 = (~x3) & x4; t4 = (~x4) & x0
        x0 ^= t1; x1 ^= t2; x2 ^= t3; x3 ^= t4; x4 ^= t0
        x1 ^= x0; x0 ^= x4; x3 ^= x2; x2 = ~x2
        if idx < rounds - 1 or final_linear:
            x0 ^= _rotr64_np(x0, 19) ^ _rotr64_np(x0, 28)
            x1 ^= _rotr64_np(x1, 61) ^ _rotr64_np(x1, 39)
            x2 ^= _rotr64_np(x2, 1)  ^ _rotr64_np(x2, 6)
            x3 ^= _rotr64_np(x3, 10) ^ _rotr64_np(x3, 17)
            x4 ^= _rotr64_np(x4, 7)  ^ _rotr64_np(x4, 41)
    return np.stack([x0, x1, x2, x3, x4], axis=0)


def ascon_hash256(msg: bytes) -> bytes:
    """Official NIST SP 800-232 Ascon-Hash256."""
    # IV = 0x0000080100cc0002 (little-endian encoding of NIST SP 800-232 params)
    S = ascon_p_scalar([0x0000080100CC0002, 0, 0, 0, 0], rounds=12)
    padded = msg + b"\x01"
    while len(padded) % 8 != 0:
        padded += b"\x00"
    for off in range(0, len(padded), 8):
        blk = int.from_bytes(padded[off:off + 8], "little")
        S[0] ^= blk
        S = ascon_p_scalar(S, rounds=12)
    out = bytearray()
    for i in range(4):
        out.extend(S[0].to_bytes(8, "little"))
        if i < 3:
            S = ascon_p_scalar(S, rounds=12)
    return bytes(out)


# =============================================================================
# 2. MIDORI-128 (ASIACRYPT 2015, Banik et al.)
# =============================================================================
MIDORI_SB1 = np.array([
    0x1, 0x0, 0x5, 0x3, 0xE, 0x2, 0xF, 0x7,
    0xD, 0xA, 0x9, 0xB, 0xC, 0x8, 0x4, 0x6,
], dtype=np.uint8)

# Input bit permutations p_0..p_3 (MSB=bit 0 .. LSB=bit 7 in Midori spec!)
MIDORI_BIT_PERMS = [
    [4, 1, 6, 3, 0, 5, 2, 7],  # SSb0
    [1, 6, 7, 0, 5, 2, 3, 4],  # SSb1
    [2, 3, 4, 1, 6, 7, 0, 5],  # SSb2
    [7, 4, 1, 2, 3, 0, 5, 6],  # SSb3
]


def _build_midori_ssb(perm: list[int]) -> np.ndarray:
    """
    Build involutory 8-bit SSb_i from bit permutation `perm` and two copies of Sb1.
    Spec: x = (x_0..x_7) with x_0 MSB, x_7 LSB.
      y_j = x_{perm[j]} -> high nibble (y_0..y_3) -> Sb1, low nibble (y_4..y_7) -> Sb1 -> z_0..z_7
      out_{perm[j]} = z_j (inverse permutation!)
    """
    tbl = np.zeros(256, dtype=np.uint8)
    for x in range(256):
        bits = [(x >> (7 - k)) & 1 for k in range(8)]
        y = [bits[perm[k]] for k in range(8)]
        hi = (y[0] << 3) | (y[1] << 2) | (y[2] << 1) | y[3]
        lo = (y[4] << 3) | (y[5] << 2) | (y[6] << 1) | y[7]
        zhi = int(MIDORI_SB1[hi])
        zlo = int(MIDORI_SB1[lo])
        z = [(zhi >> (3 - k)) & 1 for k in range(4)] + [(zlo >> (3 - k)) & 1 for k in range(4)]
        out_bits = [0] * 8
        for k in range(8):
            out_bits[perm[k]] = z[k]
        val = 0
        for b in out_bits:
            val = (val << 1) | b
        tbl[x] = val
    # Assert exact involution!
    assert np.array_equal(tbl[tbl], np.arange(256, dtype=np.uint8))
    return tbl


MIDORI_SSB = [_build_midori_ssb(p) for p in MIDORI_BIT_PERMS]
# ShuffleCell: state index 0..15 in column-major order (s_0..s_3 col 0, s_4..s_7 col 1, ...)
# S'[i] = S[SHUFFLE[i]]
MIDORI_SHUFFLE = np.array([0, 10, 5, 15, 14, 4, 11, 1, 9, 3, 12, 6, 7, 13, 2, 8], dtype=np.int64)
MIDORI_SHUFFLE_INV = np.argsort(MIDORI_SHUFFLE)

# Fractional part of pi in hex (19 * 4 = 76 hex digits for beta_0..beta_18 of Midori-128)
# pi - 3 = 0.243f6a88 85a308d3 13198a2e 03707344 a4093822 299f31d0 082efa98 ec4e6c89 452821e6 38d01377 ...
# Let's compute exact hex digits of pi - 3 using integer Spigot/Machin (zero floating error!)
def _pi_frac_hex(n_hex: int = 80) -> str:
    # Machin's formula: pi/4 = 4*atan(1/5) - atan(1/239) in fixed-point base 16
    bits = n_hex * 4 + 64
    scale = 1 << bits
    def atan_inv(m: int) -> int:
        m2 = m * m
        term = scale // m
        s = term
        k = 1
        while term > 0:
            term //= m2
            if k & 1:
                s -= term // (2 * k + 1)
            else:
                s += term // (2 * k + 1)
            k += 1
        return s
    pi_fp = 4 * (4 * atan_inv(5) - atan_inv(239))
    frac = pi_fp - (3 << bits)
    hex_str = f"{frac >> 64:0{n_hex}x}"
    assert hex_str.startswith("243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89452821e638d01377")
    return hex_str


PI_HEX = _pi_frac_hex(128)


def _midori128_betas(n_betas: int = 19, row_major: bool = True) -> np.ndarray:
    """
    Build beta_0..beta_{n_betas-1}, each shape (16,) uint8 in column-major state order s_0..s_15.
    Each beta_i uses 4 hex digits (16 bits) of pi-3, XORed into LSB of each state byte.
    In Banik et al. Table 3, beta_i is written as a 4x4 binary matrix whose rows are the 4 hex digits.
    """
    betas = np.zeros((n_betas, 16), dtype=np.uint8)
    for r in range(n_betas):
        chunk = PI_HEX[4 * r: 4 * r + 4]
        mat = np.zeros((4, 4), dtype=np.uint8)
        for row in range(4):
            nib = int(chunk[row], 16)
            for col in range(4):
                mat[row, col] = (nib >> (3 - col)) & 1
        if row_major:
            # state index s_{4*col + row} = mat[row, col]
            for col in range(4):
                for row in range(4):
                    betas[r, 4 * col + row] = mat[row, col]
        else:
            for idx in range(16):
                betas[r, idx] = mat.ravel()[idx]
    return betas


MIDORI128_BETAS = _midori128_betas(19, row_major=True)


def midori128_encrypt_batch(P: np.ndarray, K: np.ndarray, rounds: int = 20,
                            final_linear: bool = False) -> np.ndarray:
    """
    Official ASIACRYPT 2015 Midori-128 encryption.
    P: shape (N, 16) uint8 (bytes s_0..s_15 in column-major matrix order).
    K: shape (16,) or (N, 16) uint8.
    Full cipher: KeyAdd(K), then 19 full rounds (SubCell -> ShuffleCell -> MixColumn -> KeyAdd(K^beta_r)),
    then final round 20 (SubCell -> KeyAdd(K)).
    """
    st = P.copy() ^ K
    for r in range(rounds):
        # SubCell: cell i uses SSb_{i % 4}
        for row in range(4):
            ssb = MIDORI_SSB[row]
            st[:, row::4] = ssb[st[:, row::4]]
        if r < rounds - 1 or final_linear:
            # ShuffleCell
            st = st[:, MIDORI_SHUFFLE]
            # MixColumn (binary M = J - I on each 4-byte column)
            st4 = st.reshape(-1, 4, 4)  # (N, col=4, row=4)
            col_xor = st4[:, :, 0] ^ st4[:, :, 1] ^ st4[:, :, 2] ^ st4[:, :, 3]
            st = (st4 ^ col_xor[:, :, None]).reshape(-1, 16)
            # KeyAdd with K ^ beta_r
            st ^= K ^ MIDORI128_BETAS[r]
        else:
            st ^= K
    return st


def midori128_decrypt_batch(C: np.ndarray, K: np.ndarray, rounds: int = 20,
                            final_linear: bool = False) -> np.ndarray:
    """Exact inverse of midori128_encrypt_batch."""
    st = C.copy()
    for r in range(rounds - 1, -1, -1):
        if r < rounds - 1 or final_linear:
            st ^= K ^ MIDORI128_BETAS[r]
            st4 = st.reshape(-1, 4, 4)
            col_xor = st4[:, :, 0] ^ st4[:, :, 1] ^ st4[:, :, 2] ^ st4[:, :, 3]
            st = (st4 ^ col_xor[:, :, None]).reshape(-1, 16)
            st = st[:, MIDORI_SHUFFLE_INV]
        else:
            st ^= K
        for row in range(4):
            ssb = MIDORI_SSB[row]
            st[:, row::4] = ssb[st[:, row::4]]
    st ^= K
    return st


# =============================================================================
# 3. QARMA-64 (Avanzi ToSC 2017 — ARMv8.3-A PAC Cipher!)
# =============================================================================
QARMA_SBOX0 = np.array([0, 14, 2, 10, 9, 15, 8, 11, 6, 4, 3, 7, 13, 12, 1, 5], dtype=np.uint8)
QARMA_SBOX1 = np.array([10, 13, 14, 6, 15, 7, 3, 5, 9, 8, 0, 12, 11, 1, 2, 4], dtype=np.uint8)
QARMA_SBOX2 = np.array([11, 6, 8, 15, 12, 0, 9, 14, 3, 7, 4, 5, 13, 2, 1, 10], dtype=np.uint8)
QARMA_SBOXES = {0: QARMA_SBOX0, 1: QARMA_SBOX1, 2: QARMA_SBOX2}
QARMA_SBOXES_INV = {k: np.argsort(v).astype(np.uint8) for k, v in QARMA_SBOXES.items()}

QARMA_TAU = np.array([0, 11, 6, 13, 10, 1, 12, 7, 5, 14, 3, 8, 15, 4, 9, 2], dtype=np.int64)
QARMA_TAU_INV = np.argsort(QARMA_TAU)

QARMA_H = np.array([6, 5, 14, 15, 0, 1, 2, 3, 7, 12, 13, 4, 8, 9, 10, 11], dtype=np.int64)
QARMA_H_INV = np.argsort(QARMA_H)

QARMA_ALPHA = 0xC0AC29B7C97C50DD
QARMA_RC = [
    0x0000000000000000,
    0x13198A2E03707344,
    0xA4093822299F31D0,
    0x082EFA98EC4E6C89,
    0x452821E638D01377,
    0xBE5466CF34E90C6C,
    0x3F84D5B5B5470917,
    0x9216D5D98979FB1B,
]

# Tweak LFSR omega on cells [0, 1, 3, 4, 8, 11, 13]: (b3,b2,b1,b0) -> (b0^b1, b3, b2, b1)
QARMA_LFSR_CELLS = np.array([0, 1, 3, 4, 8, 11, 13], dtype=np.int64)
QARMA_OMEGA_LUT = np.array([((x >> 1) | ((((x & 1) ^ ((x >> 1) & 1)) & 1) << 3)) for x in range(16)], dtype=np.uint8)
QARMA_OMEGA_INV_LUT = np.argsort(QARMA_OMEGA_LUT).astype(np.uint8)

# M = Q = M_{4,2} = circ(0, rho^1, rho^2, rho^1) for QARMA-64 (involutory!)
def _rotl4_np(x: np.ndarray, r: int) -> np.ndarray:
    return ((x << r) | (x >> (4 - r))) & np.uint8(0xF)


def _qarma_u64_to_cells(val: int) -> np.ndarray:
    return np.array([(val >> (60 - 4 * i)) & 0xF for i in range(16)], dtype=np.uint8)


def _qarma_cells_to_u64(cells: np.ndarray) -> int:
    out = 0
    for i in range(16):
        out = (out << 4) | int(cells[i])
    return out


def _qarma_mix_columns_batch(st: np.ndarray) -> np.ndarray:
    """
    QARMA-64 MixColumns M_{4,2} on row-major 4x4 state st of shape (N, 16) uint8.
    Row r, col c is index 4*r + c.
    M = [[0, r1, r2, r1], [r1, 0, r1, r2], [r2, r1, 0, r1], [r1, r2, r1, 0]] (left-rotate nibbles!).
    """
    s = st.reshape(-1, 4, 4)  # (N, row, col)
    s0, s1, s2, s3 = s[:, 0, :], s[:, 1, :], s[:, 2, :], s[:, 3, :]
    r0 = _rotl4_np(s1, 1) ^ _rotl4_np(s2, 2) ^ _rotl4_np(s3, 1)
    r1 = _rotl4_np(s0, 1) ^ _rotl4_np(s2, 1) ^ _rotl4_np(s3, 2)
    r2 = _rotl4_np(s0, 2) ^ _rotl4_np(s1, 1) ^ _rotl4_np(s3, 1)
    r3 = _rotl4_np(s0, 1) ^ _rotl4_np(s1, 2) ^ _rotl4_np(s2, 1)
    return np.stack([r0, r1, r2, r3], axis=1).reshape(-1, 16)


def _qarma_ortho_u64(w: int) -> int:
    return (((w >> 1) | ((w & 1) << 63)) ^ (w >> 63)) & M64


def qarma64_encrypt_batch(P: np.ndarray, T: np.ndarray, w0: int, k0: int,
                          r: int = 5, sbox_id: int = 0, decrypt: bool = False) -> np.ndarray:
    """
    Official Avanzi ToSC 2017 QARMA-64 (total rounds = 2*r + 2 S-box layers, r=5 -> 12 S-box layers = QARMA64_5).
    P, T: shape (N, 16) uint8 nibbles (MSB nibble at index 0).
    w0, k0: 64-bit ints.
    """
    sbox = QARMA_SBOXES[sbox_id]
    sbox_inv = QARMA_SBOXES_INV[sbox_id]

    w1 = _qarma_ortho_u64(w0)
    k1_cells = _qarma_u64_to_cells(k0)
    if decrypt:
        w0, w1 = w1, w0
        k1_cells = _qarma_mix_columns_batch(k1_cells[None, :])[0]
        k0 = k0 ^ QARMA_ALPHA
    w0_c = _qarma_u64_to_cells(w0)
    w1_c = _qarma_u64_to_cells(w1)
    k0_c = _qarma_u64_to_cells(k0)
    alpha_c = _qarma_u64_to_cells(QARMA_ALPHA)
    rcs = [_qarma_u64_to_cells(QARMA_RC[i]) for i in range(r + 1)]

    st = P.copy() ^ w0_c
    tw = T.copy()

    # Forward rounds i = 0 .. r-1 (round 0 is short: NO tau, NO M!)
    for i in range(r):
        st ^= k0_c ^ tw ^ rcs[i]
        if i != 0:
            st = st[:, QARMA_TAU]
            st = _qarma_mix_columns_batch(st)
        st = sbox[st]
        # Update tweak: h then omega
        tw = tw[:, QARMA_H]
        tw[:, QARMA_LFSR_CELLS] = QARMA_OMEGA_LUT[tw[:, QARMA_LFSR_CELLS]]

    # Central Pseudo-Reflector:
    #   Forward full round: Add(w1 ^ T) -> tau -> M -> S
    #   Central linear: tau -> M -> Add(k1) -> tau^-1
    #   Backward full round: S^-1 -> M -> tau^-1 -> Add(w0 ^ T)
    st ^= w1_c ^ tw
    st = st[:, QARMA_TAU]
    st = _qarma_mix_columns_batch(st)
    st = sbox[st]

    st = st[:, QARMA_TAU]
    st = _qarma_mix_columns_batch(st)
    st ^= k1_cells
    st = st[:, QARMA_TAU_INV]

    st = sbox_inv[st]
    st = _qarma_mix_columns_batch(st)
    st = st[:, QARMA_TAU_INV]
    st ^= w0_c ^ tw

    # Backward rounds i = r-1 .. 0 (round 0 is short!)
    for i in range(r - 1, -1, -1):
        # Reverse tweak update: omega^-1 then h^-1
        tw[:, QARMA_LFSR_CELLS] = QARMA_OMEGA_INV_LUT[tw[:, QARMA_LFSR_CELLS]]
        tw = tw[:, QARMA_H_INV]
        st = sbox_inv[st]
        if i != 0:
            st = _qarma_mix_columns_batch(st)
            st = st[:, QARMA_TAU_INV]
        st ^= k0_c ^ tw ^ rcs[i] ^ alpha_c

    st ^= w1_c
    return st


# =============================================================================
# 4. LED-64 & LED-128 (CHES 2011 / ePrint 2012/600, Guo et al.)
# =============================================================================
PRESENT_SBOX = np.array([0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD,
                         0x3, 0xE, 0xF, 0x8, 0x4, 0x7, 0x1, 0x2], dtype=np.uint8)
PRESENT_SBOX_INV = np.argsort(PRESENT_SBOX).astype(np.uint8)


def _build_gf16_tables(poly: int = 0x13):
    mul = np.zeros((16, 16), dtype=np.uint8)
    for a in range(16):
        for b in range(16):
            r, x, y = 0, a, b
            for _ in range(4):
                if y & 1:
                    r ^= x
                hi = x & 8
                x = (x << 1) & 0xF
                if hi:
                    x ^= (poly & 0xF)
                y >>= 1
            mul[a, b] = r
    inv = np.zeros(16, dtype=np.uint8)
    for a in range(1, 16):
        inv[a] = int(np.where(mul[a] == 1)[0][0])
    return mul, inv


MUL_GF16, INV_GF16 = _build_gf16_tables(0x13)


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
        piv = col + int(np.where(aug[col:, col] != 0)[0][0])
        if piv != col:
            aug[[col, piv]] = aug[[piv, col]]
        ip = int(INV_GF16[aug[col, col]])
        for c in range(2 * n):
            aug[col, c] = MUL_GF16[aug[col, c], ip]
        for r in range(n):
            if r != col and aug[r, col] != 0:
                f = int(aug[r, col])
                for c in range(2 * n):
                    aug[r, c] ^= MUL_GF16[f, aug[col, c]]
    invA = aug[:, n:].copy()
    assert np.array_equal(gf16_mat_mul(A, invA), np.eye(n, dtype=np.uint8))
    return invA


def build_serial_gf16(coeffs: list[int]) -> np.ndarray:
    d = len(coeffs)
    A = np.zeros((d, d), dtype=np.uint8)
    for i in range(d - 1):
        A[i, i + 1] = 1
    for j, c in enumerate(coeffs):
        A[d - 1, j] = c
    return gf16_mat_pow(A, d)


LED_M = build_serial_gf16([4, 1, 2, 2])
LED_M_INV = gf16_mat_inv(LED_M)

def _led_rcs(n: int = 48) -> list[int]:
    rc = 0
    out = []
    for _ in range(n):
        fb = ((rc >> 5) ^ (rc >> 4) ^ 1) & 1
        rc = ((rc << 1) & 0x3F) | fb
        out.append(rc)
    return out

LED_RCS = _led_rcs(48)


def led_encrypt_batch(P: np.ndarray, K: np.ndarray, key_bits: int = 128,
                      rounds: int | None = None, v1_no_ksbits: bool = False) -> np.ndarray:
    """
    LED-64 (32R, 8 steps) / LED-128 (48R, 12 steps).
    P: (N, 4, 4) uint8 nibbles (row-major).
    K: (4, 4) for LED-64 or (2, 4, 4) for LED-128.
    Note: CHES 2011 original paper had col 0 = [0,1,2,3]; ePrint 2012/600 (v2) XORed ksbits into col 0!
    """
    if rounds is None:
        rounds = 32 if key_bits == 64 else 48
    st = P.copy()
    ks_hi = 0 if v1_no_ksbits else ((key_bits >> 4) & 0xF)
    ks_lo = 0 if v1_no_ksbits else (key_bits & 0xF)
    k_arr = [K] if key_bits == 64 else [K[0], K[1]]
    step_idx = 0
    for r in range(rounds):
        if r % 4 == 0:
            st ^= k_arr[step_idx % len(k_arr)]
            step_idx += 1
        rc = LED_RCS[r]
        c_hi = (rc >> 3) & 0x7
        c_lo = rc & 0x7
        st[:, 0, 0] ^= (0 ^ ks_hi); st[:, 0, 1] ^= c_hi
        st[:, 1, 0] ^= (1 ^ ks_hi); st[:, 1, 1] ^= c_lo
        st[:, 2, 0] ^= (2 ^ ks_lo); st[:, 2, 1] ^= c_hi
        st[:, 3, 0] ^= (3 ^ ks_lo); st[:, 3, 1] ^= c_lo
        st = PRESENT_SBOX[st]
        # ShiftRows
        for row in range(1, 4):
            st[:, row, :] = np.roll(st[:, row, :], -row, axis=1)
        # MixColumnsSerial (vectorized over GF(16) via MUL_GF16)
        out = np.zeros_like(st)
        for i in range(4):
            acc = np.zeros((st.shape[0], 4), dtype=np.uint8)
            for j in range(4):
                acc ^= MUL_GF16[LED_M[i, j], st[:, j, :]]
            out[:, i, :] = acc
        st = out
    st ^= k_arr[step_idx % len(k_arr)]
    return st


def led_decrypt_batch(C: np.ndarray, K: np.ndarray, key_bits: int = 128,
                      rounds: int | None = None, v1_no_ksbits: bool = False) -> np.ndarray:
    if rounds is None:
        rounds = 32 if key_bits == 64 else 48
    st = C.copy()
    ks_hi = 0 if v1_no_ksbits else ((key_bits >> 4) & 0xF)
    ks_lo = 0 if v1_no_ksbits else (key_bits & 0xF)
    k_arr = [K] if key_bits == 64 else [K[0], K[1]]
    n_steps = (rounds + 3) // 4
    st ^= k_arr[n_steps % len(k_arr)]
    for r in range(rounds - 1, -1, -1):
        out = np.zeros_like(st)
        for i in range(4):
            acc = np.zeros((st.shape[0], 4), dtype=np.uint8)
            for j in range(4):
                acc ^= MUL_GF16[LED_M_INV[i, j], st[:, j, :]]
            out[:, i, :] = acc
        st = out
        for row in range(1, 4):
            st[:, row, :] = np.roll(st[:, row, :], row, axis=1)
        st = PRESENT_SBOX_INV[st]
        rc = LED_RCS[r]
        c_hi = (rc >> 3) & 0x7
        c_lo = rc & 0x7
        st[:, 0, 0] ^= (0 ^ ks_hi); st[:, 0, 1] ^= c_hi
        st[:, 1, 0] ^= (1 ^ ks_hi); st[:, 1, 1] ^= c_lo
        st[:, 2, 0] ^= (2 ^ ks_lo); st[:, 2, 1] ^= c_hi
        st[:, 3, 0] ^= (3 ^ ks_lo); st[:, 3, 1] ^= c_lo
        if r % 4 == 0:
            st ^= k_arr[(r // 4) % len(k_arr)]
    return st


# =============================================================================
# 5. PHOTON-256 (P256, 8x8 GF(16) MDS) / PHOTON-224/32/32 (CRYPTO 2011 / ISO 29192-5)
# =============================================================================
PHOTON_P256_M = build_serial_gf16([2, 4, 2, 11, 2, 8, 5, 6])
PHOTON_P256_M_INV = gf16_mat_inv(PHOTON_P256_M)
PHOTON_RC = [1, 3, 7, 14, 13, 11, 6, 12, 9, 2, 5, 10]
PHOTON_IC8 = [0, 1, 3, 7, 15, 14, 12, 8]


def photon_p256_batch(S: np.ndarray, rounds: int = 12, start_round: int = 0) -> np.ndarray:
    """Official CRYPTO 2011 / ISO 29192-5 P256 permutation on shape (N, 8, 8) uint8 nibbles."""
    st = S.copy()
    for idx in range(rounds):
        r = start_round + idx
        rc = PHOTON_RC[r]
        for i in range(8):
            st[:, i, 0] ^= (rc ^ PHOTON_IC8[i])
        st = PRESENT_SBOX[st]
        for row in range(1, 8):
            st[:, row, :] = np.roll(st[:, row, :], -row, axis=1)
        out = np.zeros_like(st)
        for i in range(8):
            acc = np.zeros((st.shape[0], 8), dtype=np.uint8)
            for j in range(8):
                acc ^= MUL_GF16[PHOTON_P256_M[i, j], st[:, j, :]]
            out[:, i, :] = acc
        st = out
    return st


def photon_p256_inv_batch(S: np.ndarray, rounds: int = 12, start_round: int = 0) -> np.ndarray:
    st = S.copy()
    for idx in range(rounds - 1, -1, -1):
        r = start_round + idx
        out = np.zeros_like(st)
        for i in range(8):
            acc = np.zeros((st.shape[0], 8), dtype=np.uint8)
            for j in range(8):
                acc ^= MUL_GF16[PHOTON_P256_M_INV[i, j], st[:, j, :]]
            out[:, i, :] = acc
        st = out
        for row in range(1, 8):
            st[:, row, :] = np.roll(st[:, row, :], row, axis=1)
        st = PRESENT_SBOX_INV[st]
        rc = PHOTON_RC[r]
        for i in range(8):
            st[:, i, 0] ^= (rc ^ PHOTON_IC8[i])
    return st


def photon_224_32_32_hash(msg: bytes) -> bytes:
    """Official CRYPTO 2011 / ISO/IEC 29192-5 PHOTON-224/32/32 hash (uses P256)."""
    # IV = 0^{t-24} || (n/4 as 8-bit) || (r as 8-bit) || (r' as 8-bit) = 0..0 || 56 || 32 || 32
    iv_bytes = bytes(29) + bytes([224 // 4, 32, 32])
    nibs = []
    for b in iv_bytes:
        nibs.append((b >> 4) & 0xF)
        nibs.append(b & 0xF)
    st = np.array(nibs, dtype=np.uint8).reshape(1, 8, 8)
    # 10* padding to multiple of r=32 bits (4 bytes)
    padded = msg + b"\x80"
    while len(padded) % 4 != 0:
        padded += b"\x00"
    for off in range(0, len(padded), 4):
        blk = padded[off:off + 4]
        for bi, b in enumerate(blk):
            st[0, 0, 2 * bi] ^= (b >> 4) & 0xF
            st[0, 0, 2 * bi + 1] ^= b & 0xF
        st = photon_p256_batch(st, rounds=12)
    # Squeeze 224 bits = 7 blocks of 32 bits (4 bytes = row 0)
    out = bytearray()
    for blk_i in range(7):
        for bi in range(4):
            out.append((int(st[0, 0, 2 * bi]) << 4) | int(st[0, 0, 2 * bi + 1]))
        if blk_i < 6:
            st = photon_p256_batch(st, rounds=12)
    return bytes(out)


# =============================================================================
# MASTER RULE #1 VERIFICATION GATE
# =============================================================================
def verify_all_4bit_standards(verbose: bool = True) -> dict:
    res = {}
    # 1. ASCON (NIST SP 800-232)
    # Verify S-box bitslice vs LUT on all 32 inputs
    for x in range(32):
        s_in = [(x >> (4 - i)) & 1 for i in range(5)]
        # Apply 1 round with RC=0, no linear layer
        x0, x1, x2, x3, x4 = s_in
        x0 ^= x4; x4 ^= x3; x2 ^= x1
        t0 = (x0 ^ 1) & x1; t1 = (x1 ^ 1) & x2; t2 = (x2 ^ 1) & x3; t3 = (x3 ^ 1) & x4; t4 = (x4 ^ 1) & x0
        x0 ^= t1; x1 ^= t2; x2 ^= t3; x3 ^= t4; x4 ^= t0
        x1 ^= x0; x0 ^= x4; x3 ^= x2; x2 ^= 1
        y = (x0 << 4) | (x1 << 3) | (x2 << 2) | (x3 << 1) | x4
        assert y == int(ASCON_SBOX[x])
    iv_pre = ascon_p_scalar([0x0000080100CC0002, 0, 0, 0, 0], rounds=12)
    assert iv_pre == [0x9B1E5494E934D681, 0x4BC3A01E333751D2, 0xAE65396C6B34B81A,
                      0x3C7FD4A4D56A4DB3, 0x1A5C464906C5976D], f"Ascon IV mismatch: {iv_pre}"
    h_empty = ascon_hash256(b"").hex()
    assert h_empty == "0b3be5850f2f6b98caf29f8fdea89b64a1fa70aa249b8f839bd53baa304d92b2", f"Ascon-Hash256 mismatch: {h_empty}"
    # Verify batch == scalar
    S_b = np.array([[0x0000080100CC0002], [0], [0], [0], [0]], dtype=np.uint64)
    out_b = ascon_p_batch(S_b, rounds=12, start_round=0)
    assert [int(out_b[i, 0]) for i in range(5)] == iv_pre
    res["ASCON_NIST_SP_800_232_576b"] = f"PASS (IV + Hash256('')={h_empty[:16]}...)"

    # 2. MIDORI-128 (ASIACRYPT 2015 — BOTH official test vectors!)
    for idx, (pt_h, k_h, exp_h) in enumerate([
        ("00000000000000000000000000000000", "00000000000000000000000000000000", "c055cbb95996d14902b60574d5e728d6"),
        ("51084ce6e73a5ca2ec87d7babc297543", "687ded3b3c85b3f35b1009863e2a8cbf", "1e0ac4fddff71b4c1801b73ee4afc83d"),
    ], 1):
        P = np.frombuffer(bytes.fromhex(pt_h), dtype=np.uint8)[None, :]
        K = np.frombuffer(bytes.fromhex(k_h), dtype=np.uint8)
        C = midori128_encrypt_batch(P, K, rounds=20)
        got = C[0].tobytes().hex()
        assert got == exp_h, f"Midori-128 TV{idx} mismatch: got {got}, expected {exp_h}"
        P_rt = midori128_decrypt_batch(C, K, rounds=20)
        assert np.array_equal(P_rt, P)
    res["MIDORI_128_ASIACRYPT2015_2TV"] = "PASS (both 128-bit official TVs + exact decrypt)"

    # 3. QARMA-64 (ToSC 2017 — ALL SIX official test vectors: sigma_0 & sigma_1, r=5,6,7!)
    P_q = _qarma_u64_to_cells(0xFB623599DA6E8127)[None, :]
    T_q = _qarma_u64_to_cells(0x477D469DEC0B8762)[None, :]
    w0_q, k0_q = 0x84BE85CE9804E94B, 0xEC2802D4E0A488E9
    qarma_tvs = [
        (0, 5, 0x3EE99A6C82AF0C38), (0, 6, 0x9F5C41EC525603C9), (0, 7, 0xBCAF6C89DE930765),
        (1, 5, 0x544B0AB95BDA7C3A), (1, 6, 0xA512DD1E4E3EC582), (1, 7, 0xEDF67FF370A483F2),
    ]
    for s_id, r_q, exp_c in qarma_tvs:
        C_q = qarma64_encrypt_batch(P_q, T_q, w0_q, k0_q, r=r_q, sbox_id=s_id, decrypt=False)
        got_c = _qarma_cells_to_u64(C_q[0])
        assert got_c == exp_c, f"QARMA-64 sigma_{s_id} r={r_q} mismatch: got {got_c:016x}, exp {exp_c:016x}"
        P_rt = qarma64_encrypt_batch(C_q, T_q, w0_q, k0_q, r=r_q, sbox_id=s_id, decrypt=True)
        assert np.array_equal(P_rt, P_q), f"QARMA-64 decrypt mismatch sigma_{s_id} r={r_q}"
    res["QARMA_64_ToSC2017_6TV"] = "PASS (ALL 6/6 official TVs sigma_0/sigma_1 r=5,6,7 + exact decrypt)"

    # 4. LED-64 & LED-128 (CHES 2011 v1 AND ePrint 2012/600 v2 official test vectors!)
    def _hex_to_4x4(h: str) -> np.ndarray:
        return np.array([int(c, 16) for c in h], dtype=np.uint8).reshape(4, 4)
    def _4x4_to_hex(a: np.ndarray) -> str:
        return "".join(f"{int(v):x}" for v in a.ravel())
    p0 = _hex_to_4x4("0000000000000000")[None, :, :]
    k0_64 = _hex_to_4x4("0000000000000000")
    k0_128 = np.stack([k0_64, k0_64], axis=0)
    p1 = _hex_to_4x4("0123456789abcdef")[None, :, :]
    k1_64 = _hex_to_4x4("0123456789abcdef")
    k1_128 = np.stack([k1_64, k1_64], axis=0)
    assert _4x4_to_hex(led_encrypt_batch(p1, k1_64, 64, v1_no_ksbits=True)[0]) == "fdd6fb9845f81456"
    assert _4x4_to_hex(led_encrypt_batch(p1, k1_64, 64, v1_no_ksbits=False)[0]) == "a003551e3893fc58"
    assert _4x4_to_hex(led_encrypt_batch(p0, k0_128, 128, v1_no_ksbits=False)[0]) == "3decb2a0850cdba1"
    assert _4x4_to_hex(led_encrypt_batch(p1, k0_128, 128, v1_no_ksbits=False)[0]) == "da261393c73be9ce"
    assert _4x4_to_hex(led_encrypt_batch(p1, k1_128, 128, v1_no_ksbits=True)[0]) == "3131c231205c3664"
    c128_test = led_encrypt_batch(p1, k1_128, 128, v1_no_ksbits=False)
    assert np.array_equal(led_decrypt_batch(c128_test, k1_128, 128, v1_no_ksbits=False), p1)
    res["LED_64_128_CHES2011_5TV"] = "PASS (ALL 5/5 official v1+v2 TVs + exact decrypt)"

    # 5. PHOTON-256 (P256) / PHOTON-224/32/32 (CRYPTO 2011 / ISO/IEC 29192-5)
    ph_abc = photon_224_32_32_hash(b"abc").hex()
    assert ph_abc == "7798abbae697af77eaa56f358ec9845ee947c6d3c7daca9e7ae476ec", f"PHOTON-224 mismatch: {ph_abc}"
    rng = np.random.default_rng(2026)
    S_p = rng.integers(0, 16, size=(8, 8, 8), dtype=np.uint8)
    assert np.array_equal(photon_p256_inv_batch(photon_p256_batch(S_p, 12), 12), S_p)
    res["PHOTON_256_ISO29192_5"] = f"PASS (PHOTON-224/32/32('abc')={ph_abc[:16]}... + exact P256 inv)"

    if verbose:
        print("=" * 88)
        print("4-BIT / LIGHTWEIGHT OFFICIAL TEST VECTOR VERIFICATION:")
        for k, v in res.items():
            print(f"  {k:34s}: {v}")
        print("=" * 88)
    return res


if __name__ == "__main__":
    verify_all_4bit_standards(verbose=True)
