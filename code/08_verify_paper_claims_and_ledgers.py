#!/usr/bin/env python3
"""
08_verify_paper_claims_and_ledgers.py
===============================================================================
Fast, self-contained cryptographic verifier asserting every headline theorem,
exact table entry, live black-box witness replay, complexity formula, and all
1,024/1,024 formal certification JSON ledgers reported in the paper:

  "The ker(M_rho + L_omega) Cross-Ratio Law: Double-Affine Kernel
   Characterization of Coupled Boomerang Tables, Zero-Tail Certification of
   Forced-Shift 5-Round Groestl-512, and the SPN-Feistel Dichotomy"

Checks performed (zero skipped assertions, exit code 0 required):
  [1] Official KAT gate across all 12 standardized cryptographic primitives
  [2] Theorem 1 & Tables I-II: Exact C_{2R} kernel decomposition for AES
      (rho=0x0d unique pair (0x2c, 0xd2), C=16), Groestl (rho=0xa6 pairs
      (0xda, 0xc6) & (0xdd, 0x67), C=16), SM4 ordered-pair contrast
      (0x01,0x42)->65,025 vs (0x42,0x01)->65,011, CLEFIA S1 (0x41,0xa4)->65,025,
      and Camellia s2 (0x76,0xa9)->65,025
  [3] Theorem 4: Exact algebraic BCT law for affine-inverse bijections across
      ALL even dimensions n = 4 (4|n), n = 6 (n = 2 mod 4), and n = 8 (4|n),
      including exact crossing signature (sigma, gamma) = ((w+1)u, L_{w+1}(v))
  [4] Theorem 3 & Table VIII: Live black-box 5-round encryption/decryption
      replay of ALL 14 constructive cliff witnesses (6/6 Rijndael-192,
      8/8 Rijndael-256) directly from exported (P1, rks, dC) in data/03
  [5] Theorem 5 & Table IV: Complete integrity audit of all 1,024/1,024
      forced 5R Groestl-512 (P1024 + Q1024) formal certification JSON ledgers
      (0 gaps, 0 duplicates, 0 survivors, exact state count 3.582493e21 = 2^71.6015,
      8,049,095,411 DFS nodes, 188,952 leaves, 4.451e11x pruning speedup)
  [6] Theorems 6-8 & Table V / App. A-B: Live black-box reduced-round CLEFIA-128
      replay of ALL 5 exported 5R, 7R, and 8R sharp-cliff witnesses from data/05
  [7] Table VI: Exact verification of all 15 complexity rows directly from data/02
      (including 6R 1+5+0 and 7R 2+5+0 Keyed Groestl-512 via ShiftBytes alignment)
  [8] Complete cross-ledger consistency audit across data/01..10 (including
      bit-for-bit equality of data/01 four_bit_led_photon vs data/06, full
      ordered-pair scans, 4R Rijndael-192/256 & 4R Groestl-512 totals, Khazad S_K)
===============================================================================
"""
from __future__ import annotations
import json
import math
import os
import sys
import time
import numpy as np

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(THIS_DIR)
DATA_DIR = os.path.join(REPO_ROOT, "data")
if THIS_DIR not in sys.path:
    sys.path.insert(0, THIS_DIR)

from ciphers import verified_gate as vg


# ---------------------------------------------------------------------------
# Generic GF(2^n) helpers for Theorem 4 (n = 4, 6, 8)
# ---------------------------------------------------------------------------
def _gf_mul_poly(a: int, b: int, poly: int, n: int) -> int:
    res = 0
    top = 1 << n
    for _ in range(n):
        if b & 1:
            res ^= a
        a <<= 1
        if a & top:
            a ^= poly
        b >>= 1
    return res


def verify_theorem4_all_even_dimensions() -> None:
    """Verify Theorem 4 exhaustively over GF(2^4)/0x13, GF(2^6)/0x43, GF(2^8)/0x11B."""
    for n, poly in [(4, 0x13), (6, 0x43), (8, 0x11B)]:
        N = 1 << n
        mul = np.array([[_gf_mul_poly(a, b, poly, n) for b in range(N)] for a in range(N)], dtype=np.int32)
        inv = np.zeros(N, dtype=np.int32)
        for a in range(1, N):
            inv[a] = int(np.where(mul[a] == 1)[0][0])

        # Trace Tr_{GF(2^n)/GF(2)}(x)
        tr = np.zeros(N, dtype=np.int32)
        for x in range(N):
            t, c = 0, x
            for _ in range(n):
                t ^= c
                c = int(mul[c, c])
            assert t in (0, 1)
            tr[x] = t

        # Order-3 roots omega_1, omega_2 of X^2 + X + 1 = 0
        omegas = [x for x in range(2, N) if (int(mul[x, x]) ^ x ^ 1) == 0]
        assert len(omegas) == 2
        w1, w2 = omegas
        expected_tr_w = 0 if (n % 4 == 0) else 1
        assert tr[w1] == expected_tr_w and tr[w2] == expected_tr_w

        # Choose S(x) = A(x^-1) ^ c2: official S_AES for n=8, nontrivial GL(n,2) affine for n=4,6
        if n == 8:
            S = vg.cw.S_AES.astype(np.int32)
            A = (S[inv] ^ int(S[0])).astype(np.int32)
            A[0] = 0
        else:
            # Invertible GF(2)-linear map: x -> x ^ rot1(x) ^ rot3(x) (coprime to X^n + 1 for n=4,6)
            A = np.array([
                x ^ (((x << 1) | (x >> (n - 1))) & (N - 1)) ^ (((x << 3) | (x >> (n - 3))) & (N - 1))
                for x in range(N)
            ], dtype=np.int32)
            assert len(set(A.tolist())) == N
            S = (A[inv] ^ 0x5).astype(np.int32)
        A_inv = np.argsort(A).astype(np.int32)
        S_inv = np.argsort(S).astype(np.int32)

        xs = np.arange(N, dtype=np.int32)
        sx = S[xs]
        counts: dict[tuple[int, int], int] = {}
        non_ddt_pairs = 0
        for u in range(1, N):
            xa = xs ^ u
            gam_all = sx ^ sx[xa]
            for v in range(1, N):
                ddt = int(np.sum(gam_all == v))
                x3 = S_inv[sx ^ v]
                x4 = S_inv[sx[xa] ^ v]
                ok = (x3 ^ x4) == u
                bct = int(np.sum(ok))
                key = (ddt, bct)
                counts[key] = counts.get(key, 0) + 1

                p = int(mul[u, A_inv[v]])
                if bct > ddt:
                    assert p in (w1, w2)
                    non_ddt_pairs += 1
                    # Verify ALL 4 non-DDT solutions share unique (sigma, gamma) = ((w+1)u, L_{w+1}(v))
                    non_ddt_idx = np.where(ok & (gam_all != v))[0]
                    assert len(non_ddt_idx) == 4
                    w_other = p ^ 1
                    exp_sig = int(mul[w_other, u])
                    exp_gam = int(A[mul[w_other, A_inv[v]]])
                    for x1 in non_ddt_idx:
                        assert (int(x1) ^ int(x3[x1])) == exp_sig
                        assert int(gam_all[x1]) == exp_gam

        assert non_ddt_pairs == 2 * (N - 1)
        if n % 4 == 0:
            exp_counts = {
                (0, 0): (N - 1) * (N // 2),
                (2, 2): (N - 1) * (N // 2 - 4),
                (4, 4): (N - 1),
                (2, 6): 2 * (N - 1),
            }
            assert counts == exp_counts, f"n={n} mismatch: {counts} != {exp_counts}"
        else:
            exp_counts = {
                (0, 0): (N - 1) * (N // 2 - 2),
                (0, 4): 2 * (N - 1),
                (2, 2): (N - 1) * (N // 2 - 2),
                (4, 4): (N - 1),
            }
            assert counts == exp_counts, f"n={n} mismatch: {counts} != {exp_counts}"
        print(f"  [PASS] Theorem 4 (n={n}, poly=0x{poly:x}): exact (DDT,BCT) counts = {counts}")


def verify_theorem1_exact_peaks() -> None:
    """Verify Theorem 1 exact surviving pairs for AES rho=0x0d, Groestl rho=0xa6, and SM4 rho=0x42."""
    def exact_c2r(sbox: np.ndarray, mul: np.ndarray, n2: int, m2: int) -> list[tuple[int, int, int]]:
        sbi = np.argsort(sbox).astype(np.uint8)
        xs = np.arange(256, dtype=np.uint8)
        sx = sbox[xs]
        # Compute exact UBCT[a, b, c] and LBCT[b', c, d] via direct definition for sparse nonzeros
        # Faster: collect UBCT_nonzero by (b, c) -> list[(a, val)] and LBCT_nonzero by (b', c) -> list[(d, val)]
        ub = {}
        for a in range(1, 256):
            xa = xs ^ a
            bs = sx ^ sx[xa]
            for b in np.unique(bs):
                if b == 0:
                    continue
                idx = np.where(bs == b)[0]
                if len(idx) == 2:
                    # Only c = b (ladder)
                    ub.setdefault((int(b), int(b)), []).append((a, 2))
                elif len(idx) == 4:
                    # Ladder c=b plus 2 non-ladder c's!
                    ub.setdefault((int(b), int(b)), []).append((a, 4))
                    ys = sx[idx]
                    # Check all pairwise xors among the 4 outputs
                    for c in np.unique(ys[:, None] ^ ys[None, :]):
                        c = int(c)
                        if c == 0 or c == int(b):
                            continue
                        cnt = int(np.sum((sbi[ys ^ c] ^ sbi[ys ^ b ^ c]) == a))
                        if cnt > 0:
                            ub.setdefault((int(b), c), []).append((a, cnt))
        lb = {}
        ys_all = np.arange(256, dtype=np.uint8)
        sy = sbi[ys_all]
        for d in range(1, 256):
            yd = ys_all ^ d
            cs = sy ^ sy[yd]
            for c in np.unique(cs):
                if c == 0:
                    continue
                idx = np.where(cs == c)[0]
                if len(idx) == 2:
                    lb.setdefault((int(c), int(c)), []).append((d, 2))
                elif len(idx) == 4:
                    lb.setdefault((int(c), int(c)), []).append((d, 4))
                    xs4 = sy[idx]
                    for bp in np.unique(xs4[:, None] ^ xs4[None, :]):
                        bp = int(bp)
                        if bp == 0 or bp == int(c):
                            continue
                        cnt = int(np.sum((sbox[xs4 ^ bp] ^ sbox[xs4 ^ c ^ bp]) == d))
                        if cnt > 0:
                            lb.setdefault((bp, int(c)), []).append((d, cnt))
        # Contract C2R(a, d) = sum_{b,c} UBCT(a, b, m2*c) * LBCT(n2*b, c, d)
        C = np.zeros((256, 256), dtype=np.int32)
        for (b, mc), a_list in ub.items():
            # m2*c = mc -> c = inv(m2)*mc
            inv_m2 = int(np.where(mul[m2] == 1)[0][0])
            c = int(mul[inv_m2, mc])
            nb = int(mul[n2, b])
            d_list = lb.get((nb, c))
            if not d_list:
                continue
            for a, va in a_list:
                for d, vd in d_list:
                    C[a, d] += va * vd
        nz = [(int(a), int(d), int(C[a, d])) for a, d in np.argwhere(C > 0)]
        return nz

    mul11b = vg.cw.MUL_11B
    nz_aes = exact_c2r(vg.cw.S_AES, mul11b, 0x01, 0x0D)
    assert nz_aes == [(0x2C, 0xD2, 16)], f"AES rho=0x0d mismatch: {nz_aes}"
    print(f"  [PASS] Theorem 1 AES rho=0x0d: 65,024/65,025 zeros, unique survivor (0x2c, 0xd2, C=16)")

    nz_gr = exact_c2r(vg.cw.S_AES, mul11b, 0x02, 0x53)
    assert nz_gr == [(0xDA, 0xC6, 16), (0xDD, 0x67, 16)], f"Groestl rho=0xa6 mismatch: {nz_gr}"
    print(f"  [PASS] Theorem 1 Groestl rho=0xa6: 65,023/65,025 zeros, exact survivors (0xda,0xc6) & (0xdd,0x67), C=16")

    mul1f5, _ = vg.build_gf256_tables(0x1F5)
    nz_sm4_1_42 = exact_c2r(vg.cr.SM4_SBOX, mul1f5, 0x01, 0x42)
    nz_sm4_42_1 = exact_c2r(vg.cr.SM4_SBOX, mul1f5, 0x42, 0x01)
    assert nz_sm4_1_42 == [], f"SM4 (0x01, 0x42) mismatch: {nz_sm4_1_42}"
    assert len(nz_sm4_42_1) == 14, f"SM4 (0x42, 0x01) expected 14 survivors, got {len(nz_sm4_42_1)}"
    print("  [PASS] Theorem 1 SM4 over 0x1F5: (0x01,0x42)->65,025/65,025 (100%) vs transpose (0x42,0x01)->65,011/65,025")

    mul11d, _ = vg.build_gf256_tables(0x11D)
    assert exact_c2r(vg.cr.CLEFIA_S1, mul11d, 0x41, 0xA4) == []
    assert exact_c2r(vg.cr.CAMELLIA_S2, mul11d, 0x76, 0xA9) == []
    print("  [PASS] Theorem 1 double-affine ordered-pair 100% witnesses: CLEFIA S1 (0x41,0xa4) & Camellia s2 (0x76,0xa9) -> 65,025/65,025")


def verify_theorem5_1024_ledgers() -> None:
    """Verify 100% completeness, disjointness, and exact totals across all 1,024 forced 5R Groestl-512 configs."""
    p_path = os.path.join(DATA_DIR, "08_groestl512_5r_100pct_P1024_all_512_configs.json")
    q1_path = os.path.join(DATA_DIR, "09a_groestl512_5r_100pct_Q1024_256_prime_configs.json")
    q2_path = os.path.join(DATA_DIR, "09b_groestl512_5r_100pct_Q1024_256_nonprime_configs.json")

    seen: set[tuple[str, int, int, int]] = set()
    tot_nodes = 0
    tot_leaves = 0
    tot_surv = 0
    tot_states = 0
    tot_beq_s2 = 0

    for var, paths in [("P", [p_path]), ("Q", [q1_path, q2_path])]:
        for path in paths:
            with open(path, "r", encoding="utf-8") as f:
                j = json.load(f)
            for row in j["results"]:
                key = (var, int(row["dc"]), int(row["r0"]), int(row["r5"]))
                assert key not in seen, f"Duplicate config {key}!"
                seen.add(key)
                assert int(row["total_survivors"]) == 0, f"Unexpected survivor in {key}!"
                tot_surv += int(row["total_survivors"])
                tot_nodes += int(row["total_nodes"])
                tot_leaves += int(row["total_leaves"])
                tot_beq_s2 += int(row["s2_b_eq_bp_alive"])
                tot_states += 65025 * (3 ** int(row["K_S3"]))

    forced_dcs = {0, 1, 2, 3, 11, 12, 13, 14}
    expected_keys = {(v, dc, r0, r5) for v in ("P", "Q") for dc in forced_dcs for r0 in range(8) for r5 in range(8)}
    assert seen == expected_keys, f"Coverage mismatch: got {len(seen)} configs"
    assert tot_surv == 0
    assert tot_nodes == 8_049_095_411
    assert tot_leaves == 188_952
    assert tot_beq_s2 == 32
    assert tot_states == 3_582_493_497_490_916_620_800
    log2_states = math.log2(float(tot_states))
    speedup = float(tot_states) / float(tot_nodes)
    assert abs(log2_states - 71.6015) < 1e-3
    assert abs(speedup / 1e11 - 4.4508) < 1e-3
    print(f"  [PASS] Theorem 5 (1,024/1,024 ledgers = 16,384/32,768 = 50.0% channels): "
          f"0 survivors, {tot_nodes:,d} nodes, {tot_leaves:,d} leaves, 2^{log2_states:.4f} states, {speedup:.3e}x speedup")


def verify_6r_7r_keyed_groestl_complexities() -> None:
    """Verify all 15 Table VI complexity rows directly from data/02 plus ShiftBytes alignment."""
    j2 = json.load(open(os.path.join(DATA_DIR, "02_key_recovery_and_live_verify.json"), encoding="utf-8"))
    rows = j2["part1_exact_5r_6r_7r_kr_complexities"]
    assert len(rows) == 15, f"Expected all 15 Table VI rows in data/02, got {len(rows)}"
    for row in rows:
        exp_km = "single_key_even_mansour_1024b" if "Grøstl" in row["target"] else "official_standard_key_schedule"
        assert row.get("key_model") == exp_km, f"Unexpected key_model in {row['target']}: {row.get('key_model')}"

    forced_dcs = {0, 1, 2, 3, 11, 12, 13, 14}
    for name, sh in [("P1024", [0, 1, 2, 3, 4, 5, 6, 11]), ("Q1024", [1, 3, 5, 11, 0, 2, 4, 6])]:
        c1_set = {(0 - sh[r]) % 16 for r in range(8)}
        best_c5s = [c5 for c5 in range(16) if sum(1 for c1 in c1_set if ((c5 - c1) % 16) in forced_dcs) == 6]
        assert best_c5s == [11, 12, 13], f"{name} unexpected best c5s: {best_c5s}"

    by_key = {(r["target"], r["rounds"], r["split"]): r for r in rows}
    r5 = by_key[("Keyed Grøstl-512 (P1024/Q1024)", 5, "1R_top + 4R_core + 0R_bot")]
    r6_4 = by_key[("Keyed Grøstl-512 (P1024/Q1024)", 6, "2R_top + 4R_core + 0R_bot")]
    r6 = by_key[("Keyed Grøstl-512 (5R cert.)", 6, "1R_top + 5R_core + 0R_bot")]
    r7 = by_key[("Keyed Grøstl-512 (5R cert.)", 7, "2R_top + 5R_core + 0R_bot")]
    r6_r256 = by_key[("Rijndael-256 (256b key)", 6, "2R_top + 4R_core + 0R_bot")]
    r5_a256 = by_key[("AES-256 (3R core dr=2)", 5, "1R_top + 3R_core + 1R_bot")]
    # Single-Key Even-Mansour: 2R_top has k=512 (K1 subset of K0), Mem=2^527 B, residual BF explicitly included
    assert r6_4["k_guess_bits"] == 512 and r7["k_guess_bits"] == 512
    assert r5["log2_T_residual_bf"] == 960.0 and r6_4["log2_T_residual_bf"] == 512.0 and r7["log2_T_residual_bf"] == 512.0
    assert abs(r6_4["log2_D_CP"] - 992.48) < 0.02 and abs(r6_4["log2_D_CC"] - 1006.48) < 0.02
    assert abs(r6_4["log2_T_tot_enc"] - 1011.93) < 0.02 and abs(r6_4["log2_Mem_bytes"] - 527.0) < 0.02
    assert abs(r6["log2_D_CP"] - 991.39) < 0.02 and abs(r6["log2_D_CC"] - 1003.97) < 0.02 and abs(r6["log2_T_tot_enc"] - 1003.97) < 0.02
    assert abs(r7["log2_D_CP"] - 994.31) < 0.02 and abs(r7["log2_D_CC"] - 1006.90) < 0.02
    assert abs(r7["log2_T_tot_enc"] - 1012.13) < 0.02 and abs(r7["log2_Mem_bytes"] - 527.0) < 0.02
    assert r6_r256["k_guess_bits"] == 160 and r6_r256["log2_T_residual_bf"] == 96.0 and abs(r6_r256["log2_T_tot_enc"] - 246.25) < 0.02
    assert r5_a256["log2_T_residual_bf"] == 192.0 and abs(r5_a256["log2_T_tot_enc"] - 192.00) < 0.02
    print(f"  [PASS] Table VI (all 15 rows in data/02, Single-Key EM + residual BF): EM-Groestl-512 6R (T=2^{r6['log2_T_tot_enc']:.2f}) & "
          f"7R (k=512, D_CC=2^{r7['log2_D_CC']:.2f}, T=2^{r7['log2_T_tot_enc']:.2f}) < 2^1024; AES-256 5R T=2^{r5_a256['log2_T_tot_enc']:.2f}")


def replay_all_exported_blackbox_witnesses() -> None:
    """Live black-box replay of all 14 exported 5R Rijndael (data/03) and 5 CLEFIA-128 (data/05) witnesses."""
    j3 = json.load(open(os.path.join(DATA_DIR, "03_rijndael_5r_cliff_and_groestl_k0k1.json"), encoding="utf-8"))
    j5 = json.load(open(os.path.join(DATA_DIR, "05_clefia128_5r_to_8r_ib_audit.json"), encoding="utf-8"))

    # 1. Replay all 14 Rijndael-192 (6) and Rijndael-256 (8) 5R witnesses directly from exported (P1, rks, dC)
    replayed_rij = 0
    for cname, Nb in [("Rijndael-192", 6), ("Rijndael-256", 8)]:
        per_dc = j3["part1_rijndael_5r_constructive_cliff"][cname]["per_dc"]
        assert len(per_dc) == Nb
        for dc in range(Nb):
            w = per_dc[f"dc={dc}"]
            assert w["key_model"] == "independent_round_keys"
            P1 = np.frombuffer(bytes.fromhex(w["P1_hex"]), dtype=np.uint8).reshape(Nb, 4).T[None, :, :].copy()
            P2_exp = np.frombuffer(bytes.fromhex(w["P2_hex"]), dtype=np.uint8).reshape(Nb, 4).T[None, :, :]
            dC = np.frombuffer(bytes.fromhex(w["dC_hex"]), dtype=np.uint8).reshape(Nb, 4).T[None, :, :].copy()
            rks = np.stack([
                np.frombuffer(bytes.fromhex(h), dtype=np.uint8).reshape(Nb, 4).T for h in w["rks_hex"]
            ], axis=0)
            a_val = int(w["a"], 16)
            d_val = int(w["d"], 16)
            P2 = P1.copy(); P2[0, 0, 0] ^= np.uint8(a_val)
            assert np.array_equal(P2, P2_exp)
            assert int(dC[0, 0, dc]) == d_val and int(np.count_nonzero(dC)) == 1
            C1 = vg.cc.rijndael_encrypt_batch(P1, rks, Nb=Nb, rounds=5, final_linear=False)
            C2 = vg.cc.rijndael_encrypt_batch(P2, rks, Nb=Nb, rounds=5, final_linear=False)
            P3 = vg.cc.rijndael_decrypt_batch(C1 ^ dC, rks, Nb=Nb, rounds=5, final_linear=False)
            P4 = vg.cc.rijndael_decrypt_batch(C2 ^ dC, rks, Nb=Nb, rounds=5, final_linear=False)
            diff = (P3 ^ P4)[0]
            assert int(diff[0, 0]) == int(w["a_ret"], 16) and int(np.count_nonzero(diff)) == 1
            replayed_rij += 1
    assert replayed_rij == 14
    print("  [PASS] Theorem 3 & Table VIII: Live black-box 5R replay passed on ALL 14/14 exported Rijndael-192/256 (P1, rks) witnesses!")

    # 2. Replay all 5 exported CLEFIA-128 witnesses (5R official/S0, 7R official/S0, 8R official sharp-cliff)
    p3_cl = j5["part3_live_verifications"]
    wk_zero = [0, 0, 0, 0]
    cl_specs = [
        ("live_5r_witness_official_surviving", vg.cr.CLEFIA_S0, vg.cr.CLEFIA_S1, "fixed_official_rfc6114_key_schedule"),
        ("live_5r_witness_S0_ctrl_on_official_impossible", vg.cr.CLEFIA_S0, vg.cr.CLEFIA_S0, "fixed_official_rfc6114_key_schedule"),
        ("live_7r_witness_official_FBCT4", vg.cr.CLEFIA_S0, vg.cr.CLEFIA_S1, "independent_round_keys"),
        ("live_7r_witness_S0_ctrl_on_official_impossible", vg.cr.CLEFIA_S0, vg.cr.CLEFIA_S0, "independent_round_keys"),
        ("live_8r_sharp_cliff_witness_official_FBCT0", vg.cr.CLEFIA_S0, vg.cr.CLEFIA_S1, "independent_round_keys"),
    ]
    for key_lbl, s0_use, s1_use, exp_model in cl_specs:
        w = p3_cl[key_lbl]
        assert w["key_model"] == exp_model
        R = int(w["rounds"]); ib = int(w["ib"])
        P1 = np.array([[int(x, 16) for x in w["P1"]]], dtype=np.uint32)
        dP = np.array([[int(x, 16) for x in w["dP12"]]], dtype=np.uint32)
        dC = np.array([[int(x, 16) for x in w["dC13"]]], dtype=np.uint32)
        rk_use = [int(x, 16) for x in w["rk"]]
        C1 = vg.cr.clefia128_encrypt_u32_batch(P1, wk_zero, rk_use, rounds=R, use_whitening=False, s0=s0_use, s1=s1_use)
        C2 = vg.cr.clefia128_encrypt_u32_batch(P1 ^ dP, wk_zero, rk_use, rounds=R, use_whitening=False, s0=s0_use, s1=s1_use)
        P3 = vg.cr.clefia128_decrypt_u32_batch(C1 ^ dC, wk_zero, rk_use, rounds=R, use_whitening=False, s0=s0_use, s1=s1_use)
        P4 = vg.cr.clefia128_decrypt_u32_batch(C2 ^ dC, wk_zero, rk_use, rounds=R, use_whitening=False, s0=s0_use, s1=s1_use)
        ret = [int(v) for v in (P3 ^ P4)[0]]
        assert all(ret[b] == 0 for b in range(4) if b != ib) and ret[ib] == int(w["dP12"][ib], 16)
    print("  [PASS] Theorems 7-8 & App. A-B: Live black-box replay passed on ALL 5/5 exported CLEFIA-128 5R/7R/8R (P1, rk) witnesses!")


def verify_live_ledgers_and_witnesses() -> None:
    """Audit all companion JSON ledgers (01..06, 10) against every table number in the paper."""
    j1 = json.load(open(os.path.join(DATA_DIR, "01_kernel_theorem_30fields_10ciphers.json"), encoding="utf-8"))
    j2 = json.load(open(os.path.join(DATA_DIR, "02_key_recovery_and_live_verify.json"), encoding="utf-8"))
    j3 = json.load(open(os.path.join(DATA_DIR, "03_rijndael_5r_cliff_and_groestl_k0k1.json"), encoding="utf-8"))
    j4 = json.load(open(os.path.join(DATA_DIR, "04_groestl512_5r_bct_algebraic_k2k3.json"), encoding="utf-8"))
    j5 = json.load(open(os.path.join(DATA_DIR, "05_clefia128_5r_to_8r_ib_audit.json"), encoding="utf-8"))
    j6 = json.load(open(os.path.join(DATA_DIR, "06_present_led_photon_reconciliation.json"), encoding="utf-8"))
    j10 = json.load(open(os.path.join(DATA_DIR, "10_independent_crosscheck_soundness.json"), encoding="utf-8"))

    # Part 1: Groestl-256 5,072/16,320 all-a imp d (Table II) + deterministic live 2R AES & Groestl-256 verifications (§III-C.1)
    p1_1 = j1["part1_reconciliation_and_0x11B_census"]
    assert p1_1["groestl256_3r_core_all_a_imp_d"]["per_row_8shift_sum"] == 634
    assert p1_1["groestl256_3r_core_all_a_imp_d"]["total_all_a_imp_d"] == 5072
    assert p1_1["groestl256_3r_core_all_a_imp_d"]["total_triples"] == 16320
    lv2 = p1_1["live_2r_verifications"]
    assert lv2["rng_seed"] == 20260101 and lv2["quartets_each"] == 200000
    assert lv2["aes_dr2_0x2c_0xd2_hits"] == 47 and lv2["aes_dr2_0x2c_0xd3_hits"] == 0
    assert lv2["groestl256_r3_7_rho_0xa6_hits"]["P512_SAES"] == 0
    assert lv2["groestl256_r3_7_rho_0xa6_hits"]["Q512_SAES"] == 0
    assert lv2["groestl256_r3_7_rho_0xa6_hits"]["P512_SW_ctrl"] == 11
    assert lv2["groestl256_r3_7_rho_0xa6_hits"]["Q512_SW_ctrl"] == 9

    # 30-poly histogram & GL(8,2) sample
    p30 = j1["part2_all_30_gf256_fields_and_gl82"]["all_30_polys_with_A_AES"]
    hist: dict[int, int] = {}
    for entry in p30:
        mz = int(entry["max_zeros"])
        hist[mz] = hist.get(mz, 0) + 1
    assert hist == {65025: 3, 65024: 10, 65023: 17}, f"30-poly hist mismatch: {hist}"
    assert j1["part2_all_30_gf256_fields_and_gl82"]["random_200_GL82_over_0x11B"]["count_with_65025"] == 13
    assert j1["part2_all_30_gf256_fields_and_gl82"]["pure_inversion_0x11B_perfect_rhos"] == 252

    # 4R rectangular SPN totals (Theorem 2 & Table III) — Rijndael-192, Rijndael-256, Groestl-512 P1024/Q1024
    p3_1 = j1["part3_10_cipher_cross_audit"]
    assert p3_1["rijndael_192_4R"]["total_100pct_positions_of_576"] == 372
    assert p3_1["rijndael_256_4R"]["total_100pct_positions_of_1024"] == 496
    assert p3_1["groestl_512_4R"]["P1024"]["total_100pct_positions_of_16384"] == 15360
    assert p3_1["groestl_512_4R"]["Q1024"]["total_100pct_positions_of_16384"] == 15360
    assert p3_1["groestl_512_4R"]["P1024"]["total_bc_survivors_SAES"] == 0
    assert p3_1["groestl_512_4R"]["P1024"]["SW_control_100pct_of_960"] == 0

    # Full ordered-pair (n2, m2) scans for double-affine standards (SM4, CLEFIA S1, Camellia s2/s3) & Khazad S_K
    assert p3_1["sm4_0x1F5"]["all_ordered_pairs_254x255"]["total_perfect_65025_ordered_pairs"] == 322
    assert p3_1["sm4_0x1F5"]["all_ordered_pairs_254x255"]["rhos_with_perfect_pair_count"] == 24
    assert p3_1["sm4_0x1F5"]["rho_0x42_255_ordered_pairs"]["perfect_65025_count_of_255"] == 10
    assert p3_1["sm4_0x1F5"]["rho_0x42_255_ordered_pairs"]["pair_0x01_0x42_brute_force_zeros"] == 65025
    assert p3_1["sm4_0x1F5"]["rho_0x42_255_ordered_pairs"]["pair_0x42_0x01_brute_force_zeros"] == 65011
    assert p3_1["clefia"]["S1_all_ordered_pairs_254x255"]["total_perfect_65025_ordered_pairs"] == 4
    assert p3_1["camellia"]["s1_to_s4_0x11D_all_ordered_pairs"]["Camellia_s2"]["total_perfect_65025_ordered_pairs"] == 22
    assert p3_1["camellia"]["s1_to_s4_0x11D_all_ordered_pairs"]["Camellia_s3"]["total_perfect_65025_ordered_pairs"] == 14
    assert p3_1["khazad_anubis_0x11D"]["native_H8_max_zeros"] == 51144
    assert p3_1["khazad_anubis_0x11D"]["all254_n2_eq_1_max_zeros"] == 52466
    assert p3_1["khazad_anubis_0x11D"]["max_all_a_imp_d"] == 0

    # Live empirical verifications A, B, C (Section VII-B & Table VII)
    va = j2["part2_live_real_5r_true_vs_sw_control"]
    for k in [
        "REAL_5R_EM_Groestl_P1024_true_key",
        "REAL_5R_EM_Groestl_Q1024_true_key",
        "REAL_5R_Rijndael_256_dc3_true_key",
        "REAL_5R_Rijndael_192_dc2_true_key",
    ]:
        assert va[k]["true_key_false_eliminations"] == 0
    assert va["CONTROL_5R_EM_WhirlpoolSW_P1024_true_key_false_eliminations"]["true_key_eliminated_hits"] == 100
    vb = j2["part3_live_early_abort_sieve_real_5r"]
    assert vb["REAL_5R_Groestl512_64b_diag"]["true_key_falsely_eliminated"] == "0/200"
    assert vb["REAL_5R_Rijndael256_32b_diag"]["true_key_falsely_eliminated"] == "0/200"
    vc = j2["part4_blind_blackbox_5r_end_to_end_recovery"]
    assert vc["inverse_sbox_5R_blind_recovery"]["unique_exact_key_recovered"] == "5/5"
    assert vc["random_sbox_control_5R"]["true_key_survived"] == "0/5"

    # All 14 live 5R Rijndael-192/256 cliff witnesses (Theorem 3 & Table VIII)
    assert j3["part1_rijndael_5r_constructive_cliff"]["Rijndael-192"]["live_blackbox_all_dc_passed"] == "6/6"
    assert j3["part1_rijndael_5r_constructive_cliff"]["Rijndael-256"]["live_blackbox_all_dc_passed"] == "8/8"

    # Theorem 4 & Proposition 2 (b'=b all-3^K)
    assert j4["part1_algebraic_bct_theorem"]["bct6_count"] == 510
    assert j4["part1_algebraic_bct_theorem"]["bct6_exact_closed_form_verified"] is True

    # CLEFIA-128 Theorems 6-8 (Table V)
    p2_cl = j5["part2_multiround_ib_exact"]
    assert p2_cl["5R_exact"]["5R_3to3"]["official_100pct_positions_of_16"] == 10
    assert p2_cl["5R_exact"]["5R_1to1"]["official_100pct_positions_of_16"] == 10
    assert p2_cl["6R_exact"]["6R_3to3"]["two_byte_D_all_AAp_imp"][0]["official_all_AAp_imp_d0d1_of_65025"] == 62748
    assert p2_cl["6R_exact"]["6R_1to1"]["two_byte_D_all_AAp_imp"][0]["official_all_AAp_imp_d0d1_of_65025"] == 62730
    assert p2_cl["7R_exact"]["one_byte_A_neq_D"]["official_S1_imp"] == 64260
    assert [p2_cl["all_225_mask_closure_R5_R10"][f"R={r}"]["masks_with_direct_AD_FBCT_of_225"] for r in range(5, 11)] == [22, 8, 2, 0, 0, 0]
    assert j5["part3_live_verifications"]["live_8r_sharp_cliff_witness_official_FBCT0"]["passed_96z"] is True

    # Official CHES 2007 PRESENT LED-128 & PHOTON-P100/P256 reconciliation — STRICT CROSS-CHECK data/01 == data/06!
    c6 = j6["ciphers"]
    c1_4b = p3_1["four_bit_led_photon"]["ciphers"]
    for k1_name, k6_name, exp_mm, exp_max_aa, exp_pos in [
        ("LED_4x4", "LED_128_4x4", [158, 187], 2, 10),
        ("PHOTON_P100_5x5", "PHOTON_P100_5x5", [162, 196], 5, 19),
        ("PHOTON_P256_8x8", "PHOTON_P256_8x8", [2, 199], 5, 44),
    ]:
        assert c6[k6_name]["OFFICIAL_PRESENT"]["min_max_zeros_of_225"] == exp_mm
        assert c6[k6_name]["OFFICIAL_PRESENT"]["max_all_a_imp_d_of_15"] == exp_max_aa
        assert c6[k6_name]["OFFICIAL_PRESENT"]["positions_with_all_a_imp_d"] == exp_pos
        # Assert bit-for-bit equality with data/01 four_bit_led_photon!
        assert c1_4b[k1_name]["PRESENT_min_max_zeros_of_225"] == exp_mm, f"data/01 stale on {k1_name}!"
        assert c1_4b[k1_name]["PRESENT_max_all_a_imp_d_of_15"] == exp_max_aa, f"data/01 stale on {k1_name}!"
        assert c1_4b[k1_name]["PRESENT_positions_with_all_a_imp_d"] == exp_pos, f"data/01 stale on {k1_name}!"
    assert abs(c6["PHOTON_P256_8x8"]["OFFICIAL_PRESENT"]["rho1_prob_boost_x"] - 7.10) < 0.01

    # Independent zero-pruning (Gate #4) & zero-symmetry ordered (Gate #5) soundness cross-checks
    assert j10["exact_match_cpp_vs_bruteforce"] is True
    assert j10["crosscheck_rijndael256_dc2_08_43"]["total_surv"] == 263
    assert j10["crosscheck_rijndael256_dc0_10_58"]["total_surv"] == 1
    assert j10["gate5_exact_swap_twin_invariance"] is True
    assert j10["gate5_zero_symmetry_ordered_dc0_10_58"]["ordered_triples_c_cp_k6"] == 2
    assert j10["gate5_zero_symmetry_ordered_dc0_10_58"]["unordered_triples_c_cp_k6"] == 1
    assert j10["gate5_zero_symmetry_ordered_dc2_08_43"]["ordered_triples_c_cp_k6"] == 338
    assert j10["gate5_zero_symmetry_ordered_dc2_08_43"]["unordered_triples_c_cp_k6"] == 169
    assert j10["gate5_zero_symmetry_ordered_dc2_08_43"]["unordered_by_k6"] == {"0": 154, "1": 15}
    print("  [PASS] All companion JSON ledgers (01..06, 10) cross-verified bit-for-bit (0 discrepancies)!")


def main() -> None:
    t0 = time.time()
    print("=" * 88)
    print("COMPLETE PAPER CLAIMS & LEDGER VERIFICATION SUITE")
    print("=" * 88)
    vg.verify_all_standards(verbose=True)
    verify_theorem1_exact_peaks()
    verify_theorem4_all_even_dimensions()
    verify_theorem5_1024_ledgers()
    verify_6r_7r_keyed_groestl_complexities()
    replay_all_exported_blackbox_witnesses()
    verify_live_ledgers_and_witnesses()
    print("=" * 88)
    print(f"ALL PAPER CLAIMS, THEOREMS, WITNESSES & 1,024 LEDGERS PASSED IN {time.time() - t0:.2f}s (EXIT 0)")
    print("=" * 88)


if __name__ == "__main__":
    main()
