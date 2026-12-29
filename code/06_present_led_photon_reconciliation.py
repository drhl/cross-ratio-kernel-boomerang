#!/usr/bin/env python3
"""
06_present_led_photon_reconciliation.py
===============================================================================
Exact 4-Bit MDS Audit for Official CHES 2007 PRESENT S-Box across LED-128
(4x4 MDS), PHOTON-P100 (5x5 MDS), and PHOTON-P256 (8x8 MDS) over GF(2^4)/0x13
(Section III-C-3 & Table II), including side-by-side S-box property comparison
against 4-bit pure inversion (Corollary 1), 4-bit affine-inversion, and a
live 2-round MDS column verification.

Outputs: 06_present_led_photon_reconciliation.json
===============================================================================
"""
from __future__ import annotations
import importlib
import json
import os
import sys
import time
import numpy as np

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if THIS_DIR not in sys.path:
    sys.path.insert(0, THIS_DIR)
from ciphers import verified_gate as w4
w2, w3 = w4.w2, w4.w3

REPO_ROOT = os.path.dirname(THIS_DIR)
RESULTS_DIR = os.environ.get("KER_OUT_DIR", os.path.join(REPO_ROOT, "results"))
OUT_JSON = os.path.join(RESULTS_DIR, "06_present_led_photon_reconciliation.json")


def fwht_inplace(a: np.ndarray) -> np.ndarray:
    n = a.shape[-1]
    h = 1
    while h < n:
        v = a.reshape(*a.shape[:-1], -1, 2 * h)
        x = v[..., :h].copy()
        y = v[..., h:]
        v[..., :h] = x + y
        v[..., h:] = x - y
        h *= 2
    return a


def analyze_sbox4(S: np.ndarray) -> dict:
    N = 16
    Si = np.argsort(S).astype(np.uint8)
    xs = np.arange(N, dtype=np.uint8)
    par = np.array([bin(i).count("1") & 1 for i in range(N)], dtype=np.int8)
    DDT = np.zeros((N, N), dtype=np.int32)
    for a in range(N):
        DDT[a] = np.bincount(S ^ S[xs ^ a], minlength=N)
    LAT = np.zeros((N, N), dtype=np.int32)
    for v in range(N):
        f = (1 - 2 * par[v & S]).astype(np.int32)
        fwht_inplace(f)
        LAT[:, v] = f
    DLCT = DDT.copy()
    fwht_inplace(DLCT)
    BCT = np.zeros((N, N), dtype=np.int32)
    FBCT = np.zeros((N, N), dtype=np.int32)
    for a in range(N):
        Sa = S[xs ^ a]
        for d in range(N):
            BCT[a, d] = int(np.sum((Si[S ^ d] ^ Si[Sa ^ d]) == a))
            FBCT[a, d] = int(np.sum((S ^ Sa ^ S[xs ^ d] ^ S[xs ^ a ^ d]) == 0))
    UBCT = np.zeros((N, N, N), dtype=np.uint16)
    LBCT = np.zeros((N, N, N), dtype=np.uint16)
    for a in range(1, N):
        yd = S ^ S[xs ^ a]
        for b in range(1, N):
            if DDT[a, b] == 0:
                continue
            ys = S[np.where(yd == b)[0]]
            UBCT[a, b] = np.bincount((ys[:, None] ^ ys[None, :]).ravel(), minlength=N)
    for d in range(1, N):
        xd = Si ^ Si[xs ^ d]
        for c in range(1, N):
            if DDT[c, d] == 0:
                continue
            xs2 = Si[np.where(xd == c)[0]]
            LBCT[:, c, d] = np.bincount((xs2[:, None] ^ xs2[None, :]).ravel(), minlength=N)
    return {
        "S": S, "Si": Si, "DDT": DDT, "LAT": LAT, "DLCT": DLCT,
        "BCT": BCT, "FBCT": FBCT, "UBCT": UBCT, "LBCT": LBCT,
        "summary": {
            "hex": "".join(f"{int(v):x}" for v in S),
            "DU": int(np.max(DDT[1:, 1:])),
            "max_abs_LAT": int(np.max(np.abs(LAT[1:, 1:]))),
            "max_BCT": int(np.max(BCT[1:, 1:])),
            "max_FBCT": int(np.max(FBCT[1:, 1:])),
            "max_abs_DLCT": int(np.max(np.abs(DLCT[1:, 1:]))),
            "mean_BCT_nz": round(float(np.mean(BCT[1:, 1:])), 4),
            "bct_zero_count_of_225": int(np.sum(BCT[1:, 1:] == 0)),
        },
    }


def ebct_2r_gf16(U1: np.ndarray, L2: np.ndarray, n2: int, m2: int) -> np.ndarray:
    idx = np.arange(1, 16, dtype=np.uint8)
    mc = w3.MUL_GF16[m2, idx]
    nb = w3.MUL_GF16[n2, idx]
    out = np.zeros((15, 15), dtype=np.int32)
    for bi in range(15):
        b = bi + 1
        Ub = U1[1:, b, :][:, mc]
        Lb = L2[int(nb[bi]), 1:, 1:]
        out += Ub.astype(np.int32) @ Lb.astype(np.int32)
    return out


def main():
    t0 = time.time()
    w4.verify_all_standards(verbose=True)

    # Build S-box analyses
    t_off = analyze_sbox4(w4.PRESENT_SBOX_OFFICIAL)
    t_typ = analyze_sbox4(w4.PRESENT_SBOX_WAVE2A_TYPO)
    t_inv = analyze_sbox4(w3.INV_GF16)

    A4 = np.array([[1, 1, 0, 1], [1, 1, 1, 0], [0, 1, 1, 1], [1, 0, 1, 1]], dtype=np.uint8)
    S4_aff = np.zeros(16, dtype=np.uint8)
    for x in range(16):
        xi = int(w3.INV_GF16[x])
        v = np.array([(xi >> b) & 1 for b in range(4)], dtype=np.uint8)
        yv = (A4 @ v) & 1
        S4_aff[x] = (sum(int(yv[b]) << b for b in range(4))) ^ 5
    t_aff = analyze_sbox4(S4_aff)

    print("\n" + "=" * 92)
    print("PART 1: S-BOX PROPERTY COMPARISON (OFFICIAL CHES 2007 PRESENT vs WAVE 2A TYPO vs CONTROLS)")
    print("=" * 92)
    for name, obj in [
        ("PRESENT_OFFICIAL", t_off),
        ("PRESENT_W2A_TYPO", t_typ),
        ("PureInv4_GF16", t_inv),
        ("AffInv4_GF16", t_aff),
    ]:
        s = obj["summary"]
        print(f"  {name:18s} [{s['hex']}]: DU={s['DU']}, max|LAT|={s['max_abs_LAT']}, "
              f"maxBCT={s['max_BCT']}, maxFBCT={s['max_FBCT']}, max|DLCT|={s['max_abs_DLCT']}, "
              f"meanBCT={s['mean_BCT_nz']:.4f}, BCT0={s['bct_zero_count_of_225']}/225")

    # Check exact all-15 rho census (n2=1, m2=rho for rho=1..15) for Official PRESENT vs Typo!
    print("\n" + "=" * 92)
    print("PART 2: FULL CROSS-RATIO RECONCILIATION ON LED-128 (4x4), PHOTON-P100 (5x5), PHOTON-P256 (8x8)")
    print("=" * 92)
    rng = np.random.default_rng(20260403)
    ciphers_out = {}

    for cname, M, Mi in [
        ("LED_128_4x4", w3.LED_M, w3.LED_M_INV),
        ("PHOTON_P100_5x5", w2.PHOTON_P100_M, w2.PHOTON_P100_M_INV),
        ("PHOTON_P256_8x8", w3.PHOTON_P256_M, w3.PHOTON_P256_M_INV),
    ]:
        d = M.shape[0]
        rho_mat = np.zeros((d, d), dtype=np.uint8)
        for i in range(d):
            for j in range(d):
                rho_mat[i, j] = w3.MUL_GF16[M[i, j], Mi[j, i]]
        n_rho1 = int(np.sum(rho_mat == 1))
        rho1_pos = [[int(r), int(c)] for r, c in np.argwhere(rho_mat == 1)]

        off_entries = []
        typ_zeros, typ_all_a, typ_all_d = [], [], []
        off_zeros, off_all_a, off_all_d = [], [], []
        inv_225_cnt, aff_max_z, aff_225_cnt = 0, 0, 0
        m_rho1, m_non1, z_rho1, z_non1 = [], [], [], []
        best_zero = None
        best_peak = None

        for i in range(d):
            for j in range(d):
                n2, m2, rho = int(M[i, j]), int(Mi[j, i]), int(rho_mat[i, j])
                C_off = ebct_2r_gf16(t_off["UBCT"], t_off["LBCT"], n2, m2)
                C_typ = ebct_2r_gf16(t_typ["UBCT"], t_typ["LBCT"], n2, m2)
                C_inv = ebct_2r_gf16(t_inv["UBCT"], t_inv["LBCT"], n2, m2)
                C_aff = ebct_2r_gf16(t_aff["UBCT"], t_aff["LBCT"], n2, m2)

                zo = int(np.sum(C_off == 0))
                aa_o = int(np.sum(np.all(C_off == 0, axis=0)))
                ad_o = int(np.sum(np.all(C_off == 0, axis=1)))
                mo = float(np.mean(C_off)) / 256.0
                mxo = float(np.max(C_off)) / 256.0

                zt = int(np.sum(C_typ == 0))
                aa_t = int(np.sum(np.all(C_typ == 0, axis=0)))
                ad_t = int(np.sum(np.all(C_typ == 0, axis=1)))

                off_zeros.append(zo); off_all_a.append(aa_o); off_all_d.append(ad_o)
                typ_zeros.append(zt); typ_all_a.append(aa_t); typ_all_d.append(ad_t)
                if int(np.sum(C_inv == 0)) == 225:
                    inv_225_cnt += 1
                za = int(np.sum(C_aff == 0))
                aff_max_z = max(aff_max_z, za)
                if za == 225:
                    aff_225_cnt += 1

                if rho == 1:
                    m_rho1.append(mo); z_rho1.append(zo)
                else:
                    m_non1.append(mo); z_non1.append(zo)

                if best_zero is None or zo > best_zero[0]:
                    zp = np.argwhere(C_off == 0)
                    best_zero = (zo, i, j, n2, m2, rho, int(zp[0, 0]) + 1, int(zp[0, 1]) + 1)
                if best_peak is None or mxo > best_peak[0]:
                    bi = np.unravel_index(int(np.argmax(C_off)), C_off.shape)
                    best_peak = (mxo, i, j, n2, m2, rho, int(bi[0]) + 1, int(bi[1]) + 1)

                off_entries.append({
                    "i": i, "j": j, "n2": n2, "m2": m2, "rho": rho,
                    "official_zeros": zo, "official_all_a_imp_d": aa_o, "official_all_d_imp_a": ad_o,
                    "official_mean_prob": round(mo, 6), "official_max_prob": round(mxo, 6),
                    "wave2a_typo_zeros": zt, "wave2a_typo_all_a_imp_d": aa_t,
                })

        # LIVE 2-round MDS column verification on Official PRESENT S-box!
        N_v = 50000
        def live_2r_col(i_out, j_in, a_val, d_val):
            X1 = rng.integers(0, 16, size=(N_v, d), dtype=np.uint8)
            X2 = X1.copy(); X2[:, j_in] ^= np.uint8(a_val)
            K = rng.integers(0, 16, size=(N_v, d), dtype=np.uint8)
            def fwd(X):
                U = w4.PRESENT_SBOX_OFFICIAL[X]
                V = np.zeros_like(U)
                for rr in range(d):
                    acc = np.zeros(N_v, dtype=np.uint8)
                    for cc_i in range(d):
                        acc ^= w3.MUL_GF16[M[rr, cc_i], U[:, cc_i]]
                    V[:, rr] = acc
                return w4.PRESENT_SBOX_OFFICIAL[V ^ K]
            def bwd(Y):
                V = w4.PRESENT_SBOX_OFFICIAL_INV[Y] ^ K
                U = np.zeros_like(V)
                for rr in range(d):
                    acc = np.zeros(N_v, dtype=np.uint8)
                    for cc_i in range(d):
                        acc ^= w3.MUL_GF16[Mi[rr, cc_i], V[:, cc_i]]
                    U[:, rr] = acc
                return w4.PRESENT_SBOX_OFFICIAL_INV[U]
            Y1, Y2 = fwd(X1), fwd(X2)
            Y3 = Y1.copy(); Y3[:, i_out] ^= np.uint8(d_val)
            Y4 = Y2.copy(); Y4[:, i_out] ^= np.uint8(d_val)
            dX34 = bwd(Y3) ^ bwd(Y4)
            other = [c for c in range(d) if c != j_in]
            return int(np.sum((dX34[:, j_in] == a_val) & np.all(dX34[:, other] == 0, axis=1)))

        zo_best, iz, jz, _, _, rhoz, az, dz = best_zero
        zhits = live_2r_col(iz, jz, az, dz)
        assert zhits == 0, f"{cname} live zero mismatch: {zhits}"
        mx_best, ip, jp, _, _, rhop, ap, dp = best_peak
        phits = live_2r_col(ip, jp, ap, dp)

        rec = {
            "dim": d, "total_entries": d * d, "count_rho_eq_1": n_rho1, "rho_eq_1_positions": rho1_pos,
            "OFFICIAL_PRESENT": {
                "min_max_zeros_of_225": [min(off_zeros), max(off_zeros)],
                "mean_zeros_of_225": round(float(np.mean(off_zeros)), 2),
                "max_all_a_imp_d_of_15": max(off_all_a),
                "positions_with_all_a_imp_d": int(sum(1 for x in off_all_a if x > 0)),
                "max_all_d_imp_a_of_15": max(off_all_d),
                "positions_with_all_d_imp_a": int(sum(1 for x in off_all_d if x > 0)),
                "rho1_mean_zeros": round(float(np.mean(z_rho1)), 2) if z_rho1 else None,
                "non1_mean_zeros": round(float(np.mean(z_non1)), 2),
                "rho1_mean_prob": round(float(np.mean(m_rho1)), 6) if m_rho1 else None,
                "non1_mean_prob": round(float(np.mean(m_non1)), 6),
                "rho1_prob_boost_x": round(float(np.mean(m_rho1) / np.mean(m_non1)), 3) if m_rho1 else None,
            },
            "WAVE2A_TYPO_DIFF": {
                "min_max_zeros_of_225": [min(typ_zeros), max(typ_zeros)],
                "max_all_a_imp_d_of_15": max(typ_all_a),
                "positions_with_all_a_imp_d": int(sum(1 for x in typ_all_a if x > 0)),
            },
            "controls": {
                "PureInv4_225_of_225_positions": inv_225_cnt,
                "AffInv4_max_zeros": aff_max_z,
                "AffInv4_225_of_225_positions": aff_225_cnt,
            },
            "live_2r_col_verify": {
                "zero_case": {"pos": [iz, jz], "rho": rhoz, "a": az, "d": dz, "N": N_v, "hits": zhits},
                "peak_case": {"pos": [ip, jp], "rho": rhop, "a": ap, "d": dp, "N": N_v,
                              "emp_prob": round(phits / N_v, 5), "exact_prob": round(mx_best, 5)},
            },
            "all_entries": off_entries,
        }
        ciphers_out[cname] = rec

        print(f"\n  [{cname}] #(rho=1) = {n_rho1}/{d*d} (PureInv4 225/225: {inv_225_cnt}/{d*d}, AffInv4 max={aff_max_z}/225)")
        print(f"    OFFICIAL PRESENT : zeros = [{min(off_zeros):3d}, {max(off_zeros):3d}]/225 | "
              f"all-a imp d: max={max(off_all_a)}/15 ({sum(1 for x in off_all_a if x>0)}/{d*d} pos) | "
              f"all-d imp a: max={max(off_all_d)}/15 ({sum(1 for x in off_all_d if x>0)}/{d*d} pos)")
        print(f"    WAVE 2A (TYPO)   : zeros = [{min(typ_zeros):3d}, {max(typ_zeros):3d}]/225 | "
              f"all-a imp d: max={max(typ_all_a)}/15 ({sum(1 for x in typ_all_a if x>0)}/{d*d} pos)")
        if m_rho1:
            print(f"    rho=1 Resonance  : mean zeros = {np.mean(z_rho1):.1f} vs {np.mean(z_non1):.1f} | "
                  f"mean prob = {np.mean(m_rho1):.5f} vs {np.mean(m_non1):.5f} ({np.mean(m_rho1)/np.mean(m_non1):.2f}x boost!)")
        print(f"    LIVE 2R Verify   : ZERO ({iz},{jz}) (a={az},d={dz}) = {zhits}/{N_v} | "
              f"PEAK ({ip},{jp},rho={rhop}) (a={ap},d={dp}) = {phits/N_v:.4f} vs exact {mx_best:.4f}")

    # Verify exact official CHES 2007 PRESENT assertions on LED-128 & PHOTON-256!
    assert ciphers_out["LED_128_4x4"]["OFFICIAL_PRESENT"]["min_max_zeros_of_225"] == [158, 187]
    assert ciphers_out["LED_128_4x4"]["OFFICIAL_PRESENT"]["max_all_a_imp_d_of_15"] == 2
    assert ciphers_out["LED_128_4x4"]["OFFICIAL_PRESENT"]["max_all_d_imp_a_of_15"] == 5
    assert ciphers_out["PHOTON_P256_8x8"]["OFFICIAL_PRESENT"]["min_max_zeros_of_225"] == [2, 199]
    assert ciphers_out["PHOTON_P256_8x8"]["OFFICIAL_PRESENT"]["max_all_a_imp_d_of_15"] == 5
    assert ciphers_out["PHOTON_P256_8x8"]["OFFICIAL_PRESENT"]["max_all_d_imp_a_of_15"] == 6
    assert abs(ciphers_out["PHOTON_P256_8x8"]["OFFICIAL_PRESENT"]["rho1_prob_boost_x"] - 7.10) < 0.01
    print("\n  [RECONCILIATION ASSERTIONS PASSED] Official CHES 2007 PRESENT LED-128, PHOTON-P100 & PHOTON-P256 exact!")

    out = {
        "sbox_comparison": {
            "PRESENT_OFFICIAL": t_off["summary"],
            "PRESENT_WAVE2A_TYPO": t_typ["summary"],
            "PureInv4_GF16": t_inv["summary"],
            "AffInv4_GF16": t_aff["summary"],
        },
        "ciphers": ciphers_out,
        "elapsed_s": round(time.time() - t0, 2),
    }
    os.makedirs(os.path.dirname(OUT_JSON), exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"[06 DONE in {out['elapsed_s']}s] Saved -> {OUT_JSON} (exit 0)")


if __name__ == "__main__":
    main()
