#!/usr/bin/env python3
r"""
04_groestl512_5r_bct_algebraic_k2k3.py
===============================================================================
Exact Algebraic BCT Law (Theorem 4), S_2 Scalar Invariance (Corollary 2),
All-3^{K_S3} b' == b Elimination (Proposition 2), and Exhaustive Exact k_6 = 2
(all 8+8 forced shifts of P1024 & Q1024) & k_6 = 3 (P1024 dc in {2,3,11,12}).

Outputs: 04_groestl512_5r_bct_algebraic_k2k3.json
===============================================================================
"""
from __future__ import annotations
import importlib
import itertools
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if THIS_DIR not in sys.path:
    sys.path.insert(0, THIS_DIR)
from ciphers import verified_gate as w4
cc, cw = w4.cc, w4.cw

REPO_ROOT = os.path.dirname(THIS_DIR)
RESULTS_DIR = os.environ.get("KER_OUT_DIR", os.path.join(REPO_ROOT, "results"))
OUT_JSON = os.path.join(RESULTS_DIR, "04_groestl512_5r_bct_algebraic_k2k3.json")

MUL = cc.MUL_11B
INV = cc.INV_11B
S = cc.S_AES
Si = cc.S_AES_INV
M = cw.B_G
Mi = cw.B_G_INV
A = np.array([int(S[INV[x]]) ^ 0x63 for x in range(256)], dtype=np.uint8)
Ai = np.argsort(A).astype(np.uint8)
W1, W2 = 0xBC, 0xBD
L_W1 = A[MUL[W1, Ai]]
L_W2 = A[MUL[W2, Ai]]
XS = np.arange(256, dtype=np.uint8)

TR = np.zeros(256, dtype=np.uint8)
for _x in range(256):
    _t, _c = 0, _x
    for _ in range(8):
        _t ^= _c
        _c = int(MUL[_c, _c])
    TR[_x] = _t

DDT_BOOL = np.zeros((256, 256), dtype=bool)
_U = np.arange(1, 256, dtype=np.uint8)[:, None]
_V = np.arange(1, 256, dtype=np.uint8)[None, :]
DDT_BOOL[1:, 1:] = (TR[INV[MUL[_U, Ai[_V]]]] == 0)

FORCED_DCS = [0, 1, 2, 3, 11, 12, 13, 14]


def get_da_graph(variant: str, dc: int):
    sh = cw.GROESTL_SHIFTS[(variant, 16)]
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
                da.append((r, rf, rb))
                fr[rf].append(r)
                br[rb].append(r)
    assert all(len(fr[i]) < 8 for i in range(8)) and all(len(br[i]) < 8 for i in range(8))
    rho_f = [0] * 8
    rho_b = [0] * 8
    for i in range(8):
        for r in fr[i]:
            rho_f[i] ^= int(MUL[Mi[i, r], M[r, i]])
        for r in br[i]:
            rho_b[i] ^= int(MUL[M[i, r], Mi[r, i]])
    return da, fr, br, rho_f, rho_b


def verify_algebraic_bct_theorem() -> dict:
    ddt_cnt = 0
    bct6_cnt = 0
    for u in range(1, 256):
        y1, y2 = S[XS], S[XS ^ u]
        ddt = np.bincount(y1 ^ y2, minlength=256)
        for v in range(1, 256):
            bct_xs = np.where((Si[y1 ^ v] ^ Si[y2 ^ v]) == u)[0]
            bct_v = len(bct_xs)
            pred = bool(DDT_BOOL[u, v])
            assert (ddt[v] > 0) == pred
            assert (bct_v > 0) == pred
            if ddt[v] > 0:
                ddt_cnt += 1
            if bct_v == 6:
                assert ddt[v] == 2
                p = int(MUL[u, Ai[v]])
                assert p in (W1, W2)
                wb = p ^ 1
                ddt_set = set(np.where((y1 ^ y2) == v)[0].tolist())
                sgs = set()
                for x in bct_xs:
                    if int(x) not in ddt_set:
                        sig = int(Si[int(S[x]) ^ v]) ^ int(x)
                        gam = int(S[x] ^ S[x ^ u])
                        sgs.add((sig, gam))
                assert len(sgs) == 1
                sig, gam = next(iter(sgs))
                assert sig == int(MUL[wb, u])
                assert gam == int((L_W2 if wb == W2 else L_W1)[v])
                assert (sig ^ u) == int(MUL[p, u])
                assert (gam ^ v) == int((L_W1 if p == W1 else L_W2)[v])
                bct6_cnt += 1
            else:
                assert bct_v in (0, 2, 4)
    assert ddt_cnt == 32385 and bct6_cnt == 510
    return {
        "pairs_checked": 65025,
        "ddt_gt_0_count": ddt_cnt,
        "bct_gt_0_eq_ddt_gt_0": True,
        "tr_inv_uv_exact_match": True,
        "bct6_count": bct6_cnt,
        "bct6_exact_closed_form_verified": True,
        "F4_minus_F2": [f"0x{W1:02x}", f"0x{W2:02x}"],
    }


def build_s2_scalar_tables():
    """Fast vectorized S2 table builder (~0.8s)."""
    Y1 = S[XS[None, :]]
    a_grid = np.arange(1, 256, dtype=np.uint8)[:, None]
    Y2 = S[XS[None, :] ^ a_grid]
    MID = Y1 ^ Y2

    s2_mask = np.zeros((256, 256, 256), dtype=bool)
    s2_map = [{} for _ in range(256)]
    for rv in range(256):
        if rv in (0, 1):
            for a in range(1, 256):
                s2_mask[rv, a, a] = True
        else:
            DT = MUL[rv, MID]
            AP = Si[Y1 ^ DT] ^ Si[Y2 ^ DT]
            d = s2_map[rv]
            for ai in range(255):
                a = ai + 1
                keys = (AP[ai].astype(np.int32) << 8) | MID[ai].astype(np.int32)
                uk = np.unique(keys)
                for kv in uk:
                    ap = int(kv >> 8)
                    if ap == 0:
                        continue
                    mv = int(kv & 0xFF)
                    s2_mask[rv, a, ap] = True
                    pair = (a, ap)
                    prev = d.get(pair)
                    d[pair] = (mv,) if prev is None else (prev + (mv,))
    return s2_mask, s2_map


def build_s4_table_for_fn(fn_z: np.ndarray, X1: np.ndarray, X2: np.ndarray, ZMID: np.ndarray):
    mask = np.zeros((256, 256), dtype=bool)
    d = {}
    if np.all(fn_z == 0) or np.array_equal(fn_z, XS):
        for c in range(1, 256):
            mask[c, c] = True
            d[(c, c)] = tuple(int(z) for z in np.where(DDT_BOOL[:, c])[0])
        return mask, d
    DF = fn_z[ZMID]
    CP = S[X1 ^ DF] ^ S[X2 ^ DF]
    for ci in range(255):
        c = ci + 1
        keys = (CP[ci].astype(np.int32) << 8) | ZMID[ci].astype(np.int32)
        uk = np.unique(keys)
        for kv in uk:
            cp = int(kv >> 8)
            if cp == 0:
                continue
            zv = int(kv & 0xFF)
            mask[c, cp] = True
            pair = (c, cp)
            prev = d.get(pair)
            d[pair] = (zv,) if prev is None else (prev + (zv,))
    return mask, d


def prove_b_eq_bp_all_3K(s2_mask: np.ndarray) -> dict:
    b_idx = np.arange(1, 256, dtype=np.uint8)
    out = {}
    for var in ("P", "Q"):
        per_dc = {}
        tot_s2_surv = 0
        for dc in FORCED_DCS:
            da, fr, br, _, _ = get_da_graph(var, dc)
            rsets = []
            for rf in range(8):
                s = {0}
                for r in fr[rf]:
                    base = int(MUL[Mi[rf, r], M[r, rf]])
                    s = {x ^ int(MUL[c, base]) for x in s for c in (1, W1, W2)}
                rsets.append(sorted(s))
            s2_surv_list = []
            for r0 in range(8):
                alive = np.ones(255, dtype=bool)
                for rf in range(8):
                    ok_rf = np.zeros(256, dtype=bool)
                    for rv in rsets[rf]:
                        ok_rf |= np.diag(s2_mask[rv])
                    alive &= ok_rf[MUL[M[rf, r0], b_idx]]
                for bi in np.where(alive)[0]:
                    s2_surv_list.append((r0, int(b_idx[bi])))
            tot_s2_surv += len(s2_surv_list)
            per_dc[f"dc={dc}"] = {
                "K_S3": len(da),
                "s2_alone_b_eq_bp_survivors_of_2040": len(s2_surv_list),
                "survivors_sample": [(r0, f"0x{bv:02x}") for (r0, bv) in s2_surv_list],
            }
        out[f"{var}1024"] = {
            "total_s2_b_eq_bp_survivors_of_16320": tot_s2_surv,
            "all_8_forced_dcs_provably_b_neq_b_from_S2_alone": (tot_s2_surv == 0),
            "per_dc": per_dc,
        }
    return out


# =============================================================================
# ULTRA-FAST EXACT k_6 ENGINE (ZERO PICKLE BLOAT ON WINDOWS!)
# =============================================================================
_W_S2_MASK = None
_W_S2_MAP = None
_W_X1 = None
_W_X2 = None
_W_ZMID = None


def _init_light_worker():
    global _W_S2_MASK, _W_S2_MAP, _W_X1, _W_X2, _W_ZMID
    _W_S2_MASK, _W_S2_MAP = build_s2_scalar_tables()
    _W_X1 = Si[XS[None, :]]
    c_grid = np.arange(1, 256, dtype=np.uint8)[:, None]
    _W_X2 = Si[XS[None, :] ^ c_grid]
    _W_ZMID = _W_X1 ^ _W_X2


def _build_s4_edge_delta_maps(da):
    deltas = []
    for (r, rf, rb) in da:
        m_out = int(M[rb, r])
        mi_in = int(Mi[r, rb])
        in_arr = MUL[mi_in, XS]
        deltas.append((MUL[m_out, L_W1[in_arr]], MUL[m_out, L_W2[in_arr]]))
    return deltas


def _build_edge_y2_to_z4(da):
    maps = []
    for (r, rf, rb) in da:
        m_f = int(M[r, rf])
        inv_mb = int(INV[Mi[r, rb]])
        arr = []
        for w in (W1, W2):
            m = np.zeros(256, dtype=np.uint8)
            for y in range(1, 256):
                u = int(MUL[m_f, y])
                v = int(A[MUL[w, INV[u]]])
                m[y] = MUL[inv_mb, v]
            arr.append(m)
        maps.append(tuple(arr))
    return maps


def _eval_batch_exact(payload):
    """Worker function: receives ONLY tiny metadata + batch of configs (zero big pickles!)."""
    variant, dc, r0, r5, allow_b_eq_bp, batch_cfgs = payload
    s2_mask, s2_map = _W_S2_MASK, _W_S2_MAP
    X1, X2, ZMID = _W_X1, _W_X2, _W_ZMID

    da, fr, br, rho_f_base, rho_b_base = get_da_graph(variant, dc)
    s4_deltas = _build_s4_edge_delta_maps(da)
    y2_to_z4 = _build_edge_y2_to_z4(da)
    b_idx = np.arange(1, 256, dtype=np.uint8)

    s4_base_mask = []
    s4_base_map = []
    for rb in range(8):
        m_rb, d_rb = build_s4_table_for_fn(MUL[rho_b_base[rb], XS], X1, X2, ZMID)
        s4_base_mask.append(m_rb)
        s4_base_map.append(d_rb)

    # Pre-cache S4 modified tables (keyed by linear map's 8 basis bytes!)
    s4_cache = {}
    bbp_cache = {}
    ccp_cache = {}

    def get_bbp_cands(mod_rfs_key):
        res = bbp_cache.get(mod_rfs_key)
        if res is not None:
            return res
        alive = np.ones((255, 255), dtype=bool)
        if not allow_b_eq_bp:
            np.fill_diagonal(alive, False)
        for rf in range(8):
            if rf in mod_rfs_key:
                continue
            rv = rho_f_base[rf]
            in2_b = MUL[M[rf, r0], b_idx]
            alive &= s2_mask[rv][np.ix_(in2_b, in2_b)]
        bs, bps = np.where(alive)
        res = (bs + 1, bps + 1)
        bbp_cache[mod_rfs_key] = res
        return res

    def get_ccp_cands(mod_rbs_key):
        res = ccp_cache.get(mod_rbs_key)
        if res is not None:
            return res
        alive = np.ones((255, 255), dtype=bool)
        for rb in range(8):
            if rb in mod_rbs_key:
                continue
            out4_c = MUL[Mi[rb, r5], b_idx]
            alive &= s4_base_mask[rb][np.ix_(out4_c, out4_c)]
        cs, cps = np.where(alive)
        res = (cs + 1, cps + 1)
        ccp_cache[mod_rbs_key] = res
        return res

    def get_s4_mod(rb, edge_w_list):
        fn = MUL[rho_b_base[rb], XS].copy()
        for (ei, wi) in edge_w_list:
            fn ^= s4_deltas[ei][wi]
        key = bytes(int(fn[1 << k]) for k in range(8))
        res = s4_cache.get(key)
        if res is None:
            res = build_s4_table_for_fn(fn, X1, X2, ZMID)
            s4_cache[key] = res
        return res

    survivors = []
    for cfg in batch_cfgs:
        rho_f = list(rho_f_base)
        mod_rfs = set()
        mod_rbs_edges = {}
        special_edges = set()
        for (ei, wi) in cfg:
            r, rf, rb = da[ei]
            w_val = W1 if wi == 0 else W2
            rho_f[rf] ^= int(MUL[Mi[rf, r], MUL[w_val, M[r, rf]]])
            mod_rfs.add(rf)
            mod_rbs_edges.setdefault(rb, []).append((ei, wi))
            special_edges.add(ei)

        if not allow_b_eq_bp and any(rho_f[rf] in (0, 1) for rf in mod_rfs):
            continue

        # 1. Enumerate ALL valid Y2 vectors
        bs, bps = get_bbp_cands(frozenset(mod_rfs))
        if len(bs) == 0:
            continue
        keep = np.ones(len(bs), dtype=bool)
        for rf in mod_rfs:
            rv = rho_f[rf]
            m_v = int(M[rf, r0])
            keep &= s2_mask[rv, MUL[m_v, bs], MUL[m_v, bps]]
            if not np.any(keep):
                break
        if not np.any(keep):
            continue
        bs_f = bs[keep]
        bps_f = bps[keep]

        y2_rows = []
        bbp_rows = []
        for idx_k in range(len(bs_f)):
            bv = int(bs_f[idx_k])
            bpv = int(bps_f[idx_k])
            sets = []
            ok = True
            for rf in range(8):
                rv = rho_f[rf]
                in2 = int(MUL[M[rf, r0], bv])
                in2p = int(MUL[M[rf, r0], bpv])
                if rv in (0, 1):
                    if bv != bpv:
                        ok = False; break
                    vals = tuple(int(y) for y in np.where(DDT_BOOL[in2, :])[0])
                else:
                    vals = s2_map[rv].get((in2, in2p))
                    if not vals:
                        ok = False; break
                sets.append(vals)
            if not ok:
                continue
            for comb in itertools.product(*sets):
                z_pin = {}
                consistent = True
                for (ei, wi) in cfg:
                    _, rf, rb = da[ei]
                    zv = int(y2_to_z4[ei][wi][comb[rf]])
                    prev_z = z_pin.get(rb)
                    if prev_z is None:
                        z_pin[rb] = zv
                    elif prev_z != zv:
                        consistent = False
                        break
                if consistent:
                    y2_rows.append(comb)
                    bbp_rows.append((bv, bpv))
        if not y2_rows:
            continue
        Y2 = np.array(y2_rows, dtype=np.uint8)
        pinned_z_by_rb = {}
        for rb, elist in mod_rbs_edges.items():
            ei0, wi0 = elist[0]
            _, rf0, _ = da[ei0]
            pinned_z_by_rb[rb] = set(int(z) for z in y2_to_z4[ei0][wi0][Y2[:, rf0]])

        # 2. Enumerate ALL valid Z4 vectors matching pinned_z_by_rb
        cs, cps = get_ccp_cands(frozenset(mod_rbs_edges.keys()))
        if len(cs) == 0:
            continue
        s4_mods = {rb: get_s4_mod(rb, tuple(sorted(elist))) for rb, elist in mod_rbs_edges.items()}
        keep_c = np.ones(len(cs), dtype=bool)
        for rb, (m_rb, _) in s4_mods.items():
            mi_v = int(Mi[rb, r5])
            keep_c &= m_rb[MUL[mi_v, cs], MUL[mi_v, cps]]
            if not np.any(keep_c):
                break
        if not np.any(keep_c):
            continue
        cs_f = cs[keep_c]
        cps_f = cps[keep_c]

        other_edges = [ei for ei in range(len(da)) if ei not in special_edges]
        for idx_c in range(len(cs_f)):
            cv = int(cs_f[idx_c])
            cpv = int(cps_f[idx_c])
            z_sets = [None] * 8
            ok = True
            for rb in mod_rbs_edges:
                out4 = int(MUL[Mi[rb, r5], cv])
                out4p = int(MUL[Mi[rb, r5], cpv])
                vals = s4_mods[rb][1].get((out4, out4p))
                if not vals:
                    ok = False; break
                allowed = pinned_z_by_rb[rb]
                fvals = [zv for zv in vals if zv in allowed]
                if not fvals:
                    ok = False; break
                z_sets[rb] = fvals
            if not ok:
                continue
            for rb in range(8):
                if z_sets[rb] is not None:
                    continue
                out4 = int(MUL[Mi[rb, r5], cv])
                out4p = int(MUL[Mi[rb, r5], cpv])
                vals = s4_base_map[rb].get((out4, out4p))
                if not vals:
                    ok = False; break
                z_sets[rb] = vals
            if not ok:
                continue
            for z_comb in itertools.product(*z_sets):
                alive = np.ones(len(Y2), dtype=bool)
                for (ei, wi) in cfg:
                    _, rf, rb = da[ei]
                    alive &= (y2_to_z4[ei][wi][Y2[:, rf]] == z_comb[rb])
                    if not np.any(alive):
                        break
                if not np.any(alive):
                    continue
                for ei in other_edges:
                    r, rf, rb = da[ei]
                    v3 = int(MUL[Mi[r, rb], z_comb[rb]])
                    u3 = MUL[M[r, rf], Y2[alive, rf]]
                    ok_e = DDT_BOOL[u3, v3]
                    alive[np.where(alive)[0][~ok_e]] = False
                    if not np.any(alive):
                        break
                if np.any(alive):
                    for fi in np.where(alive)[0]:
                        survivors.append({
                            "cfg": [(int(ei), int(wi)) for (ei, wi) in cfg],
                            "b": int(bbp_rows[fi][0]), "bp": int(bbp_rows[fi][1]),
                            "c": cv, "cp": cpv,
                            "y2": [int(x) for x in Y2[fi]],
                            "z4": [int(x) for x in z_comb],
                        })
    return len(batch_cfgs), survivors


def live_verify_5r_groestl512_witness(variant: str, dc: int, r0: int, r5: int, wit: dict) -> dict:
    sh = cw.GROESTL_SHIFTS[(variant, 16)]
    c_m1 = (0 - sh[r0]) % 16
    c5 = (c_m1 + dc) % 16
    C_fwd = {(c_m1 - sh[rf]) % 16: rf for rf in range(8)}
    C_bwd = {(c5 + sh[rb]) % 16: rb for rb in range(8)}
    da_full = []
    for r in range(8):
        for c_s3, rf in C_fwd.items():
            cm_b = (c_s3 - sh[r]) % 16
            if cm_b in C_bwd:
                da_full.append((r, c_s3, rf, cm_b, C_bwd[cm_b]))
    b, bp, c, cp = wit["b"], wit["bp"], wit["c"], wit["cp"]
    y2, z4 = wit["y2"], wit["z4"]
    cfg_map = {ei: wi for (ei, wi) in wit["cfg"]}

    dt2 = [0] * 8
    df4 = [0] * 8
    u3_wits = {}
    for ei, (r, c_s3, rf, cm_b, rb) in enumerate(da_full):
        u3 = int(MUL[M[r, rf], y2[rf]])
        v3 = int(MUL[Mi[r, rb], z4[rb]])
        y1 = S[XS]; y2s = S[XS ^ u3]
        ddt_xs = np.where((y1 ^ y2s) == v3)[0]
        if ei in cfg_map:
            w = W1 if cfg_map[ei] == 0 else W2
            wb = w ^ 1
            sig = int(MUL[wb, u3])
            gam = int((L_W2 if wb == W2 else L_W1)[v3])
            bct_xs = np.where((Si[y1 ^ v3] ^ Si[y2s ^ v3]) == u3)[0]
            ddt_set = set(ddt_xs.tolist())
            cand = [int(x) for x in bct_xs if int(x) not in ddt_set]
            u3_wits[ei] = cand[0]
        else:
            sig, gam = u3, v3
            u3_wits[ei] = int(ddt_xs[0])
        dt2[rf] ^= int(MUL[Mi[rf, r], sig])
        df4[rb] ^= int(MUL[M[rb, r], gam])

    u2_list = []
    for rf in range(8):
        in2 = int(MUL[M[rf, r0], b])
        in2p = int(MUL[M[rf, r0], bp])
        hits = np.where(((S[XS] ^ S[XS ^ in2]) == y2[rf]) & ((Si[S[XS] ^ dt2[rf]] ^ Si[S[XS ^ in2] ^ dt2[rf]]) == in2p))[0]
        assert len(hits) > 0
        u2_list.append(int(hits[0]))

    u4_list = []
    for rb in range(8):
        out4 = int(MUL[Mi[rb, r5], c])
        out4p = int(MUL[Mi[rb, r5], cp])
        hits = np.where(((XS ^ Si[S[XS] ^ out4]) == z4[rb]) & ((S[XS ^ df4[rb]] ^ S[Si[S[XS] ^ out4] ^ df4[rb]]) == out4p))[0]
        assert len(hits) > 0
        u4_list.append(int(hits[0]))

    df5 = 0
    for rb in range(8):
        df5 ^= int(MUL[M[r5, rb], int(S[u4_list[rb]] ^ S[u4_list[rb] ^ df4[rb]])])
    u5_hits = np.where((S[XS] ^ S[XS ^ c]) == (S[XS ^ df5] ^ S[XS ^ df5 ^ cp]))[0]
    if len(u5_hits) == 0:
        return {"s5_compatible": False, "live_passed": False}
    u5_1 = int(u5_hits[0])
    d_val = int(S[u5_1] ^ S[u5_1 ^ c])
    if d_val == 0:
        return {"s5_compatible": False, "live_passed": False}

    a_v = int(np.where(DDT_BOOL[:, b])[0][0])
    u1_1 = int(np.where((S[XS] ^ S[XS ^ a_v]) == b)[0][0])

    rng = np.random.default_rng(20260405)
    rks = rng.integers(0, 256, size=(6, 8, 16), dtype=np.uint8)
    P1 = rng.integers(0, 256, size=(1, 8, 16), dtype=np.uint8)
    rc0 = cw.G_arc_matrix(0, variant, 16)
    P1[0, r0, 0] = u1_1 ^ int(rks[0, r0, 0]) ^ int(rc0[r0, 0])
    st = cw.G_mix_bytes_batch(cw.G_shift_bytes_batch(S[P1 ^ rks[0] ^ rc0], variant))
    rc1 = cw.G_arc_matrix(1, variant, 16)
    for rf in range(8):
        rks[1, rf, c_m1] = int(st[0, rf, c_m1]) ^ int(rc1[rf, c_m1]) ^ u2_list[rf]
    st = cw.G_mix_bytes_batch(cw.G_shift_bytes_batch(S[st ^ rks[1] ^ rc1], variant))
    rc2 = cw.G_arc_matrix(2, variant, 16)
    for ei, (r, c_s3, rf, cm_b, rb) in enumerate(da_full):
        rks[2, r, c_s3] = int(st[0, r, c_s3]) ^ int(rc2[r, c_s3]) ^ u3_wits[ei]
    st = cw.G_mix_bytes_batch(cw.G_shift_bytes_batch(S[st ^ rks[2] ^ rc2], variant))
    rc3 = cw.G_arc_matrix(3, variant, 16)
    for cm_b, rb in C_bwd.items():
        rks[3, rb, cm_b] = int(st[0, rb, cm_b]) ^ int(rc3[rb, cm_b]) ^ u4_list[rb]
    st = cw.G_mix_bytes_batch(cw.G_shift_bytes_batch(S[st ^ rks[3] ^ rc3], variant))
    rc4 = cw.G_arc_matrix(4, variant, 16)
    rks[4, r5, c5] = int(st[0, r5, c5]) ^ int(rc4[r5, c5]) ^ u5_1

    P2 = P1.copy(); P2[0, r0, 0] ^= np.uint8(a_v)
    C1 = w4.w2.groestl1024_ka_encrypt_batch(P1, rks, variant=variant, rounds=5, final_mix=False)
    C2 = w4.w2.groestl1024_ka_encrypt_batch(P2, rks, variant=variant, rounds=5, final_mix=False)
    c5_after_sh5 = (c5 - sh[r5]) % 16
    dC = np.zeros((1, 8, 16), dtype=np.uint8)
    dC[0, r5, c5_after_sh5] = d_val
    P3 = w4.w2.groestl1024_ka_decrypt_batch(C1 ^ dC, rks, variant=variant, rounds=5, final_mix=False)
    P4 = w4.w2.groestl1024_ka_decrypt_batch(C2 ^ dC, rks, variant=variant, rounds=5, final_mix=False)
    diff = (P3 ^ P4)[0]
    nz = int(np.count_nonzero(diff))
    return {
        "s5_compatible": True,
        "live_passed": (nz == 1 and int(diff[r0, 0]) != 0),
        "a": f"0x{a_v:02x}", "a_ret": f"0x{int(diff[r0, 0]):02x}", "d": f"0x{d_val:02x}",
        "nonzero_return_bytes": nz, "exact_zero_bits": 1024 - 8 * nz,
    }


def run_parallel_k6(pool, variant: str, dc: int, r0: int, r5: int, k6: int, allow_b_eq_bp: bool, n_chunks: int = 32):
    t0 = time.time()
    da, _, _, _, _ = get_da_graph(variant, dc)
    K = len(da)
    w_opts = list(itertools.product((0, 1), repeat=k6))
    all_cfgs = [
        tuple((ec[i], wc[i]) for i in range(k6))
        for ec in itertools.combinations(range(K), k6)
        for wc in w_opts
    ]
    chunk = max(1, (len(all_cfgs) + n_chunks - 1) // n_chunks)
    payloads = [
        (variant, dc, r0, r5, allow_b_eq_bp, all_cfgs[i:i + chunk])
        for i in range(0, len(all_cfgs), chunk)
    ]
    total_checked = 0
    all_surv = []
    for nc, sv in pool.map(_eval_batch_exact, payloads):
        total_checked += nc
        all_surv.extend(sv)
    assert total_checked == len(all_cfgs)
    return {
        "variant": f"{variant}1024", "dc": dc, "r0": r0, "r5": r5,
        "K_S3": K, "k6": k6, "total_configs": len(all_cfgs),
        "survivors_count": len(all_surv), "survivors_sample": all_surv[:5],
        "elapsed_s": round(time.time() - t0, 2),
    }


def main():
    t0 = time.time()
    w4.verify_all_standards(verbose=True)

    print("\n" + "=" * 90, flush=True)
    print("PART 1: EXACT ALGEBRAIC BCT_AES THEOREM VERIFICATION (65,025 / 65,025 PAIRS)", flush=True)
    print("=" * 90, flush=True)
    p1 = verify_algebraic_bct_theorem()
    print("  [PASS] 65,025/65,025 pairs: BCT_AES>0 <=> DDT_AES>0 <=> Tr(1/(u*A^-1(v)))==0!", flush=True)
    print("  [PASS] 510/510 BCT=6 pairs: u*A^-1(v)=w in {0xbc,0xbd}, sig=(w^1)*u, gam=L_{w^1}(v)!", flush=True)

    print("\n" + "=" * 90, flush=True)
    print("PART 2: FORMAL ALL-3^{K_S3} `b' == b` PROOF ON P1024 & Q1024 (ALL 8 FORCED SHIFTS x 8 r0)", flush=True)
    print("=" * 90, flush=True)
    _init_light_worker()
    p2 = prove_b_eq_bp_all_3K(_W_S2_MASK)
    for vn in ("P1024", "Q1024"):
        print(f"  [{vn}] Total S2-alone b'==b survivors across ALL 8 forced dcs & ALL 3^K states: "
              f"{p2[vn]['total_s2_b_eq_bp_survivors_of_16320']} / 16,320", flush=True)

    # Create ONE single persistent worker pool (zero repeated spawn/pickle overhead!)
    n_workers = 16
    print(f"\n  Spawning single persistent {n_workers}-worker pool...", flush=True)
    k2_res = {"P1024": {}, "Q1024": {}}
    k3_res = {}
    live_wits = []
    with ProcessPoolExecutor(max_workers=n_workers, initializer=_init_light_worker) as pool:
        # Sanity check k6=0 and k6=1 on P1024 dc=3
        r_s0 = run_parallel_k6(pool, "P", 3, 0, 0, 0, False, n_chunks=1)
        r_s1 = run_parallel_k6(pool, "P", 3, 0, 0, 1, False, n_chunks=16)
        assert r_s0["survivors_count"] == 0 and r_s1["survivors_count"] == 0 and r_s1["total_configs"] == 60
        print(f"  [SANITY PASS] P1024 dc=3: k_6=0 -> 0/1 ({r_s0['elapsed_s']}s), k_6=1 -> 0/60 ({r_s1['elapsed_s']}s)", flush=True)

        print("\n" + "=" * 90, flush=True)
        print("PART 3: EXHAUSTIVE EXACT k_6 = 2 ACROSS ALL 8 FORCED SHIFTS OF P1024 & Q1024 (r0=0, r5=0)", flush=True)
        print("=" * 90, flush=True)
        for var in ("P", "Q"):
            vkey = f"{var}1024"
            for dc in FORCED_DCS:
                allow_eq = (p2[vkey]["per_dc"][f"dc={dc}"]["s2_alone_b_eq_bp_survivors_of_2040"] > 0)
                r = run_parallel_k6(pool, var, dc, 0, 0, 2, allow_eq, n_chunks=32)
                k2_res[vkey][f"dc={dc}"] = r
                print(f"  [5R {vkey} dc={dc:2d} k_6=2] K={r['K_S3']:2d}, configs={r['total_configs']:4d}, "
                      f"SURVIVORS={r['survivors_count']:3d} ({r['elapsed_s']:.2f}s)", flush=True)
                for sv in r["survivors_sample"]:
                    lv = live_verify_5r_groestl512_witness(var, dc, 0, 0, sv)
                    print(f"      >>> LIVE VERIFY {vkey} dc={dc} k_6=2 witness: {lv}", flush=True)
                    live_wits.append({"variant": vkey, "dc": dc, "k6": 2, "wit": sv, "live": lv})

        print("\n" + "=" * 90, flush=True)
        print("PART 4: EXHAUSTIVE EXACT k_6 = 3 ON PRIME 5R P1024 SHIFTS dc in {2, 3, 11, 12} (r0=0, r5=0)", flush=True)
        print("=" * 90, flush=True)
        for dc in [2, 3, 11, 12]:
            r = run_parallel_k6(pool, "P", dc, 0, 0, 3, False, n_chunks=64)
            k3_res[f"dc={dc}"] = r
            print(f"  [5R P1024 dc={dc:2d} k_6=3] K={r['K_S3']:2d}, configs={r['total_configs']:5d}, "
                  f"SURVIVORS={r['survivors_count']:3d} ({r['elapsed_s']:.2f}s)", flush=True)
            for sv in r["survivors_sample"]:
                lv = live_verify_5r_groestl512_witness("P", dc, 0, 0, sv)
                print(f"      >>> LIVE VERIFY P1024 dc={dc} k_6=3 witness: {lv}", flush=True)
                live_wits.append({"variant": "P1024", "dc": dc, "k6": 3, "wit": sv, "live": lv})

    out = {
        "part1_algebraic_bct_theorem": p1,
        "part2_all_3K_b_eq_bp_proof": p2,
        "part3_exact_k6_eq_2_all_16_shifts": k2_res,
        "part4_exact_k6_eq_3_P1024_prime": k3_res,
        "live_witness_checks": live_wits,
        "elapsed_s": round(time.time() - t0, 2),
    }
    os.makedirs(os.path.dirname(OUT_JSON), exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"\n[01 DONE in {out['elapsed_s']}s] Saved -> {OUT_JSON} (exit 0)", flush=True)


if __name__ == "__main__":
    main()
