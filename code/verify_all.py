#!/usr/bin/env python3
"""
verify_all.py
===============================================================================
Top-level reproducibility & verification entry point for:

  "The ker(M_rho + L_omega) Cross-Ratio Law: Double-Affine Kernel
   Characterization of Coupled Boomerang Tables, Zero-Tail Certification of
   Forced-Shift 5-Round Groestl-512, and the SPN-Feistel Dichotomy"

Modes:
  python code/verify_all.py --quick       (default, ~15 s)
      Runs official KAT gate across all 12 standardized primitives, verifies
      Theorems 1, 3, 4, 5, 7, 8, Tables I-VI, live replays of all 14 Rijndael
      and 5 CLEFIA exported witnesses, all 1,024/1,024 forced 5R Groestl-512
      JSON ledgers, and bit-for-bit cross-ledger consistency.

  python code/verify_all.py --full        (~8-20 min depending on CPU)
      Runs --quick AND re-executes all 7 end-to-end Python audit scripts
      (code/01..07), writing fresh JSON outputs into a temporary directory
      (or --out-dir) without modifying data/.

  python code/verify_all.py --cpp-test    (requires g++, clang++, or MSVC cl)
      Compiles cpp/groestl512_5r_all3K_certifier.cpp inside a temporary build
      directory and runs `./groestl512_cert --self-test` (KAT + 3 positive
      controls: 5R Rijndael-256 dc=2 [263], dc=0 [1], and planted k6=7).
===============================================================================
"""
from __future__ import annotations
import argparse
import os
import shutil
import subprocess
import sys
import tempfile
import time

SRC_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(SRC_DIR)
CPP_SRC = os.path.join(REPO_ROOT, "cpp", "groestl512_5r_all3K_certifier.cpp")


def run_step(label: str, cmd: list[str], env: dict[str, str] | None = None) -> None:
    print(f"\n>>> [{label}] {' '.join(cmd)}")
    t0 = time.time()
    proc = subprocess.run(cmd, cwd=REPO_ROOT, env=env)
    if proc.returncode != 0:
        raise SystemExit(f"[FAIL] {label} exited with code {proc.returncode}")
    print(f"<<< [PASS] {label} ({time.time() - t0:.2f}s)")


def run_cpp_self_test() -> None:
    compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("cl")
    if not compiler:
        raise SystemExit("[ERROR] No C++17 compiler (g++, clang++, or MSVC cl) found on PATH for --cpp-test.")
    is_msvc = os.path.basename(compiler).lower() in ("cl", "cl.exe")
    with tempfile.TemporaryDirectory(prefix="ker_cpp_build_") as tmpdir:
        exe_name = "groestl512_cert.exe" if os.name == "nt" else "groestl512_cert"
        out_bin = os.path.join(tmpdir, exe_name)
        if is_msvc:
            obj_file = os.path.join(tmpdir, "groestl512_cert.obj")
            compile_cmd = [
                compiler, "/nologo", "/O2", "/std:c++17", "/openmp", "/EHsc",
                CPP_SRC, f"/Fe:{out_bin}", f"/Fo:{obj_file}",
            ]
        else:
            compile_cmd = [compiler, "-O3", "-std=c++17", "-fopenmp", CPP_SRC, "-o", out_bin]
        run_step("Compile C++17+OpenMP 5R Groestl-512 Certifier", compile_cmd)
        run_step(
            "Run C++17 Certifier --self-test (KAT + 3 positive controls)",
            [out_bin, "--self-test"],
        )


def main() -> None:
    parser = argparse.ArgumentParser(description="Reproduce and verify all results in the paper.")
    parser.add_argument("--quick", action="store_true", help="Run fast complete verification suite (~15s, default).")
    parser.add_argument("--full", action="store_true", help="Re-run all 7 end-to-end Python experiment scripts (~8-20 min).")
    parser.add_argument("--cpp-test", action="store_true", help="Compile & run C++17+OpenMP certifier --self-test.")
    parser.add_argument("--out-dir", type=str, default=None, help="Directory for fresh --full JSON outputs (default: temp dir).")
    args = parser.parse_args()

    if not (args.quick or args.full or args.cpp_test):
        args.quick = True

    py = sys.executable
    base_env = os.environ.copy()
    base_env["PYTHONDONTWRITEBYTECODE"] = "1"

    t_start = time.time()
    if args.quick or args.full:
        run_step(
            "Verify All Paper Theorems, Witnesses & 1,024 Ledgers",
            [py, "-B", os.path.join(SRC_DIR, "08_verify_paper_claims_and_ledgers.py")],
            env=base_env,
        )
        run_step(
            "Verify Tower-Field SAT DIMACS CNF Exporter (7 Soundness Gates)",
            [py, "-B", os.path.join(SRC_DIR, "09_export_groestl512_sat_cnf.py"), "--self-test"],
            env=base_env,
        )

    if args.full:
        tmp_ctx = None
        if args.out_dir:
            out_dir = os.path.abspath(args.out_dir)
            os.makedirs(out_dir, exist_ok=True)
        else:
            tmp_ctx = tempfile.TemporaryDirectory(prefix="ker_full_results_")
            out_dir = tmp_ctx.name
        full_env = base_env.copy()
        full_env["KER_OUT_DIR"] = out_dir
        try:
            full_scripts = [
                ("01: Kernel Theorem, 30 Fields, GL(8,2) & 10 Ciphers", "01_kernel_theorem_30fields_10ciphers.py"),
                ("02: Key Recovery & Live Empirical Verifications A/B/C", "02_key_recovery_and_live_verify.py"),
                ("03: 5R Rijndael Cliff Witnesses & Groestl k0/k1", "03_rijndael_5r_cliff_and_groestl_k0k1.py"),
                ("04: 5R Groestl-512 BCT Law & k2/k3 Algebraic Proof", "04_groestl512_5r_bct_algebraic_k2k3.py"),
                ("05: CLEFIA-128 SPN-Feistel Dichotomy & 5R-8R IB Audit", "05_clefia128_dichotomy_and_5r8r_ib.py"),
                ("06: Official PRESENT S-Box LED-128 & PHOTON Audit", "06_present_led_photon_reconciliation.py"),
                ("07: Independent Zero-Pruning Soundness Cross-Check", "07_independent_crosscheck_soundness.py"),
            ]
            for label, fname in full_scripts:
                run_step(label, [py, "-B", os.path.join(SRC_DIR, fname)], env=full_env)
        finally:
            if tmp_ctx is not None:
                tmp_ctx.cleanup()

    if args.cpp_test:
        run_cpp_self_test()

    print("\n" + "=" * 88)
    print(f"VERIFICATION COMPLETE — ALL REQUESTED CHECKS PASSED ({time.time() - t_start:.2f}s)")
    print("=" * 88)


if __name__ == "__main__":
    main()
