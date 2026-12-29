# Reproducibility Artifact: The $\ker(M_\rho \oplus L_\omega)$ Cross-Ratio Law

Official companion code and machine-checked certification ledgers for:

> **The $\ker(M_\rho \oplus L_\omega)$ Cross-Ratio Law: Double-Affine Kernel Characterization of Coupled Boomerang Tables, Zero-Tail Certification of Forced-Shift 5-Round Grøstl-512, and the SPN–Feistel Dichotomy**

**Author:** Michał Glet (Military University of Technology, Warsaw, Poland; `michal.glet@wat.edu.pl`; ORCID: [0000-0002-0618-9655](https://orcid.org/0000-0002-0618-9655))  
**Repository:** https://github.com/drhl/cross-ratio-kernel-boomerang

This repository provides a **100% self-contained** suite of Python and ISO C++17 + OpenMP verification scripts together with the complete machine-readable JSON certification ledgers needed to independently reproduce and verify every theorem, table, live black-box witness, and formal `UNSAT` certification reported in the paper.

---

## Quick Start

### Prerequisites
- **Python** $\ge 3.10$ with `numpy >= 1.24` (`pip install -r requirements.txt`)
- *(Optional, for C++ formal certifier)* **GCC** (`g++ >= 9`), **Clang**, or **MSVC** (`cl` with `/std:c++17 /openmp`)

### 1. Fast Complete Verification (~15 seconds)
Asserts all published official test vectors across 12 standardized cryptographic primitives, independently verifies Theorems 1 & 4 (including all even dimensions $n \in \{4, 6, 8\}$, ordered-pair SM4/CLEFIA/Camellia witnesses, the $5{,}072/16{,}320$ Grøstl-256 3R core count, and live 2R AES/Grøstl-256 checks), live-replays all 14 exported 5R Rijndael-192/256 and 5 CLEFIA-128 black-box witnesses from `data/03` & `data/05`, checks all 15 Table VI single-key Even–Mansour / standard-key-schedule complexity rows (including residual brute-force costs) directly from `data/02`, cross-verifies `data/01` vs `data/06` bit-for-bit, self-tests the tower-field DIMACS CNF exporter (`code/09`), and audits all 1,024/1,024 forced 5-round Grøstl-512 certification JSON ledgers ($3.582 \times 10^{21} \approx 2^{71.60}$ states, $8{,}049{,}095{,}411$ DFS nodes, $0$ survivors) together with both Gate #4 (`263`/`1`) and Gate #5 (`338 = 2 × 169` / `2 = 2 × 1`) soundness cross-checks:

```bash
python -B code/verify_all.py --quick
```

### 2. C++17 + OpenMP 5-Round Grøstl-512 Formal Certifier Self-Test (~3 seconds)
Compiles `cpp/groestl512_5r_all3K_certifier.cpp` in a temporary directory (auto-detecting `g++`, `clang++`, or Windows MSVC `cl`) and runs all built-in soundness checks (SHA-3 Round-3 Grøstl-512 KAT, exhaustive $\mathrm{BCT}_{S_{\mathrm{AES}}}$ & `S2_TABLE` assertions, 5R Rijndael-256 positive controls $\Delta c=2$ [263 survivors] and $\Delta c=0$ [1 survivor], plus a synthetically planted deep $k_6=7$ witness on 5R $\mathsf{P}_{1024}$):

```bash
python -B code/verify_all.py --cpp-test
```

Or compile manually:
```bash
# Linux / macOS (GCC or Clang)
cd cpp && make test

# Windows (MSVC x64 Developer Command Prompt)
cl /nologo /O2 /std:c++17 /openmp /EHsc cpp/groestl512_5r_all3K_certifier.cpp /Fe:groestl512_cert.exe
groestl512_cert.exe --self-test
```

### 3. Full End-to-End Recomputation (~8–20 minutes depending on CPU)
Re-runs every Python audit script (`code/01..07`) from scratch (exhaustive 254-scalar census, all 30 irreducible polynomials of $\mathbb{F}_{2^8}$, 200 random $\mathrm{GL}(8,2)$ matrices, full $254 \times 255$ ordered-pair scans for double-affine standards, 4R Rijndael-192/256 & Grøstl-512, Khazad/Anubis $S_K$, all 15 Table VI rows + live verifications A/B/C, all 14 live 5R Rijndael cliff witnesses, CLEFIA-128 5R–8R audit, official PRESENT LED/PHOTON audit, and zero-pruning brute-force soundness cross-check):

```bash
python -B code/verify_all.py --full
```

---

## Repository Structure

```text
.
├── CITATION.cff                                      # Machine-readable citation metadata (CFF 1.2.0)
├── requirements.txt                                  # Minimal Python dependency (numpy>=1.24)
├── LICENSE                                           # MIT License
├── cpp/
│   ├── Makefile                                      # ISO C++17 + OpenMP build & self-test target
│   └── groestl512_5r_all3K_certifier.cpp             # Row-factorized exact all-3^{K_S3} DFS certifier (Algorithm 1)
├── code/
│   ├── verify_all.py                                 # Single-command CLI verifier (--quick / --full / --cpp-test)
│   ├── ciphers/
│   │   ├── common_spn.py                             # AES-128/192/256, Rijndael-192/256, Khazad, Anubis
│   │   ├── groestl_whirlpool.py                      # Grøstl-256/512 (P/Q), Whirlpool (S_W control)
│   │   ├── ref_ciphers.py                            # CLEFIA-128, SM4, ARIA, Camellia
│   │   ├── present_led_photon.py                     # Official CHES 2007 PRESENT, LED-64/128 (5 TVs), PHOTON-256/P100
│   │   └── verified_gate.py                          # Mandatory official KAT gate (all 12 primitives)
│   ├── 01_kernel_theorem_30fields_10ciphers.py       # Theorem 1, Corollary 1, 30-poly, GL(8,2), full (n2,m2), 4R SPN, 10 ciphers
│   ├── 02_key_recovery_and_live_verify.py            # Section VII (all 15 Table VI rows) + Live Verifications A, B, C
│   ├── 03_rijndael_5r_cliff_and_groestl_k0k1.py      # Theorem 3 (14 exported live 5R Rijndael witnesses) + 5R Grøstl k6<=1
│   ├── 04_groestl512_5r_bct_algebraic_k2k3.py        # Theorem 4, Corollary 2, Proposition 2 (b'=b all-3^K)
│   ├── 05_clefia128_dichotomy_and_5r8r_ib.py         # Theorems 6, 7, 8 (SPN-Feistel dichotomy + exported 5R-8R CLEFIA witnesses)
│   ├── 06_present_led_photon_reconciliation.py       # Official CHES 2007 PRESENT LED-128 & PHOTON-P100/P256 audit
│   ├── 07_independent_crosscheck_soundness.py        # Zero-pruning brute-force cross-check vs C++ DFS (263==263, 1==1; 338=2x169, 2=2x1)
│   ├── 08_verify_paper_claims_and_ledgers.py         # Fast end-to-end paper claim, witness replay & 1,024-ledger verifier
│   └── 09_export_groestl512_sat_cnf.py               # Zero-dependency tower-field DIMACS CNF exporter for 5R Grøstl-512 pilot SAT benchmarks
└── data/
    ├── 01_kernel_theorem_30fields_10ciphers.json
    ├── 02_key_recovery_and_live_verify.json
    ├── 03_rijndael_5r_cliff_and_groestl_k0k1.json
    ├── 04_groestl512_5r_bct_algebraic_k2k3.json
    ├── 05_clefia128_5r_to_8r_ib_audit.json
    ├── 06_present_led_photon_reconciliation.json
    ├── 07_groestl512_5r_100pct_all_16_forced_shifts_r0_r5_0.json
    ├── 08_groestl512_5r_100pct_P1024_all_512_configs.json
    ├── 09a_groestl512_5r_100pct_Q1024_256_prime_configs.json
    ├── 09b_groestl512_5r_100pct_Q1024_256_nonprime_configs.json
    └── 10_independent_crosscheck_soundness.json
```

---

## Theorem-to-Artifact Traceability Matrix

| Paper Result | Verification Script(s) | Machine-Readable Ledger (`data/`) |
|---|---|---|
| **Official KAT Gate** (App. A-D, 12 primitives) | `code/ciphers/verified_gate.py` | Asserted live at startup of every script |
| **Theorem 1, Corollary 1, Tables I–II, App. A-C** (254 $\rho$'s, 30 polys, 200 $\mathrm{GL}(8,2)$, full $(n_2,m_2)$ scans for SM4/CLEFIA/Camellia, Khazad $S_K$, Grøstl-256 $5{,}072/16{,}320$, live 2R AES/Grøstl-256, 10 ciphers) | `code/01_kernel_theorem_30fields_10ciphers.py`, `code/06_present_led_photon_reconciliation.py`, `code/08_verify_paper_claims_and_ledgers.py` | `01_kernel_theorem_30fields_10ciphers.json`, `06_present_led_photon_reconciliation.json` |
| **Proposition 1, Theorem 2, Table III** (4R Grøstl-512 93.75%, Rijndael-192 64.58%, Rijndael-256 48.44% vs $S_W/S_K$ controls) | `code/01_kernel_theorem_30fields_10ciphers.py`, `code/02_key_recovery_and_live_verify.py`, `code/08_verify_paper_claims_and_ledgers.py` | `01_kernel_theorem_30fields_10ciphers.json`, `02_key_recovery_and_live_verify.json` |
| **Theorem 3, Example 1, Table VIII** (14 live 5R Rijndael-192/256 independent-RK cliff witnesses + full $(P_1, \mathrm{rks})$ replay) | `code/03_rijndael_5r_cliff_and_groestl_k0k1.py`, `code/08_verify_paper_claims_and_ledgers.py` | `03_rijndael_5r_cliff_and_groestl_k0k1.json` |
| **Theorem 4, Corollary 2, Proposition 2** (Exact $\mathrm{BCT}_S$ crossing law for $n=4,6,8$; $S_2$ scalar invariance; $b'=b$ all-$3^K$) | `code/04_groestl512_5r_bct_algebraic_k2k3.py`, `code/08_verify_paper_claims_and_ledgers.py` | `04_groestl512_5r_bct_algebraic_k2k3.json` |
| **Algorithm 1, Theorem 5, Table IV** (Zero-tail certification of all 1,024 forced 5R Grøstl-512 configs = 50.0% of all channels; soundness cross-checks Gates #4–#5; tower-field DIMACS CNF exporter) | `cpp/groestl512_5r_all3K_certifier.cpp`, `code/07_independent_crosscheck_soundness.py`, `code/08_verify_paper_claims_and_ledgers.py`, `code/09_export_groestl512_sat_cnf.py` | `07_..._r0_r5_0.json`, `08_..._P1024_all_512_configs.json`, `09a_..._Q1024_256_prime_configs.json`, `09b_..._Q1024_256_nonprime_configs.json`, `10_independent_crosscheck_soundness.json` |
| **Theorems 6, 7, 8, Table V, App. A-B** (SPN–Feistel dichotomy; 5R–7R CLEFIA-128 IB & exported 5R/7R/8R cliff witnesses) | `code/05_clefia128_dichotomy_and_5r8r_ib.py`, `code/08_verify_paper_claims_and_ledgers.py` | `05_clefia128_5r_to_8r_ib_audit.json` |
| **Section VII, Tables VI–VII** (All 15 adaptive CP+CC key-recovery rows under single-key Even–Mansour / standard key schedules with explicit residual brute force, plus Live Verifications A, B, C) | `code/02_key_recovery_and_live_verify.py`, `code/08_verify_paper_claims_and_ledgers.py` | `02_key_recovery_and_live_verify.json` |

---

## Re-running the Full 1,024-Configuration C++17 Certification

To re-certify any single configuration or the full 1,024-configuration Grøstl-512 sweep on your own multi-core hardware (control OpenMP thread count via `OMP_NUM_THREADS`):

```bash
cd cpp && make
./groestl512_cert --self-test                                                    # ~2 s (KAT + 3 positive controls)
OMP_NUM_THREADS=16 ./groestl512_cert --all-forced --out out_16.json              # 16 forced shifts at r0=r5=0 (~15 s)
OMP_NUM_THREADS=48 ./groestl512_cert --all-r0-r5 P 0 1 2 3 11 12 13 14 --out out_P.json  # All 512 P1024 configs (~7.5 min)
OMP_NUM_THREADS=48 ./groestl512_cert --all-r0-r5 Q 0 1 2 3 11 12 13 14 --out out_Q.json  # All 512 Q1024 configs (~7.5 min)
./groestl512_cert --single P 3 0 0                                               # Single forced configuration (K_S3=30)
```

### Exporting the Pilot SAT DIMACS CNF Instance (Section V-C)

To self-test the tower-field CNF encoding and optionally export a standalone DIMACS CNF file for any forced 5-round Grøstl-512 configuration (for external CDCL solvers such as CaDiCaL or Kissat):

```bash
# Run all 7 zero-dependency algebraic soundness gates (verifies 27,048/112,947 and 20,399/87,231)
python -B code/09_export_groestl512_sat_cnf.py --self-test

# Export the monolithic 5R P1024 dc=3 (K_S3=30) DIMACS CNF (27,048 vars, 112,947 clauses)
python -B code/09_export_groestl512_sat_cnf.py --variant P --dc 3 --r0 0 --r5 0 --dump-dimacs p1024_dc3.cnf

# Export a compact split-b cube (b=1, 20,399 vars, 87,231 clauses)
python -B code/09_export_groestl512_sat_cnf.py --variant P --dc 3 --r0 0 --r5 0 --fixed-b 1 --use-proven-b-neq-bp --no-implied-traces --dump-dimacs p1024_dc3_b1.cnf

# Optional: run an external CDCL solver (e.g., CaDiCaL 1.9.5) on an exported CNF
cadical p1024_dc3.cnf
cadical p1024_dc3_b1.cnf
```
