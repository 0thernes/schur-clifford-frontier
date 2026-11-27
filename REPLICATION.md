# Replication Protocol (`REPLICATION.md`)

This protocol enables any independent researcher or auditor to reproduce every theorem, exact algebraic digest, auxiliary numerical check, vector figure, interactive Lean Blueprint, and compiled PDF from a clean clone (Build Standard v1.2.0 `B01`, `B43`, `B44`).

## Prerequisites

- **Git** and **Python 3.11+** (tested on Python 3.13.x)
- **Lean 4.35.0** via `elan` (`lean/lean-toolchain` pins `leanprover/lean4:v4.35.0`)
- **Native toolchains (for 6-way exact verification):** `gcc` (C11) + `g++` (C++20) + `nasm` (x86-64), Rust (`cargo` stable), Zig (`0.17.x`), Node.js (`20+`)
- **Manuscript compiler:** `tectonic` (v0.15+)

## Step-by-Step Clean-Clone Replication

### 1. Clone and Install Python Environment
```bash
git clone https://github.com/0thernes/schur-clifford-frontier.git
cd schur-clifford-frontier
python -m venv .venv
# Linux/macOS: source .venv/bin/activate
# Windows PowerShell: .\.venv\Scripts\Activate.ps1
pip install -r requirements.lock.txt
pip install --no-deps -e .
```

### 2. Verify Zero-Mathlib Lean 4.35.0 Proofs & Axioms (5-Second Check)
```bash
cd lean
lake build --wfail
lake build PalomarChallenge
lake env lean VerifyAxioms.lean > ../results/lean_axioms_local.txt
lake env lean VerifyAllDecls.lean
lake env leanchecker --fresh PalomarSolution
cd ..
python scripts/check_readme_axioms.py
```
Expected result: zero warnings, zero errors, zero `sorryAx`, zero `Lean.ofReduceBool`, all 33 named targets and all 742 `SchurClifford.*` declarations strictly within `[propext, Classical.choice, Quot.sound]`, and byte-for-byte match against `README.md`.

### 3. Verify 6-Engine Bit-for-Bit Canonical SHA-256 Digest
```bash
python scripts/generate_data.py
cd native/c && make test && cd ../..
g++ -std=c++20 -O2 -Wall -Wextra -Werror native/cpp/schur_tensor_cpp20.cpp -o /tmp/schur_cpp20 && /tmp/schur_cpp20 --json
cd native/rust && cargo test && cargo clippy --all-targets -- -D warnings && cargo run --release -- --json && cd ../..
cd native/zig && zig test schur_verifier.zig && zig run -O ReleaseSafe schur_verifier.zig -- --json && cd ../..
```
Every one of the 6 independent engines (Python, Naive Oracle, C11+x86-64 NASM, C++20, safe Rust, Zig) must emit the exact SHA-256 digest:
```text
ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439
```

### 4. Verify Auxiliary Numerical Companions (`numerical_approximation`)
```bash
cd native/c && make tsotchke_quantum_bridge && ./tsotchke_quantum_bridge && cd ../..
node scripts/run_moonlab_e6.mjs
node eshkol/run_eshkol_ad.mjs
```

### 5. Run Full Test Suite, Mutation Suite, Static Analysis & Clean-Room Manuscript Build
```bash
pytest -v
python scripts/mutate.py
ruff check src reference scripts tests
mypy --explicit-package-bases src reference scripts tests
python scripts/generate_figures.py
python scripts/build_blueprint.py
cd paper && tectonic -X compile main.tex --outdir build && cd ..
```

### 6. Verify Cryptographic Manifests & Timestamps
```bash
python scripts/stamp_timestamps.py --verify --negative-test
```

## Replication Log

| Date | Replicator | Platform & Toolchains | Lean 6-Kernel / Local Check | Canonical 6-Engine SHA-256 | Result |
| --- | --- | --- | --- | --- | --- |
| 2026-11-26 | Alexander Stephen Donahue (author clean-room check) | Windows 11 x64, Lean 4.35.0, GCC/NASM, Rust, Zig 0.17.0, Node 22, Python 3.13, Tectonic | `lake build` + `VerifyAxioms.lean` + `leanchecker --fresh` (0 warnings, standard axioms only) | `ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439` (6/6 identical) | PASS |
| 2026-11-27 | GitHub Actions Clean-Room CI (`ubuntu-latest`, `windows-latest`, `macos-latest`) | Independent GitHub-hosted runners + 6-kernel `lake comparator --paranoid` + ASan/UBSan + clean-room `arxiv_submission.tar.gz` ([Run 46018823496](https://github.com/0thernes/schur-clifford-frontier/actions/runs/46018823496)) | All 6 independent kernels pass (`lean4lean`, `nanoda`, `con-leche`, `con-ron`, Lean default, `leanchecker --paranoid`) + live `sorry` tamper test rejected | `ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439` (cross-OS identical) | PASS |

Independent external replications are warmly welcomed — open an Issue with your OS, toolchain versions, and observed digest to be added to this log.
