# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Isolated surgical code-mutation testing harness (Build Standard v1.2.0 B13).

Copies src/schur_clifford/engine.py into an isolated temporary package tree, injects
8 targeted semantic mutations across all five mathematical pillars, runs the canonical
exact verification + algebraic axiom checks against each mutant in a fresh Python
subprocess, and asserts 8/8 (100.0%) surgical mutants are KILLED.
"""

from __future__ import annotations

import json
import pathlib
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass

ROOT = pathlib.Path(__file__).resolve().parents[1]
ENGINE_SRC = ROOT / "src" / "schur_clifford" / "engine.py"
GOLDEN_SHA256 = "ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439"


@dataclass(frozen=True)
class Mutant:
    name: str
    pillar: str
    target: str
    replacement: str


MUTANTS: list[Mutant] = [
    Mutant(
        name="M01_gf8_reducible_poly_0x0F",
        pillar="Core / Pillar III",
        target="a ^= 0x0B",
        replacement="a ^= 0x0F",
    ),
    Mutant(
        name="M02_gf8_alt_poly_0x0D",
        pillar="Core / Pillar III",
        target="a ^= 0x0B",
        replacement="a ^= 0x0D",
    ),
    Mutant(
        name="M03_gf8_identity_frobenius",
        pillar="Pillar III (GF8)",
        target="frob_t = tuple(mul_t[a][a] for a in range(8))",
        replacement="frob_t = tuple(range(8))",
    ),
    Mutant(
        name="M04_gf9_sign_flip_i_sq",
        pillar="Pillar III (GF9)",
        target="return ((a1 * a2 + 2 * b1 * b2) % 3) + 3 * ((a1 * b2 + b1 * a2) % 3)",
        replacement="return ((a1 * a2 + 1 * b1 * b2) % 3) + 3 * ((a1 * b2 + b1 * a2) % 3)",
    ),
    Mutant(
        name="M05_gf9_wrong_frobenius",
        pillar="Pillar III (GF9)",
        target="frob_t = tuple(mul_t[a][mul_t[a][a]] for a in range(9))",
        replacement="frob_t = tuple(mul_t[a][a] for a in range(9))",
    ),
    Mutant(
        name="M06_hgp_rep3_corrupted_entry",
        pillar="Pillar I (HGP)",
        target="h_rep3 = [[1, 4, 0], [0, 1, 4]]",
        replacement="h_rep3 = [[0, 4, 0], [0, 1, 4]]",
    ),
    Mutant(
        name="M07_e6_matrix_corrupted_col",
        pillar="Pillar V (E6)",
        target="e6_a = [6, 3, 61, 36, 10, 63]",
        replacement="e6_a = [7, 3, 61, 36, 10, 63]",
    ),
    Mutant(
        name="M08_e6_product_wrong_exponent",
        pillar="Pillar V (E6)",
        target="e6_m = mm6(e6_a, mm6(e6_b, e6_b))",
        replacement="e6_m = mm6(e6_a, e6_b)",
    ),
]

PROBE_CODE = f"""
import hashlib, json, sys
sys.path.insert(0, sys.argv[1])
from schur_clifford.engine import GF8, GF9, verify_all_pillars
# 1. Check field-inverse & Frobenius axioms
for a in range(1, 8):
    assert GF8.mul_tbl[a][GF8.inv_tbl[a]] == 1
for a in range(8):
    for b in range(8):
        assert GF8.frob_tbl[a ^ b] == (GF8.frob_tbl[a] ^ GF8.frob_tbl[b])
for a in range(1, 9):
    assert GF9.mul_tbl[a][GF9.inv_tbl[a]] == 1
# 2. Check full 5-pillar exact canonical digest
payload = json.dumps(verify_all_pillars(), sort_keys=True, separators=(",", ":")).encode("utf-8")
digest = hashlib.sha256(payload).hexdigest()
assert digest == "{GOLDEN_SHA256}", f"digest mismatch: {{digest}}"
"""


def run_probe(src_dir: pathlib.Path) -> tuple[bool, str]:
    proc = subprocess.run(
        [sys.executable, "-c", PROBE_CODE, str(src_dir)],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    return proc.returncode == 0, (proc.stderr or proc.stdout).strip().splitlines()[-1] if (proc.stderr or proc.stdout).strip() else "ok"


def main() -> int:
    orig_text = ENGINE_SRC.read_text(encoding="utf-8")
    # Baseline check: unmutated source MUST PASS
    ok_base, base_msg = run_probe(ROOT / "src")
    if not ok_base:
        print(f"ERROR: Baseline unmutated probe failed: {base_msg}", file=sys.stderr)
        return 1

    results: list[dict[str, object]] = []
    killed = 0
    with tempfile.TemporaryDirectory(prefix="schur_mutate_") as td:
        tmp_root = pathlib.Path(td)
        for m in MUTANTS:
            if m.target not in orig_text:
                print(f"ERROR: Mutation target not found for {m.name}: {m.target!r}", file=sys.stderr)
                return 1
            pkg_dir = tmp_root / m.name / "schur_clifford"
            pkg_dir.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / "src" / "schur_clifford" / "__init__.py", pkg_dir / "__init__.py")
            mutated_text = orig_text.replace(m.target, m.replacement, 1)
            (pkg_dir / "engine.py").write_bytes(mutated_text.encode("utf-8"))
            survived, detail = run_probe(tmp_root / m.name)
            is_killed = not survived
            if is_killed:
                killed += 1
            results.append(
                {
                    "mutant": m.name,
                    "pillar": m.pillar,
                    "killed": is_killed,
                    "diagnostic": detail,
                }
            )

    summary = {
        "total_mutants": len(MUTANTS),
        "killed": killed,
        "survived": len(MUTANTS) - killed,
        "kill_rate_percent": round(100.0 * killed / len(MUTANTS), 2),
        "results": results,
    }
    print(json.dumps(summary, indent=2))
    return 0 if killed == len(MUTANTS) else 1


if __name__ == "__main__":
    raise SystemExit(main())
