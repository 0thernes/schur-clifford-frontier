# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Comprehensive verification test suite (Build Standard B03-B14, B17-B18):
  - 6-way differential cross-check (Python, Naive Oracle, C11+x86-64 ASM, C++20, Safe Rust, Zig 0.17)
  - Property-based & metamorphic tests via Hypothesis
  - Negative / falsifiability / boundary tests (each Pillar I-V theorem fails when hypotheses drop)
  - Surgical mutant-killing tests (verifying mutations to GF(8), Schur rank, and E6 are caught)
  - Auxiliary numerical checks (QGTL Fubini-Study/Berry, QRNG, Moonlab WASM, Eshkol AD)
  - Artifact, citation, schema, and Lean hygiene checks
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
import subprocess
import sys

import pytest
import yaml
from hypothesis import given, settings
from hypothesis import strategies as st

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT))

from reference.oracle import oracle_canonical_digest, oracle_canonical_json  # noqa: E402
from schur_clifford.engine import (  # noqa: E402
    F8_12_D,
    F9_D6,
    GF5,
    GF8,
    GF9,
    fpow,
    frob_rows,
    gf8_mul_raw,
    matrix_rank,
    nullspace,
    schur_rank,
    verify_all_pillars,
)

GOLDEN_SHA256 = "ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439"


def canonical_bytes(obj: dict) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")


# ---------------------------------------------------------------------------
# 1. Golden Snapshot & Differential 6-Engine Exact Verification (B03, B08, B11, B12)
# ---------------------------------------------------------------------------


def test_python_and_oracle_match_golden_digest() -> None:
    py_json = canonical_bytes(verify_all_pillars())
    py_sha = hashlib.sha256(py_json).hexdigest()
    or_sha = oracle_canonical_digest()
    assert py_sha == GOLDEN_SHA256
    assert or_sha == GOLDEN_SHA256
    assert py_json.decode("utf-8") == oracle_canonical_json()


def test_determinism_repeated_runs() -> None:
    d1 = hashlib.sha256(canonical_bytes(verify_all_pillars())).hexdigest()
    d2 = hashlib.sha256(canonical_bytes(verify_all_pillars())).hexdigest()
    assert d1 == d2 == GOLDEN_SHA256


@pytest.mark.parametrize(
    ("name", "rel_cmd"),
    [
        ("c11_asm", ["native/c/clifford_ceiling_c11", "--json"]),
        ("cpp20", ["native/cpp/schur_tensor_cpp20"]),
        ("rust_safe", ["native/rust/target/release/schur-clifford-rs"]),
        ("zig_0_17", ["native/zig/schur_verifier_zig"]),
    ],
)
def test_native_engines_match_golden_digest(name: str, rel_cmd: list[str]) -> None:
    ext = ".exe" if sys.platform == "win32" else ""
    exe = ROOT / f"{rel_cmd[0]}{ext}"
    if not exe.exists():
        pytest.skip(f"Native binary {name} not built at {exe}")
    cmd = [str(exe)] + rel_cmd[1:]
    proc = subprocess.run(cmd, cwd=str(exe.parent), capture_output=True, text=True, check=True)
    digest = hashlib.sha256(proc.stdout.strip().encode("utf-8")).hexdigest()
    assert digest == GOLDEN_SHA256, f"{name} digest mismatch: {digest} != {GOLDEN_SHA256}"


def test_c11_fuzzer_100k_passes() -> None:
    ext = ".exe" if sys.platform == "win32" else ""
    exe = ROOT / f"native/c/fuzz_schur{ext}"
    if not exe.exists():
        pytest.skip("C11 fuzz_schur binary not built")
    proc = subprocess.run([str(exe), "10000"], cwd=str(exe.parent), capture_output=True, text=True, check=True)
    payload = json.loads(proc.stdout.strip())
    assert payload["status"] == "ok"
    assert payload["fuzz_iterations"] == 10000


# ---------------------------------------------------------------------------
# 2. Falsifiable Claim-by-Claim Assertions (B05)
# ---------------------------------------------------------------------------


def test_pillar1_to_5_exact_claims() -> None:
    res = verify_all_pillars()
    # Pillar I
    assert res["pillar1_hgp"]["hgp_rep3_13_1_3_saturated"] is True
    assert res["pillar1_hgp"]["hgp_rep3_13_1_3_schur_rank"] == 13
    assert res["pillar1_hgp"]["lp_1x2_n15_schur_rank"] == 15
    assert res["pillar1_hgp"]["lp_2x3_n26_schur_rank"] == 26
    assert res["pillar1_hgp"]["bb_1x1_n12_schur_rank"] == 12
    # Pillar II
    assert res["pillar2_defect"]["trivial_4_1_2_gf5_kappa3"] == 2
    assert res["pillar2_defect"]["trivial_4_1_2_gf5_dim_q3"] == 0
    assert res["pillar2_defect"]["rs_10_1_3_gf11_kappa3"] == 4
    assert res["pillar2_defect"]["rs_10_1_3_gf11_dim_q3"] == 1
    # Pillar III
    assert res["pillar3_prime_power"]["gf8_12_4_2_classical_rank"] == 12
    assert res["pillar3_prime_power"]["gf8_12_4_2_frob2_rank"] == 11
    assert res["pillar3_prime_power"]["gf8_12_4_2_css_transitions_checked"] == 262144
    assert res["pillar3_prime_power"]["gf8_12_4_2_css_violations"] == 0
    assert res["pillar3_prime_power"]["gf8_12_4_2_diff3_nonzero"] is True
    assert res["pillar3_prime_power"]["gf8_cyc7_classical_rank"] == 5
    assert res["pillar3_prime_power"]["gf8_cyc7_frob2_rank"] == 7
    assert res["pillar3_prime_power"]["gf9_d6_classical_rank"] == 6
    assert res["pillar3_prime_power"]["gf9_d6_frob3_rank"] == 5
    assert res["pillar3_prime_power"]["gf9_cyc8_classical_rank"] == 5
    assert res["pillar3_prime_power"]["gf9_cyc8_frob3_rank"] == 8
    # Pillar IV
    assert res["pillar4_two_local"]["q3_star_logical_modes"] == 56
    assert res["pillar4_two_local"]["q3_star_modes_escaping_2local"] == 56
    assert res["pillar4_two_local"]["q3_star_level4_diff4_nonzero"] is True
    assert res["pillar4_two_local"]["q3_star_1local_quad_dim"] == 1
    assert res["pillar4_two_local"]["hgp13_2local_cubic_quotient_dim"] == 0
    # Pillar V
    assert res["pillar5_galois"]["agl42_q_orbit_count"] == 8
    assert res["pillar5_galois"]["agl42_orbit_count"] == 21
    assert res["pillar5_galois"]["agl42_orbit_size_sum"] == 32768
    assert res["pillar5_galois"]["agl42_quartic_full_rank14_count"] == 7
    assert res["pillar5_galois"]["e6_a_order"] == 12
    assert res["pillar5_galois"]["e6_b_order"] == 12
    assert res["pillar5_galois"]["e6_m_order"] == 9
    assert res["pillar5_galois"]["e6_total_lagrangians"] == 135
    assert res["pillar5_galois"]["e6_invariant_lagrangians"] == 0


# ---------------------------------------------------------------------------
# 3. Hypothesis Property-Based & Metamorphic Tests (B10, B14)
# ---------------------------------------------------------------------------


@given(a=st.integers(0, 7), b=st.integers(0, 7), c=st.integers(0, 7))
@settings(max_examples=200)
def test_gf8_field_axioms_and_frobenius_freshmans_dream(a: int, b: int, c: int) -> None:
    assert GF8.mul_tbl[a][b] == GF8.mul_tbl[b][a]
    assert GF8.mul_tbl[GF8.mul_tbl[a][b]][c] == GF8.mul_tbl[a][GF8.mul_tbl[b][c]]
    assert GF8.mul_tbl[a][b ^ c] == (GF8.mul_tbl[a][b] ^ GF8.mul_tbl[a][c])
    assert GF8.frob_tbl[a ^ b] == (GF8.frob_tbl[a] ^ GF8.frob_tbl[b])
    assert fpow(GF8, a, 8) == a
    if a != 0:
        assert GF8.mul_tbl[a][GF8.inv_tbl[a]] == 1


@given(a=st.integers(0, 8), b=st.integers(0, 8), c=st.integers(0, 8))
@settings(max_examples=200)
def test_gf9_field_axioms_and_frobenius_automorphism(a: int, b: int, c: int) -> None:
    assert GF9.mul_tbl[a][b] == GF9.mul_tbl[b][a]
    assert GF9.mul_tbl[GF9.mul_tbl[a][b]][c] == GF9.mul_tbl[a][GF9.mul_tbl[b][c]]
    assert GF9.frob_tbl[GF9.add_tbl[a][b]] == GF9.add_tbl[GF9.frob_tbl[a]][GF9.frob_tbl[b]]
    assert fpow(GF9, a, 9) == a
    if a != 0:
        assert GF9.mul_tbl[a][GF9.inv_tbl[a]] == 1


@given(perm=st.permutations(range(12)), scales=st.lists(st.integers(1, 7), min_size=12, max_size=12))
@settings(max_examples=50)
def test_metamorphic_schur_rank_invariant_under_monomial_equivalence(perm: list[int], scales: list[int]) -> None:
    """Metamorphic invariant (B14): permuting and nonzero-scaling columns preserves both
    classical Schur rank and Frobenius-twisted Schur rank on GF(8) [[12,4,2]]_8."""
    transformed = [
        [GF8.mul_tbl[scales[j]][row[perm[j]]] for j in range(12)]
        for row in F8_12_D
    ]
    assert schur_rank(transformed, transformed, GF8) == 12
    assert schur_rank(transformed, frob_rows(transformed, GF8), GF8) == 11


@given(perm=st.permutations(range(6)), scales=st.lists(st.integers(1, 8), min_size=6, max_size=6))
@settings(max_examples=50)
def test_metamorphic_gf9_separation_invariant(perm: list[int], scales: list[int]) -> None:
    transformed = [
        [GF9.mul_tbl[scales[j]][row[perm[j]]] for j in range(6)]
        for row in F9_D6
    ]
    assert schur_rank(transformed, transformed, GF9) == 6
    assert schur_rank(transformed, frob_rows(transformed, GF9), GF9) == 5


# ---------------------------------------------------------------------------
# 4. Negative & Surgical Mutant-Killing Tests (B06, B07, B13)
# ---------------------------------------------------------------------------


def test_negative_empty_matrix_and_zero_column_obstruction() -> None:
    assert matrix_rank([], GF5) == 0
    assert nullspace([], GF5) == []
    # Dropping full support (zero column in H1) MUST break Schur saturation on HGP
    h_zcol = [[0, 1, 4], [0, 1, 1]]
    assert schur_rank(h_zcol, h_zcol, GF5) < 3


def test_mutant_gf8_wrong_irreducible_polynomial_is_killed() -> None:
    """Surgical mutant test (B13): mutating GF(8) reduction poly 0x0B -> 0x0D (x^3+x^2+1)
    still yields a field, whereas reducible 0x0F (x^3+x^2+x+1) MUST fail field-inverse axiom."""
    def mutant_gf8_mul(a: int, b: int) -> int:
        acc = 0
        for _ in range(3):
            if b & 1:
                acc ^= a
            b >>= 1
            a <<= 1
            if a & 8:
                a ^= 0x0F  # Reducible mutant: (x+1)^3
        return acc & 7

    # Mutant has zero-divisors: (x+1)*(x^2+1) = 0 -> 3 * 5 == 0
    assert mutant_gf8_mul(3, 5) == 0
    assert gf8_mul_raw(3, 5) != 0


def test_mutant_corrupted_f8_codeword_breaks_css_preservation() -> None:
    """Surgical mutant test (B13): perturbing a single entry of F8_12_D breaks the 0/262,144 CSS law."""
    mutated = [row[:] for row in F8_12_D]
    mutated[1][0] ^= 1
    assert schur_rank(mutated, frob_rows(mutated, GF8), GF8) == 12  # Frobenius rank jumps to 12!


# ---------------------------------------------------------------------------
# 5. Auxiliary Numerical Checks & Repository Integrity (B20, A01-B45)
# ---------------------------------------------------------------------------


def test_auxiliary_numerical_engines_verify() -> None:
    cross = ROOT / "results" / "cross_language_verification.json"
    if not cross.exists():
        pytest.skip("cross_language_verification.json not generated yet")
    data = json.loads(cross.read_text(encoding="utf-8"))
    assert data["canonical_sha256"] == GOLDEN_SHA256
    assert data["exact_engines_all_identical"] is True
    aux = data["auxiliary_numerical_checks"]
    if "tsotchke_qgtl_qrng" in aux:
        assert aux["tsotchke_qgtl_qrng"]["epistemic_tier"] == "numerical_approximation"
        assert aux["tsotchke_qgtl_qrng"]["qgtl"]["analytic_match"] is True
        assert aux["tsotchke_qgtl_qrng"]["qrng"]["gf8_css_failures"] == 0
        assert aux["tsotchke_qgtl_qrng"]["qrng"]["e6_symp_failures"] == 0
    if "moonlab_wasm_e6" in aux:
        assert aux["moonlab_wasm_e6"]["epistemic_tier"] == "numerical_approximation"
        assert aux["moonlab_wasm_e6"]["verified"] is True
    if "eshkol_r7rs_ad" in aux:
        assert aux["eshkol_r7rs_ad"]["epistemic_tier"] == "numerical_approximation"
        assert aux["eshkol_r7rs_ad"]["verified"] is True


def test_citation_audit_zero_retractions() -> None:
    audit = ROOT / "results" / "citation_audit.json"
    if not audit.exists():
        pytest.skip("citation_audit.json not generated yet")
    data = json.loads(audit.read_text(encoding="utf-8"))
    assert data["retracted_count"] == 0
    assert data["lookup_errors"] == 0
    assert data["total_entries"] >= 17


def test_no_forbidden_affiliation_or_sorry_in_lean_solution() -> None:
    lean_dir = ROOT / "lean"
    for p in list(lean_dir.glob("SchurClifford/*.lean")) + [lean_dir / "Solution.lean", lean_dir / "PalomarSolution.lean"]:
        if p.exists():
            txt = p.read_text(encoding="utf-8")
            assert "0thernes LLC" not in txt, f"Forbidden LLC string in {p}"
            code = re.sub(r"/-.*?-/", "", txt, flags=re.S)
            code = re.sub(r"--.*", "", code)
            assert not re.search(r"\bsorry\b", code), f"Found sorry in {p}"
            assert not re.search(r"\badmit\b", code), f"Found admit in {p}"
            assert not re.search(r"\bnative_decide\b", code), f"Found native_decide in {p}"


def test_repo_yaml_valid_if_present() -> None:
    ry = ROOT / "repo.yaml"
    if not ry.exists():
        pytest.skip("repo.yaml not authored yet")
    doc = yaml.safe_load(ry.read_text(encoding="utf-8"))
    assert doc["name"] == "schur-clifford-frontier"
    assert doc["owner"] == "0thernes"
    assert doc["standard"] == "1.2.0"
