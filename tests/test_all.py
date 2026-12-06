# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Comprehensive verification test suite (Build Standard B03-B14, B17-B18, A08, A23):
  - 6-way differential cross-check (Python, Naive Oracle, C11+x86-64 ASM, C++20, Safe Rust, Zig 0.17)
  - Property-based & metamorphic tests via Hypothesis
  - Negative / falsifiability / boundary tests (each Pillar I-V theorem fails when hypotheses drop)
  - Surgical mutant-killing tests + isolated engine.py mutation harness (scripts/mutate.py)
  - Auxiliary numerical checks (QGTL Fubini-Study/Berry, QRNG, Moonlab WASM, Eshkol AD)
  - Draft 2020-12 repo.yaml schema validation, single-source VERSION parity, citation Jaccard audit,
    zero broken relative markdown links, and Lean hygiene checks
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
import subprocess
import sys
from collections.abc import Callable
from urllib.parse import unquote

import jsonschema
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
    dot_gf5,
    fpow,
    frob_rows,
    gf8_mul_raw,
    matrix_rank,
    nullspace,
    q3_char,
    schur_rank,
    verify_all_pillars,
)

GOLDEN_SHA256 = "ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439"
MD_LINK_RE = re.compile(r"!?\[[^\]]*\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")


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
    ("name", "candidates", "args"),
    [
        ("c11_asm", ["native/c/clifford_ceiling_c11"], ["--json"]),
        ("cpp20", ["native/cpp/schur_tensor_cpp20"], ["--json"]),
        ("rust_safe", ["native/rust/target/release/schur-clifford-rs"], ["--json"]),
        ("zig_0_17", ["native/zig/schur_verifier", "native/zig/schur_verifier_zig"], ["--json"]),
    ],
)
def test_native_engines_match_golden_digest(name: str, candidates: list[str], args: list[str]) -> None:
    ext = ".exe" if sys.platform == "win32" else ""
    exe = next((ROOT / f"{c}{ext}" for c in candidates if (ROOT / f"{c}{ext}").exists()), None)
    if exe is None:
        pytest.skip(f"Native binary {name} not built locally")
    proc = subprocess.run([str(exe)] + args, cwd=str(exe.parent), capture_output=True, text=True, check=True)
    digest = hashlib.sha256(proc.stdout.strip().encode("utf-8")).hexdigest()
    assert digest == GOLDEN_SHA256, f"{name} digest mismatch: {digest} != {GOLDEN_SHA256}"


def test_c11_fuzzer_and_cbmc_harness_pass_if_built() -> None:
    ext = ".exe" if sys.platform == "win32" else ""
    fuzz_exe = ROOT / f"native/c/fuzz_schur{ext}"
    if not fuzz_exe.exists():
        pytest.skip("C11 fuzz_schur binary not built")
    proc = subprocess.run([str(fuzz_exe), "10000"], cwd=str(fuzz_exe.parent), capture_output=True, text=True, check=True)
    payload = json.loads(proc.stdout.strip())
    assert payload["status"] == "ok"
    assert payload["fuzz_iterations"] == 10000

    cbmc_exe = ROOT / f"native/c/cbmc_harness{ext}"
    if cbmc_exe.exists():
        cproc = subprocess.run([str(cbmc_exe)], cwd=str(cbmc_exe.parent), capture_output=True, text=True, check=True)
        cpayload = json.loads(cproc.stdout.strip())
        assert cpayload["cbmc_exhaustive_checks"]["status"] == "ok"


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


def test_q3_star_exact_distance_is_2_erratum_verification() -> None:
    """Independently verify that Q3* over G = Z_4^3 with A = {1,4,16,21} has exact
    CSS distance d_X = d_Z = 2 ([[64, 56, 2]]_5): no weight-1 logical exists, while
    e_0 + e_{(2,2,2)} (index 42) lies in D \\ C_X."""
    a_set = [1, 4, 16, 21]
    chars = [q3_char(g) for g in range(64)]
    cx_gens = [chars[a] for a in a_set]
    assert matrix_rank(cx_gens, GF5) == 4
    # No weight-1 vector in D = C_Z^perp (every check character is nowhere zero)
    for g in range(64):
        assert any(chars[a][g] != 0 for a in a_set)
    # Weight-2 logical operator e_0 + e_{(2,2,2)} (index 2 + 4*2 + 16*2 = 42)
    g222 = 2 + 4 * 2 + 16 * 2
    assert g222 == 42
    w2 = [1 if i in (0, g222) else 0 for i in range(64)]
    assert all(chars[a][0] == 1 and chars[a][g222] == 4 for a in a_set)
    assert all(dot_gf5(chars[a], w2) == 0 for a in a_set)  # w2 in D
    assert all(sum(c) % 5 == 0 for c in cx_gens)
    assert sum(w2) % 5 == 2  # hence w2 not in C_X
    assert matrix_rank(cx_gens + [w2], GF5) == 5

    # Verify linear-factor selection vs non-isolated cubic phase on gamma = 0
    chi0, chi2 = chars[0], chars[2]
    x_sum = [(chi0[i] + chi2[i]) % 5 for i in range(64)]
    assert dot_gf5(chi0, chi0) == 4
    assert dot_gf5(chi0, x_sum) == 4
    f_chi0 = (dot_gf5(chi0, chi0) * dot_gf5(chi0, chi0)) % 5
    f_sum = (dot_gf5(x_sum, x_sum) * dot_gf5(chi0, x_sum)) % 5
    assert f_chi0 == 1 and f_sum == 2 and f_chi0 != f_sum


def test_gf8_trace_phase_character_distinction() -> None:
    """Verify over F_8 = F_2[a]/(a^3+a+1) that Tr(a * x^7) == 0 identically (since Tr(a)=0),
    whereas T3b's F(x) = sum x_i^7 satisfies Tr(diff3 F(d1, a*d1, d2)) == 1 != 0."""
    def tr8(x: int) -> int:
        return int(x ^ GF8.frob_tbl[x] ^ GF8.frob_tbl[GF8.frob_tbl[x]])

    assert tr8(2) == 0
    assert all(tr8(GF8.mul_tbl[2][fpow(GF8, x, 7)]) == 0 for x in range(8))
    assert tr8(1) == 1
    d1 = F8_12_D[1]
    ad1 = [GF8.mul_tbl[2][v] for v in d1]
    d2 = F8_12_D[2]

    def f7(vec: list[int]) -> int:
        acc = 0
        for v in vec:
            acc ^= fpow(GF8, v, 7)
        return acc

    def vadd(u: list[int], v: list[int]) -> list[int]:
        return [a ^ b for a, b in zip(u, v, strict=False)]

    diff3 = (
        f7(vadd(vadd(d1, ad1), d2))
        ^ f7(vadd(d1, ad1))
        ^ f7(vadd(d1, d2))
        ^ f7(vadd(ad1, d2))
        ^ f7(d1)
        ^ f7(ad1)
        ^ f7(d2)
    )
    assert diff3 == 1
    assert tr8(diff3) == 1


def test_char3_cubic_defect_counterexample_and_diff4_identity() -> None:
    """Verify (1) over F_3, affine-linear D on F_3^2 with constant C_X has
    dim(D*D*D) > dim(C_X*D*D) yet r^{odot 3} = r in D forces F_alpha^{(3)}|_D == 0
    for every alpha in A_3; and (2) the corrected 4th-difference identity
    Delta^4 f(u,v,w,z) = Delta^3 f(u+z,v,w) - Delta^3 f(u,v,w) - Delta^3 f(z,v,w)
    vanishes on f(x) = x^3 over F_5 at (0,1,1,1), whereas omitting -Delta^3 f(z,v,w) gives 1."""
    # (1) Characteristic-3 counterexample over F_3^2 (9 points)
    pts = [(x, y) for x in range(3) for y in range(3)]
    d_basis = [
        [1 for _ in pts],
        [x for x, _ in pts],
        [y for _, y in pts],
    ]
    cx_dd = [
        [(u[i] * v[i]) % 3 for i in range(9)]
        for u in d_basis
        for v in d_basis
    ]
    ddd = [
        [(u[i] * v[i] * w[i]) % 3 for i in range(9)]
        for u in d_basis
        for v in d_basis
        for w in d_basis
    ]
    # Exact rank mod 3 via Gaussian elimination
    def rank_mod3(rows: list[list[int]]) -> int:
        mat = [r[:] for r in rows]
        r_idx = 0
        for col in range(9):
            piv = next((i for i in range(r_idx, len(mat)) if mat[i][col] % 3 != 0), None)
            if piv is None:
                continue
            mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
            inv = 1 if mat[r_idx][col] % 3 == 1 else 2
            mat[r_idx] = [(v * inv) % 3 for v in mat[r_idx]]
            for i in range(len(mat)):
                if i != r_idx and mat[i][col] % 3 != 0:
                    f = mat[i][col] % 3
                    mat[i] = [(mat[i][j] - f * mat[r_idx][j]) % 3 for j in range(9)]
            r_idx += 1
        return r_idx

    assert rank_mod3(cx_dd) == 6
    assert rank_mod3(ddd) == 8  # includes x^2*y outside deg<=2
    # Yet every coordinatewise cube of any r in D equals r itself (t^3 == t mod 3)
    cubes = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                r = [(a + b * x + c * y) % 3 for x, y in pts]
                r3 = [pow(t, 3, 3) for t in r]
                assert r3 == r
                cubes.append(r3)
    assert rank_mod3(cubes) == 3
    assert rank_mod3(cx_dd + cubes) == rank_mod3(cx_dd)

    # (2) 4th-difference identity on f(x) = x^3 over F_5 at (u,v,w,z) = (0,1,1,1)
    def f3(x: int) -> int:
        return pow(x % 5, 3, 5)

    def d3(fn: Callable[[int], int], u: int, v: int, w: int) -> int:
        return (
            fn(u + v + w)
            - fn(u + v)
            - fn(u + w)
            - fn(v + w)
            + fn(u)
            + fn(v)
            + fn(w)
            - fn(0)
        ) % 5

    u, v, w, z = 0, 1, 1, 1
    # Uncorrected expression omits -d3(f3, z, v, w) and yields 1 != 0
    assert (d3(f3, u + z, v, w) - d3(f3, u, v, w)) % 5 == 1
    # Corrected expression matches d3(x -> f(x+z) - f(x), u, v, w) == 0
    d4_iter = d3(lambda x: (f3(x + z) - f3(x)) % 5, u, v, w)
    d4_expanded = (d3(f3, u + z, v, w) - d3(f3, u, v, w) - d3(f3, z, v, w)) % 5
    assert d4_iter == 0
    assert d4_expanded == 0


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
    h_zcol = [[0, 1, 4], [0, 1, 1]]
    assert schur_rank(h_zcol, h_zcol, GF5) < 3


def test_mutant_gf8_wrong_irreducible_polynomial_is_killed() -> None:
    """Surgical negative check: reducible 0x0F (x^3+x^2+x+1) has zero-divisors (3 * 5 == 0)."""
    def mutant_gf8_mul(a: int, b: int) -> int:
        acc = 0
        for _ in range(3):
            if b & 1:
                acc ^= a
            b >>= 1
            a <<= 1
            if a & 8:
                a ^= 0x0F
        return acc & 7

    assert mutant_gf8_mul(3, 5) == 0
    assert gf8_mul_raw(3, 5) != 0


def test_mutant_corrupted_f8_codeword_breaks_css_preservation() -> None:
    """Perturbing a single entry of F8_12_D lifts Frobenius rank from 11 to 12."""
    mutated = [row[:] for row in F8_12_D]
    mutated[1][0] ^= 1
    assert schur_rank(mutated, frob_rows(mutated, GF8), GF8) == 12


def test_isolated_code_mutation_harness_kills_all_mutants() -> None:
    """B13 real code-mutation test: 8/8 surgical mutations of src/schur_clifford/engine.py MUST be killed."""
    proc = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "mutate.py")],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    report = json.loads(proc.stdout)
    assert report["total_mutants"] == 8
    assert report["killed"] == 8
    assert report["survived"] == 0


# ---------------------------------------------------------------------------
# 5. Auxiliary Numerical Checks, Governance, Schema, Version & Links (B20, A01-B45)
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


def test_citation_audit_zero_retractions_and_title_jaccard() -> None:
    audit = ROOT / "results" / "citation_audit.json"
    if not audit.exists():
        pytest.skip("citation_audit.json not generated yet")
    data = json.loads(audit.read_text(encoding="utf-8"))
    assert data["retracted_count"] == 0
    assert data["lookup_errors"] == 0
    assert data["total_entries"] >= 17
    if data.get("min_title_jaccard") is not None:
        assert data["min_title_jaccard"] >= 0.70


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


def test_repo_yaml_validates_against_draft2020_12_schema() -> None:
    schema = json.loads((ROOT / "repo-standard.schema.json").read_text(encoding="utf-8"))
    doc = yaml.safe_load((ROOT / "repo.yaml").read_text(encoding="utf-8"))
    jsonschema.validate(instance=doc, schema=schema)
    assert doc["name"] == "schur-clifford-frontier"
    assert doc["owner"] == "0thernes"
    assert doc["standard"] == "1.2.0"


def test_single_version_source_consistency() -> None:
    """A08 & Playbook #39: VERSION must match pyproject.toml, CITATION.cff, Cargo.toml,
    lean/lakefile.toml, formalization.yaml, CHANGELOG.md, and paper/main.tex."""
    ver = (ROOT / "VERSION").read_text(encoding="utf-8").strip()
    assert re.fullmatch(r"\d+\.\d+\.\d+", ver)
    assert f'version = "{ver}"' in (ROOT / "pyproject.toml").read_text(encoding="utf-8")
    assert f'version = "{ver}"' in (ROOT / "native" / "rust" / "Cargo.toml").read_text(encoding="utf-8")
    assert f'version = "{ver}"' in (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")
    cff = yaml.safe_load((ROOT / "CITATION.cff").read_text(encoding="utf-8"))
    assert str(cff["version"]) == ver
    fyaml = yaml.safe_load((ROOT / "formalization.yaml").read_text(encoding="utf-8"))
    assert str(fyaml["version"]) == "v0.4"
    assert str(fyaml["release_version"]) == ver
    for field in ("authors", "responsible_maintainers"):
        people = fyaml["project"][field]
        assert any(
            person["name"] == "Alexander Stephen Donahue"
            and person["orcid"] == "0009-0006-8168-9648"
            and person["github"] == "0thernes"
            for person in people
        )
    assert len(fyaml["status"]["main_results"]) == 20
    changelog = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
    assert re.search(rf"^## \[?v?{re.escape(ver)}\]?", changelog, re.M)
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    assert f"Version {ver}" in tex


def test_zero_broken_relative_markdown_links() -> None:
    """Every relative markdown link across root & docs/ must resolve to an existing file or directory."""
    broken: list[str] = []
    md_files = list(ROOT.glob("*.md")) + list((ROOT / "docs").rglob("*.md")) + list((ROOT / "examples").glob("*.md"))
    for md in md_files:
        text = re.sub(r"```.*?```", "", md.read_text(encoding="utf-8"), flags=re.S)
        for m in MD_LINK_RE.finditer(text):
            href = m.group(1).strip()
            if href.startswith(("http://", "https://", "mailto:", "#")):
                continue
            target_part = unquote(href.split("#", 1)[0])
            if not target_part:
                continue
            resolved = (md.parent / target_part).resolve()
            if not resolved.exists():
                broken.append(f"{md.relative_to(ROOT).as_posix()} -> {href}")
    assert broken == [], "\n".join(broken)
