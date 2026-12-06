# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Build the WCAG 2.2 AA interactive observatory and searchable Lean 4 Blueprint
dependency graph in site/index.html and site/blueprint/index.html for GitHub Pages.
"""

from __future__ import annotations

import json
import pathlib
import shutil

ROOT = pathlib.Path(__file__).resolve().parents[1]
SITE = ROOT / "site"
BP = SITE / "blueprint"

NODES = [
    ("Core", "Core.lean", "CRing, CField, checkPow2, countPow2, StrictCSSPreserving, IsDegLe2, diff3", 0, 2, []),
    ("T1a", "Pillar1HGP.lean", "t1a_hgp_block1_basis_saturation (First-block saturation: H1 no-zero-col + ker H2 support)", 1, 0, ["Core"]),
    ("T1b", "Pillar1HGP.lean", "t1b_hgp_full_schur_saturation (Both-block saturation: + H2 full row rank)", 2, 0, ["T1a"]),
    ("T1c", "Pillar1HGP.lean", "t1c_hgp_rep3_13_1_3_saturated (HGP [[13,1,3]]_5)", 3, 0, ["T1b"]),
    ("T1d", "Pillar1HGP.lean", "t1d_hgp_sharpness_obstructions (3 sharp counterexamples incl. H_dup)", 3, 1, ["Core"]),
    ("T2a", "Pillar2Defect.lean", "t2a_schur_defect_auto_css_promotion (Universal auto-CSS)", 1, 1, ["Core"]),
    ("T2b", "Pillar2Defect.lean", "t2b_cubic_defect_logical_nonclifford (6*F != 0 -> ¬IsDegLe2)", 2, 1, ["T2a"]),
    ("T2c", "Pillar2Defect.lean", "t2c_defect_trivial_vs_nontrivial_separation (Two examples: [[4,1,2]]_5 vs RS10)", 3, 2, ["T2b"]),
    ("T3a", "Pillar3PrimePower.lean", "t3a_gf8_frobenius_schur_ceiling (Full CX support + GF(8) Frob sat -> IsDegLe2)", 1, 2, ["Core"]),
    ("T3b", "Pillar3PrimePower.lean", "t3b_gf8_classical_saturated_nonclifford_refutation ([[12,4,2]]_8)", 2, 2, ["Core"]),
    ("T3c", "Pillar3PrimePower.lean", "t3c_gf8_reverse_separation_cyc7 (Cyclic-7 reverse sep.)", 2, 3, ["T3a"]),
    ("T3d", "Pillar3PrimePower.lean", "t3d_gf9_disjunction_ceiling_and_separation (Full CX support + GF(9) disjunction)", 3, 3, ["Core"]),
    ("T4a", "Pillar4TwoLocal.lean", "t4a_universal_2local_level3_escape_and_addressability (Conditional CSS + witness-gated ¬IsDegLe2)", 1, 3, ["Core"]),
    ("T4b", "Pillar4TwoLocal.lean", "t4b_universal_2local_level4_escape (Conditional CSS + witness-gated ¬IsDegLe3)", 1, 4, ["Core"]),
    ("T4Q3", "Pillar4TwoLocal.lean", "t4a_q3_star_all_56_modes_escape (56/56 linear-factor modes on Q3* = [[64,56,2]]_5)", 2, 4, ["T4a", "T4b"]),
    ("T4c", "Pillar4TwoLocal.lean", "t4c_1local_addressability_and_3copy_ccz_nogo (Coord. trilinear on CXxDxD & Q3* weighted-square)", 3, 4, ["Core"]),
    ("T4d", "Pillar4TwoLocal.lean", "t4d_hgp13_2local_cubic_rigidity (dim Q3^(2) = 0 on HGP13)", 3, 5, ["Core"]),
    ("T5a", "Pillar5Galois.lean", "t5a_agl42_21_orbit_collapse (Bijective aglGen + direct AglEquiv 21-rep reduction / 32,768 pairs)", 1, 5, ["Core"]),
    ("T5b", "Pillar5Galois.lean", "t5b_quartic_universal_full_rank_14 (Rank-14 checks on 7 explicit quartic rep inputs)", 2, 5, ["T5a"]),
    ("T5c", "Pillar5Galois.lean", "t5c_rank2_stabilizer_hyperplane (Formalized auxiliary binary hyperplane lemma)", 1, 6, ["Core"]),
    ("T5d", "Pillar5Galois.lean", "t5d_e6_sp6_f2_irreducibility (No proper invariant subspace of F_2^6)", 2, 6, ["Core"]),
    ("NV", "NonVacuity.lean", "7 explicit hypothesis-inhabitation witnesses (every universal bundle)", 4, 2, ["T1b", "T2b", "T3a", "T3d", "T4Q3", "T4c", "T5c"]),
    ("ADV", "AdversarialTests.lean", "6 explicit false-variant refutations (Pillars I-V)", 4, 4, ["T1d", "T2c", "T3b", "T4c", "T5d"]),
]


def build_svg() -> str:
    col_x = {0: 80, 1: 280, 2: 500, 3: 720, 4: 940}
    row_y = {i: 70 + i * 82 for i in range(7)}
    pos = {nid: (col_x[c], row_y[r]) for nid, _, _, c, r, _ in NODES}

    edges: list[str] = []
    for nid, _, _, _, _, deps in NODES:
        x2, y2 = pos[nid]
        for dep in deps:
            x1, y1 = pos[dep]
            edges.append(
                f'<line x1="{x1 + 78}" y1="{y1}" x2="{x2 - 78}" y2="{y2}" '
                f'stroke="#64748b" stroke-width="1.6" marker-end="url(#arrow)" opacity="0.72"/>'
            )

    boxes: list[str] = []
    for nid, mod, desc, _, _, _ in NODES:
        x, y = pos[nid]
        fill = "#0f766e" if nid not in ("NV", "ADV") else "#7c3aed"
        if nid == "Core":
            fill = "#1d4ed8"
        boxes.append(
            f'<g class="bp-node" data-id="{nid}" data-search="{nid.lower()} {mod.lower()} {desc.lower()}" tabindex="0" role="button" aria-label="{nid}: {desc}">'
            f'<rect x="{x - 78}" y="{y - 26}" width="156" height="52" rx="10" fill="{fill}" stroke="#e2e8f0" stroke-width="1.5"/>'
            f'<text x="{x}" y="{y - 4}" text-anchor="middle" fill="#ffffff" font-family="monospace" font-size="13" font-weight="700">{nid}</text>'
            f'<text x="{x}" y="{y + 14}" text-anchor="middle" fill="#e2e8f0" font-family="system-ui,sans-serif" font-size="10">{mod.replace(".lean","")}</text>'
            f'<title>{nid} ({mod}): {desc}</title></g>'
        )

    return (
        '<svg id="blueprint-svg" viewBox="0 0 1060 630" width="100%" role="img" aria-label="Lean 4.35.0 Blueprint Dependency Graph">'
        '<defs><marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">'
        '<path d="M 0 1 L 10 5 L 0 9 z" fill="#64748b"/></marker></defs>'
        + "".join(edges)
        + "".join(boxes)
        + "</svg>"
    )


def main() -> int:
    SITE.mkdir(parents=True, exist_ok=True)
    BP.mkdir(parents=True, exist_ok=True)
    (SITE / "figures").mkdir(parents=True, exist_ok=True)

    for png in (ROOT / "docs" / "media").glob("*.png"):
        shutil.copy2(png, SITE / "figures" / png.name)

    certs = json.loads((ROOT / "data" / "canonical_certificates.json").read_text(encoding="utf-8"))
    cross = json.loads((ROOT / "results" / "cross_language_verification.json").read_text(encoding="utf-8"))
    digest = cross["canonical_sha256"]

    bp_rows = "\n".join(
        f'<tr data-search="{nid.lower()} {mod.lower()} {desc.lower()}">'
        f"<td><code>{nid}</code></td><td><code>lean/SchurClifford/{mod}</code></td>"
        f"<td>{desc}</td><td><span class='badge ok'>Lean 4.35.0 Kernel-Checked</span></td></tr>"
        for nid, mod, desc, _, _, _ in NODES
    )

    common_css = """
    :root { --bg:#0b1220; --card:#131c31; --fg:#f1f5f9; --muted:#94a3b8; --accent:#38bdf8; --ok:#10b981; --border:#24324d; }
    * { box-sizing:border-box; }
    body { margin:0; font-family:system-ui,-apple-system,Segoe UI,Roboto,sans-serif; background:var(--bg); color:var(--fg); line-height:1.6; }
    a { color:var(--accent); }
    header, main, footer { max-width:1120px; margin:0 auto; padding:1.25rem 1.5rem; }
    .hero { background:linear-gradient(135deg,#0f172a,#1e293b); border:1px solid var(--border); border-radius:16px; padding:2rem; margin-top:1rem; }
    .grid { display:grid; grid-template-columns:repeat(auto-fit,minmax(220px,1fr)); gap:1rem; margin:1.5rem 0; }
    .card { background:var(--card); border:1px solid var(--border); border-radius:12px; padding:1.1rem; }
    .kpi { font-size:1.75rem; font-weight:700; color:var(--accent); font-family:monospace; }
    .badge { display:inline-block; padding:0.18rem 0.55rem; border-radius:999px; font-size:0.78rem; font-weight:600; }
    .badge.ok { background:#064e3b; color:#a7f3d0; }
    .badge.num { background:#451a03; color:#fde68a; }
    table { width:100%; border-collapse:collapse; margin:1rem 0; font-size:0.92rem; }
    th, td { border-bottom:1px solid var(--border); padding:0.65rem 0.75rem; text-align:left; vertical-align:top; }
    th { background:#0f172a; color:#cbd5e1; }
    img.fig { max-width:100%; height:auto; border-radius:8px; background:#ffffff; padding:8px; border:1px solid var(--border); }
    input[type=search] { width:100%; max-width:460px; padding:0.6rem 0.9rem; border-radius:8px; border:1px solid var(--border); background:#0f172a; color:var(--fg); font-size:0.95rem; }
    nav a { margin-right:1.25rem; font-weight:600; text-decoration:none; }
    .skip { position:absolute; left:-9999px; } .skip:focus { left:1rem; top:1rem; background:#0284c7; color:#fff; padding:0.5rem 1rem; border-radius:6px; }
    """

    index_html = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width,initial-scale=1"/>
<title>Breaking and Mapping the Clifford Ceiling — Verified Observatory</title>
<style>{common_css}</style>
</head>
<body>
<a class="skip" href="#main">Skip to main content</a>
<header>
  <nav aria-label="Primary">
    <a href="./index.html">Observatory</a>
    <a href="./blueprint/index.html">Lean 4 Blueprint</a>
    <a href="https://github.com/0thernes/schur-clifford-frontier">GitHub Repository</a>
    <a href="https://orcid.org/0009-0006-8168-9648">ORCID 0009-0006-8168-9648</a>
  </nav>
</header>
<main id="main">
  <section class="hero">
    <span class="badge ok">Zero-Mathlib Lean 4.35.0</span>
    <span class="badge ok">6-Engine Bit-for-Bit SHA-256 Verified</span>
    <span class="badge num">Research Preprint (Unrefereed)</span>
    <h1>Breaking and Mapping the Clifford Ceiling</h1>
    <p>Conditional HGP Schur Saturation (OP1(a) partial progress), Prime-Power Frobenius Obstructions, Two-Local Escape on Q₃* = [[64,56,2]]₅, and a Finite 21-Representative AGL(4,2) Cocycle Reduction.</p>
    <p><strong>Author:</strong> Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)</p>
    <p><strong>Golden 6-Engine Canonical SHA-256:</strong> <code>{digest}</code></p>
  </section>

  <section aria-label="Key Certified Metrics" class="grid">
    <div class="card"><div class="kpi">20 + 13</div><div>20 Headline Theorems + 7 Non-Vacuity + 6 Adversarial Refutations (Lean 4.35.0)</div></div>
    <div class="card"><div class="kpi">6 / 6</div><div>Exact Engines Matching Bit-for-Bit (C11+ASM, C++20, Safe Rust, Zig 0.17, Python, Oracle)</div></div>
    <div class="card"><div class="kpi">{certs['pillar3_prime_power']['gf8_12_4_2_css_violations']} / {certs['pillar3_prime_power']['gf8_12_4_2_css_transitions_checked']:,}</div><div>CSS Violations on Refutation #1 [[12,4,2]]₈ (Classical Rank 12, Frobenius Rank 11)</div></div>
    <div class="card"><div class="kpi">{certs['pillar4_two_local']['q3_star_modes_escaping_2local']} / {certs['pillar4_two_local']['q3_star_logical_modes']}</div><div>Linear-Factor-Selected Logical Modes Escaping via 2-Local Phases on Q₃* = [[64,56,2]]₅</div></div>
    <div class="card"><div class="kpi">{certs['pillar5_galois']['agl42_orbit_count']} Reps</div><div>Finite 21-Representative Reduction (Table Sum {certs['pillar5_galois']['agl42_orbit_size_sum']:,}; 7 Quartic Reps Rank 14)</div></div>
    <div class="card"><div class="kpi">{certs['pillar5_galois']['e6_invariant_lagrangians']} / {certs['pillar5_galois']['e6_total_lagrangians']}</div><div>E₆-Invariant Lagrangians in Sp(6, F₂) (z⁶+z³+1 Irreducible)</div></div>
  </section>

  <section>
    <h2>Publication Figures (Generated Directly from Canonical Data)</h2>
    <div class="grid" style="grid-template-columns:repeat(auto-fit,minmax(420px,1fr));">
      <figure class="card"><img class="fig" src="figures/fig1_hgp_schur_map.png" alt="Pillar I Conditional HGP Saturation and LP/BB Instances and Pillar II Defect Separation"/><figcaption><strong>Fig. 1:</strong> Pillar I OP1(a) partial progress (HGP + 3 LP/BB instances) &amp; Pillar II defect separation.</figcaption></figure>
      <figure class="card"><img class="fig" src="figures/fig2_f8_f9_separation.png" alt="Pillar III GF(8) and GF(9) Classical vs Frobenius Schur Rank Separation"/><figcaption><strong>Fig. 2:</strong> Pillar III prime-power Refutation #1 &amp; two-way separation.</figcaption></figure>
      <figure class="card"><img class="fig" src="figures/fig3_2local_escape_addressability.png" alt="Pillar IV 56 of 56 Q3* Logical Modes Escaping via Two-Local Phases"/><figcaption><strong>Fig. 3:</strong> Pillar IV 56/56 escaping linear-factor modes on Q₃* = [[64,56,2]]₅ vs HGP13 rigidity.</figcaption></figure>
      <figure class="card"><img class="fig" src="figures/fig4_agl42_21orbits.png" alt="Pillar V 21-Representative AGL(4,2) Cocycle Table Spectrum"/><figcaption><strong>Fig. 4:</strong> Pillar V 21-representative AGL(4,2) table spectrum (sum = 32,768; 7 quartic reps rank 14).</figcaption></figure>
    </div>
  </section>

  <section>
    <h2>Epistemic Boundaries &amp; Honest Status</h2>
    <p>All 20 headline theorems are kernel-checked in zero-Mathlib Lean 4.35.0. Auxiliary continuous checks (QGTL Fubini-Study/Berry curvature, Moonlab 1.2.1 WASM 3-qubit Clifford simulation, and Eshkol/R7RS dual-number AD) are quarantined under <code>numerical_approximation</code>. Wang &amp; Zhang Conjecture 2 (4-qubit GSC) remains <strong>open</strong>, and this preprint has not yet undergone external peer review.</p>
    <p><a href="./blueprint/index.html">Explore the Interactive Lean 4 Blueprint Dependency Graph &rarr;</a></p>
  </section>
</main>
<footer>
  <p>Code: Apache-2.0 · Docs &amp; Manuscript: CC-BY-4.0 · Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)</p>
</footer>
</body>
</html>
"""

    bp_html = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width,initial-scale=1"/>
<title>Lean 4.35.0 Blueprint — Breaking and Mapping the Clifford Ceiling</title>
<style>{common_css}
  .bp-wrap {{ background:#0f172a; border:1px solid var(--border); border-radius:12px; padding:1rem; overflow-x:auto; }}
  .bp-node {{ cursor:pointer; transition:opacity 0.15s; }}
  .bp-node.dim {{ opacity:0.2; }}
</style>
</head>
<body>
<a class="skip" href="#main">Skip to blueprint graph</a>
<header>
  <nav aria-label="Primary">
    <a href="../index.html">&larr; Observatory</a>
    <a href="./index.html">Lean 4 Blueprint</a>
    <a href="https://github.com/0thernes/schur-clifford-frontier/tree/main/lean">Lean 4.35.0 Source</a>
  </nav>
</header>
<main id="main">
  <h1>Interactive Lean 4.35.0 Blueprint Dependency Graph</h1>
  <p>Every node below corresponds to a sorry-free declaration in <code>lean/SchurClifford/*.lean</code> verified under <code>PalomarChallenge</code> / <code>PalomarSolution</code>.</p>
  <label for="bp-search"><strong>Filter theorems &amp; modules:</strong></label><br/>
  <input id="bp-search" type="search" placeholder="Search e.g. T3b, Frobenius, AGL, NonVacuity, Pillar4..." aria-label="Filter blueprint nodes"/>
  <div class="bp-wrap" style="margin-top:1rem;">{build_svg()}</div>
  <h2>Declaration Inventory (20 Headline Theorems + 7 Non-Vacuity + 6 Adversarial Refutations)</h2>
  <table>
    <thead><tr><th>ID</th><th>Module</th><th>Formal Statement Summary</th><th>Status</th></tr></thead>
    <tbody id="bp-tbody">{bp_rows}</tbody>
  </table>
</main>
<script>
const input = document.getElementById('bp-search');
input.addEventListener('input', () => {{
  const q = input.value.trim().toLowerCase();
  document.querySelectorAll('.bp-node').forEach(el => {{
    el.classList.toggle('dim', q !== '' && !el.dataset.search.includes(q));
  }});
  document.querySelectorAll('#bp-tbody tr').forEach(tr => {{
    tr.style.display = (q === '' || tr.dataset.search.includes(q)) ? '' : 'none';
  }});
}});
</script>
</body>
</html>
"""

    (SITE / "index.html").write_bytes(index_html.encode("utf-8"))
    (BP / "index.html").write_bytes(bp_html.encode("utf-8"))
    print("Built site/index.html and site/blueprint/index.html")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
