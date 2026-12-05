# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate 4 deterministic, publication-grade vector PDF figures for the white paper
and PNG previews for README/GitHub Pages (colorblind-safe Okabe-Ito palette).
"""

from __future__ import annotations

import json
import pathlib

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA_PATH = ROOT / "data" / "canonical_certificates.json"
FIG_DIR = ROOT / "paper" / "figures"
MEDIA_DIR = ROOT / "docs" / "media"

# Okabe-Ito colorblind-safe palette
C_BLUE = "#0072B2"
C_ORANGE = "#E69F00"
C_VERM = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_GRAY = "#4D4D4D"

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "figure.dpi": 300,
    }
)


def save_both(fig: plt.Figure, stem: str) -> None:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    MEDIA_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_DIR / f"{stem}.pdf", bbox_inches="tight", metadata={"CreationDate": None})
    fig.savefig(MEDIA_DIR / f"{stem}.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def fig1_hgp_schur_map(data: dict) -> None:
    """Pillar I & II: Exact Schur-rank saturation across HGP/LP/BB qLDPC codes & defect separation."""
    p1 = data["pillar1_hgp"]
    p2 = data["pillar2_defect"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6), gridspec_kw={"width_ratios": [1.35, 1.0]})

    labels = ["HGP [[13,1,3]]₅\n(T1b/T1c)", "BB(1×1) n=12\nover 𝔽₅", "LP(1×2) n=15\nover 𝔽₅", "LP(2×3) n=26\nover 𝔽₅"]
    blocklengths = [13, 12, 15, 26]
    schur_ranks = [
        p1["hgp_rep3_13_1_3_schur_rank"],
        p1["bb_1x1_n12_schur_rank"],
        p1["lp_1x2_n15_schur_rank"],
        p1["lp_2x3_n26_schur_rank"],
    ]
    x = np.arange(len(labels))
    w = 0.36
    b1 = ax1.bar(x - w / 2, blocklengths, w, label="Blocklength $n$", color=C_SKY, edgecolor=C_GRAY, linewidth=0.7)
    b2 = ax1.bar(x + w / 2, schur_ranks, w, label=r"$\dim(D \ast D)$", color=C_BLUE, edgecolor=C_GRAY, linewidth=0.7)
    for bars in (b1, b2):
        for bar in bars:
            h = bar.get_height()
            ax1.annotate(f"{int(h)}", (bar.get_x() + bar.get_width() / 2, h), xytext=(0, 3), textcoords="offset points", ha="center", va="bottom", fontsize=8)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8)
    ax1.set_ylabel("Dimension over $\\mathbb{F}_5$")
    ax1.set_ylim(0, 31)
    ax1.set_title("(a) OP1(a) Partial Progress: HGP (T1b/T1c) & 3 LP/BB Instances")
    ax1.legend(frameon=False, loc="upper left")
    ax1.grid(axis="y", linestyle=":", alpha=0.45)

    # Right panel: Pillar II defect κ_3 vs logical non-Clifford quotient dim Q_3
    d_labels = ["Block [[4,1,2]]₅\n(Trivial defect)", "RS [[10,1,3]]₁₁\n(Non-Clifford)"]
    k3_vals = [p2["trivial_4_1_2_gf5_kappa3"], p2["rs_10_1_3_gf11_kappa3"]]
    q3_vals = [p2["trivial_4_1_2_gf5_dim_q3"], p2["rs_10_1_3_gf11_dim_q3"]]
    x2 = np.arange(len(d_labels))
    b3 = ax2.bar(x2 - w / 2, k3_vals, w, label=r"Defect $\kappa_3 = \dim A_3$", color=C_ORANGE, edgecolor=C_GRAY, linewidth=0.7)
    b4 = ax2.bar(x2 + w / 2, q3_vals, w, label=r"Logical $\dim Q_3$", color=C_VERM, edgecolor=C_GRAY, linewidth=0.7)
    for bars in (b3, b4):
        for bar in bars:
            h = bar.get_height()
            ax2.annotate(f"{int(h)}", (bar.get_x() + bar.get_width() / 2, h), xytext=(0, 3), textcoords="offset points", ha="center", va="bottom", fontsize=8)
    ax2.set_xticks(x2)
    ax2.set_xticklabels(d_labels, fontsize=8.5)
    ax2.set_ylabel("Dimension")
    ax2.set_ylim(0, 5.2)
    ax2.set_title("(b) Schur-Defect Separation (T2c)")
    ax2.legend(frameon=False, loc="upper left")
    ax2.grid(axis="y", linestyle=":", alpha=0.45)

    fig.tight_layout()
    save_both(fig, "fig1_hgp_schur_map")


def fig2_f8_f9_separation(data: dict) -> None:
    """Pillar III: Classical vs Frobenius-twisted Schur ranks over GF(8) and GF(9)."""
    p3 = data["pillar3_prime_power"]
    fig, ax = plt.subplots(figsize=(8.6, 3.8))

    codes = [
        "[[12,4,2]]₈\nRefutation #1\n(Non-Clifford!)",
        "Cyclic-7 over 𝔽₈\nReverse Sep.\n(Clifford-ceiled)",
        "D₆ over 𝔽₉\nClass.-sat. only\n(Clifford-ceiled)",
        "Cyclic-8 over 𝔽₉\nFrob.-sat. only\n(Clifford-ceiled)",
    ]
    n_vals = [12, 7, 6, 8]
    class_r = [
        p3["gf8_12_4_2_classical_rank"],
        p3["gf8_cyc7_classical_rank"],
        p3["gf9_d6_classical_rank"],
        p3["gf9_cyc8_classical_rank"],
    ]
    frob_r = [
        p3["gf8_12_4_2_frob2_rank"],
        p3["gf8_cyc7_frob2_rank"],
        p3["gf9_d6_frob3_rank"],
        p3["gf9_cyc8_frob3_rank"],
    ]

    x = np.arange(len(codes))
    w = 0.26
    bars_n = ax.bar(x - w, n_vals, w, label="Blocklength $n$", color="#DDDDDD", edgecolor=C_GRAY, linewidth=0.7)
    bars_c = ax.bar(x, class_r, w, label=r"Classical $\dim(D \ast D)$", color=C_BLUE, edgecolor=C_GRAY, linewidth=0.7)
    bars_f = ax.bar(x + w, frob_r, w, label=r"Frobenius $\dim(D \ast D^{(p)})$", color=C_VERM, edgecolor=C_GRAY, linewidth=0.7)

    for bars in (bars_n, bars_c, bars_f):
        for bar in bars:
            h = bar.get_height()
            ax.annotate(f"{int(h)}", (bar.get_x() + bar.get_width() / 2, h), xytext=(0, 2.5), textcoords="offset points", ha="center", va="bottom", fontsize=8)

    # Highlight the critical Refutation #1 deficit
    ax.annotate(
        "Deficit 11 < 12 allows\nstrictly CSS non-Clifford $x^7$\n(0 / 262,144 violations)",
        xy=(0 + w, 11),
        xytext=(0.55, 12.6),
        arrowprops={"arrowstyle": "->", "color": C_VERM, "lw": 1.1},
        fontsize=8,
        color=C_VERM,
        fontweight="bold",
        bbox={"boxstyle": "round,pad=0.25", "fc": "#FFF5F0", "ec": C_VERM, "lw": 0.7},
    )

    ax.set_xticks(x)
    ax.set_xticklabels(codes, fontsize=8.3)
    ax.set_ylabel("Subspace Dimension")
    ax.set_ylim(0, 15.2)
    ax.set_title("Prime-Power Two-Way Separation: Classical vs. Frobenius-Twisted Schur Products (T3a–T3d)")
    ax.legend(frameon=False, ncol=3, loc="upper right")
    ax.grid(axis="y", linestyle=":", alpha=0.45)

    fig.tight_layout()
    save_both(fig, "fig2_f8_f9_separation")


def fig3_2local_escape_addressability(data: dict) -> None:
    """Pillar IV: 64-character Fourier spectrum of Q3* = [[64,56,2]]_5 & 1-local vs 2-local jump."""
    p4 = data["pillar4_two_local"]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6), gridspec_kw={"width_ratios": [1.2, 1.0]})

    # 8x8 heatmap of the 64 characters of G = Z_4^3 showing A (4), -A (4), and 56 escaping logical modes
    a_set = {1, 4, 16, 21}
    neg_a = {3, 12, 48, 63}
    grid = np.zeros((8, 8), dtype=int)
    for idx in range(64):
        r, c = divmod(idx, 8)
        if idx in a_set:
            grid[r, c] = 1
        elif idx in neg_a:
            grid[r, c] = 2
        else:
            grid[r, c] = 0

    cmap = matplotlib.colors.ListedColormap([C_GREEN, C_ORANGE, C_VERM])
    ax1.imshow(grid, cmap=cmap, vmin=0, vmax=2, aspect="equal")
    for r in range(8):
        for c in range(8):
            idx = r * 8 + c
            lbl = "A" if idx in a_set else ("-A" if idx in neg_a else str(idx))
            ax1.text(c, r, lbl, ha="center", va="center", fontsize=6.5, color="white" if grid[r, c] != 1 else "black", fontweight="bold" if grid[r, c] != 0 else "normal")
    ax1.set_xticks(range(8))
    ax1.set_yticks(range(8))
    ax1.set_xlabel(r"Character index $\gamma \;\mathrm{mod}\; 8$")
    ax1.set_ylabel(r"$\lfloor \gamma / 8 \rfloor$")
    ax1.set_title(r"(a) $Q_3^* = [[64,56,2]]_5$: All 56/56 Linear-Factor Modes (T4a)")
    from matplotlib.patches import Patch
    handles = [
        Patch(facecolor=C_GREEN, label="56/56 escaping 2-local modes"),
        Patch(facecolor=C_ORANGE, label=r"$A$ ($C_X$ checks, 4)"),
        Patch(facecolor=C_VERM, label=r"$-A$ (excluded dual, 4)"),
    ]
    ax1.legend(handles=handles, loc="lower center", bbox_to_anchor=(0.5, -0.32), ncol=2, frameon=False, fontsize=7.5)

    # Right panel: 1-local vs 2-local escape & HGP13 rigidity contrast
    cats = ["$Q_3^*$ 1-local\nquad. dim\n(T4c)", "$Q_3^*$ 2-local\nescaping modes\n(T4a)", "HGP13 2-local\ncubic dim\n(T4d)"]
    vals = [p4["q3_star_1local_quad_dim"], p4["q3_star_modes_escaping_2local"], p4["hgp13_2local_cubic_quotient_dim"]]
    colors = [C_SKY, C_GREEN, C_VERM]
    bars = ax2.bar(range(3), vals, color=colors, edgecolor=C_GRAY, width=0.55)
    for bar, v in zip(bars, vals, strict=False):
        ax2.annotate(f"{v}", (bar.get_x() + bar.get_width() / 2, v), xytext=(0, 3), textcoords="offset points", ha="center", va="bottom", fontsize=9, fontweight="bold")
    ax2.set_xticks(range(3))
    ax2.set_xticklabels(cats, fontsize=8)
    ax2.set_ylabel("Dimension / Escaping Mode Count")
    ax2.set_ylim(0, 65)
    ax2.set_title("(b) 1-Local Ceiling vs. 2-Local Escape & HGP13 Rigidity")
    ax2.grid(axis="y", linestyle=":", alpha=0.45)

    fig.tight_layout()
    save_both(fig, "fig3_2local_escape_addressability")


def fig4_agl42_21orbits(data: dict) -> None:
    """Pillar V: Exact 21-orbit size spectrum of all 32,768 AGL(4,2) cocycles."""
    # Exact verified orbit specs from Pillar5Galois.lean pqReps21
    orbits = [
        (0, 0, 1), (0, 1, 35), (0, 12, 28), (0, 64, 120), (0, 72, 840),
        (0, 1024, 16), (0, 1025, 560), (0, 1036, 448),
        (1, 0, 15), (1, 1, 105), (4, 1, 420), (1, 12, 420),
        (1, 64, 840), (1, 72, 840), (2, 72, 5040), (8, 64, 960), (8, 72, 6720),
        (1, 1024, 240), (1, 1025, 1680), (4, 1025, 6720), (1, 1036, 6720),
    ]
    assert sum(s for _, _, s in orbits) == data["pillar5_galois"]["agl42_orbit_size_sum"] == 32768

    fig, ax = plt.subplots(figsize=(9.2, 3.8))
    xs = np.arange(1, 22)
    sizes = [s for _, _, s in orbits]
    cols = []
    for _, q, _ in orbits:
        if q >= 1024:
            cols.append(C_VERM)  # Quartic (full rank 14)
        elif q >= 64:
            cols.append(C_BLUE)  # Cubic
        else:
            cols.append(C_ORANGE)  # Degree <= 2

    bars = ax.bar(xs, sizes, color=cols, edgecolor=C_GRAY, linewidth=0.6)
    ax.set_yscale("log")
    ax.set_ylim(0.8, 18000)
    for bar, s in zip(bars, sizes, strict=False):
        ax.annotate(f"{s}", (bar.get_x() + bar.get_width() / 2, s), xytext=(0, 2.5), textcoords="offset points", ha="center", va="bottom", fontsize=6.8, rotation=45)

    ax.set_xticks(xs)
    ax.set_xticklabels([f"O{i}" for i in xs], fontsize=7.5)
    ax.set_xlabel("Canonical $\\mathrm{AGL}(4, 2)$ Representative Index (21 reps, table $\\sum = 32{,}768$)")
    ax.set_ylabel("Table Cardinality (log scale)")
    ax.set_title("21-Representative $\\mathrm{AGL}(4,2)$ Cocycle Table & 7 Quartic Rank-14 Checks (T5a–T5b)")
    from matplotlib.patches import Patch
    handles = [
        Patch(facecolor=C_ORANGE, label="Degree $\\leq 2$ (7 reps, table sum 1,024)"),
        Patch(facecolor=C_BLUE, label="Cubic (7 reps, table sum 15,360)"),
        Patch(facecolor=C_VERM, label="Quartic — 7/7 reps rank 14 (table sum 16,384)"),
    ]
    ax.legend(handles=handles, frameon=False, loc="upper left", fontsize=8)
    ax.grid(axis="y", linestyle=":", alpha=0.45)

    fig.tight_layout()
    save_both(fig, "fig4_agl42_21orbits")


def write_social_preview() -> None:
    """Create a crisp 1280x640 GitHub social preview SVG (Build Standard A26)."""
    MEDIA_DIR.mkdir(parents=True, exist_ok=True)
    svg = """<svg xmlns="http://www.w3.org/2000/svg" width="1280" height="640" viewBox="0 0 1280 640">
  <defs>
    <linearGradient id="bg" x1="0" y1="0" x2="1" y2="1">
      <stop offset="0%" stop-color="#0B132B"/>
      <stop offset="100%" stop-color="#1C2541"/>
    </linearGradient>
  </defs>
  <rect width="1280" height="640" fill="url(#bg)"/>
  <rect x="44" y="44" width="1192" height="552" rx="18" fill="none" stroke="#5BC0BE" stroke-width="2" stroke-opacity="0.45"/>
  <text x="86" y="138" fill="#5BC0BE" font-family="system-ui,Segoe UI,sans-serif" font-size="22" font-weight="700" letter-spacing="2">0THERNES RESEARCH · ZERO-MATHLIB LEAN 4.35.0 · 6-ENGINE EXACT VERIFICATION</text>
  <text x="86" y="220" fill="#FFFFFF" font-family="Georgia,serif" font-size="52" font-weight="700">Breaking and Mapping the</text>
  <text x="86" y="284" fill="#FFFFFF" font-family="Georgia,serif" font-size="52" font-weight="700">Clifford Ceiling</text>
  <text x="86" y="348" fill="#C7D5E0" font-family="system-ui,Segoe UI,sans-serif" font-size="24">Five Linked Pillars: Conditional HGP Saturation · Schur Defect · F₈ Refutation #1 ·</text>
  <text x="86" y="384" fill="#C7D5E0" font-family="system-ui,Segoe UI,sans-serif" font-size="24">Two-Local Escape (Q₃* [[64,56,2]]₅) · 21-Rep AGL(4,2) Reduction &amp; E₆ Irreducibility</text>
  <rect x="86" y="440" width="240" height="74" rx="10" fill="#1F3B4D" stroke="#5BC0BE"/>
  <text x="206" y="472" fill="#5BC0BE" font-family="monospace" font-size="22" font-weight="700" text-anchor="middle">20 Theorems</text>
  <text x="206" y="498" fill="#E0FBFC" font-family="system-ui,sans-serif" font-size="14" text-anchor="middle">6-Kernel Lean 4.35.0</text>
  <rect x="350" y="440" width="240" height="74" rx="10" fill="#1F3B4D" stroke="#E69F00"/>
  <text x="470" y="472" fill="#E69F00" font-family="monospace" font-size="22" font-weight="700" text-anchor="middle">6 / 6 Exact</text>
  <text x="470" y="498" fill="#E0FBFC" font-family="system-ui,sans-serif" font-size="14" text-anchor="middle">C11+ASM · C++20 · Rust · Zig · Py</text>
  <rect x="614" y="440" width="240" height="74" rx="10" fill="#1F3B4D" stroke="#009E73"/>
  <text x="734" y="472" fill="#009E73" font-family="monospace" font-size="22" font-weight="700" text-anchor="middle">[[12,4,2]]₈</text>
  <text x="734" y="498" fill="#E0FBFC" font-family="system-ui,sans-serif" font-size="14" text-anchor="middle">Refutation #1 · 0/262,144 err</text>
  <rect x="878" y="440" width="280" height="74" rx="10" fill="#1F3B4D" stroke="#CC79A7"/>
  <text x="1018" y="472" fill="#CC79A7" font-family="monospace" font-size="22" font-weight="700" text-anchor="middle">21 Reps / 32,768</text>
  <text x="1018" y="498" fill="#E0FBFC" font-family="system-ui,sans-serif" font-size="14" text-anchor="middle">AGL(4,2) &amp; 0/135 E₆ Lagrangians</text>
  <text x="86" y="562" fill="#8DA9C4" font-family="system-ui,sans-serif" font-size="18">Alexander Stephen Donahue · ORCID 0009-0006-8168-9648 · github.com/0thernes/schur-clifford-frontier</text>
</svg>
"""
    (MEDIA_DIR / "social-preview.svg").write_text(svg, encoding="utf-8", newline="\n")


def main() -> int:
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    fig1_hgp_schur_map(data)
    fig2_f8_f9_separation(data)
    fig3_2local_escape_addressability(data)
    fig4_agl42_21orbits(data)
    write_social_preview()
    print("Generated 4 vector PDF figures, 4 PNG previews, and docs/media/social-preview.svg")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
