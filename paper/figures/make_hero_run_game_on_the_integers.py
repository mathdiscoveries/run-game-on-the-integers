#!/usr/bin/env python3
"""Render the 3-panel panoramic Page-1 hero figure for run-game-on-the-integers.

Designed at 1:1 print scale for hughes-article.cls Page-1 hero stage:
6.35 x 1.52 in (aspect ratio 4.18:1), 300 DPI; the smallest labels are 6.7 pt on this canvas.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches


def make_hero(out_path: Path) -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica", "DejaVu Sans", "Arial"],
        "axes.edgecolor": "#334155",
        "axes.linewidth": 0.7,
        "font.size": 8.0,
    })

    fig = plt.figure(figsize=(6.35, 1.52), dpi=300)
    gs = fig.add_gridspec(
        1, 3, width_ratios=[1.22, 0.92, 1.16], wspace=0.31,
        left=0.02, right=0.985, top=0.82, bottom=0.20,
    )

    navy = "#1B4F72"
    dark_navy = "#163A54"
    gold = "#D49B1A"
    teal = "#1E6B45"
    tint = "#EDF3F7"
    panel = "#F2F4F6"
    muted = "#4A5568"
    ink = "#1A1A1A"

    # ------------------------------------------------------------------
    # Panel (a): Gap-closure mechanism on Z vs Q: misere (3,3) after [0, 1, -1]
    # ------------------------------------------------------------------
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.set_xlim(-4.6, 4.6)
    ax1.set_ylim(-0.92, 1.12)
    ax1.axis("off")

    ax1.plot([-4.35, 4.35], [0.12, 0.12], color="#94a3b8", lw=1.1, zorder=1)
    for x in range(-4, 5):
        if x in (-1, 0, 1):
            fc, ec, tc, lw = "white", dark_navy, dark_navy, 1.35
        elif x <= -2:
            fc, ec, tc, lw = "#e2c07a", "#9c6d0a", "#4a3204", 0.8
        else:
            fc, ec, tc, lw = navy, dark_navy, "white", 0.8
        box = patches.FancyBboxPatch(
            (x - 0.37, -0.11), 0.74, 0.46,
            boxstyle="round,pad=0.02,rounding_size=0.10",
            facecolor=fc, edgecolor=ec, linewidth=lw, zorder=3,
        )
        ax1.add_patch(box)
        ax1.text(x, 0.12, str(x), ha="center", va="center",
                 fontsize=7.6, fontweight="bold", color=tc, zorder=4)

    ax1.text(0, -0.23, "1st", ha="center", va="top", fontsize=6.7, color=dark_navy, fontweight="bold")
    ax1.text(1, -0.23, "2nd", ha="center", va="top", fontsize=6.7, color=dark_navy, fontweight="bold")
    ax1.text(-1, -0.23, "3rd", ha="center", va="top", fontsize=6.7, color=dark_navy, fontweight="bold")

    ax1.text(-3.0, -0.52, "falling 3-run", ha="center", va="top",
             fontsize=7.1, color="#8a5c06", fontweight="bold")
    ax1.text(3.0, -0.52, "rising 3-run", ha="center", va="top",
             fontsize=7.1, color=navy, fontweight="bold")

    ax1.scatter([0.5], [0.12], s=22, color=teal, zorder=5, edgecolor="white", linewidth=0.5)
    ax1.annotate(
        r"$\frac{1}{2}\in\mathbb{Q}$ safe; no $\mathbb{Z}$ in $(0,1)$",
        xy=(0.5, 0.21), xytext=(0.0, 0.80),
        ha="center", va="center", fontsize=7.2, fontweight="bold", color=teal,
        bbox=dict(boxstyle="round,pad=0.18", facecolor="#EAF5EF", edgecolor=teal, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=teal, lw=1.0, shrinkA=2, shrinkB=2),
        zorder=6,
    )

    ax1.set_title(r"(a) Gap closure on $\mathbb{Z}$ vs $\mathbb{Q}$: $[0, 1, -1]$",
                  fontsize=8.0, fontweight="bold", color=ink, pad=4)

    # ------------------------------------------------------------------
    # Panel (b): Core 4x3 Refutation Table (Q vs N vs Z) — all 4 pure Lean
    # ------------------------------------------------------------------
    ax2 = fig.add_subplot(gs[0, 1])
    rows = ["mis (5,4)", "nor (6,5)", "mis (6,4)", "nor (7,5)"]
    grid = [
        ["N", "P", "P"],
        ["N", "P", "P"],
        ["N", "N", "P"],
        ["N", "N", "P"],
    ]
    n_r, n_c = len(rows), 3
    for r in range(n_r):
        y = n_r - 1 - r
        for c in range(n_c):
            val = grid[r][c]
            diff = (c > 0 and val != grid[r][0])
            fc = navy if val == "P" else tint
            tc = "white" if val == "P" else dark_navy
            ec = gold if diff else "#cbd5e1"
            lw = 1.6 if diff else 0.6
            rect = patches.Rectangle(
                (c + 0.06, y + 0.08), 0.88, 0.84,
                facecolor=fc, edgecolor=ec, linewidth=lw, zorder=3 if diff else 2,
            )
            ax2.add_patch(rect)
            ax2.text(c + 0.5, y + 0.5, val, ha="center", va="center",
                     fontsize=8.0, fontweight="bold", color=tc, zorder=4)

    ax2.set_xlim(0, n_c)
    ax2.set_ylim(0, n_r)
    ax2.set_xticks([0.5, 1.5, 2.5])
    ax2.set_xticklabels([r"$\mathbb{Q}$", r"$\mathbb{N}$", r"$\mathbb{Z}$"],
                        fontsize=8.0, fontweight="bold", color=ink)
    ax2.set_yticks([n_r - 0.5 - r for r in range(n_r)])
    ax2.set_yticklabels(rows, fontsize=7.5, color=ink)
    ax2.tick_params(length=0, pad=3)
    for sp in ax2.spines.values():
        sp.set_visible(False)
    ax2.set_xlabel("Gold rim: disagrees with Q", fontsize=7.1, color=muted, labelpad=3)
    ax2.set_title(r"(b) Reversals vs $\mathbb{Q}$ (all Lean)", fontsize=8.0, fontweight="bold",
                  color=ink, pad=4)

    # ------------------------------------------------------------------
    # Panel (c): Misere (a, 4) across Q, N, Z for a = 4..11
    # ------------------------------------------------------------------
    ax3 = fig.add_subplot(gs[0, 2])
    a_vals = list(range(4, 12))
    decks = [r"$\mathbb{Q}$", r"$\mathbb{N}$", r"$\mathbb{Z}$"]
    data = [
        ["N", "N", "N", "N", "N", "N", "N", "N"],
        ["N", "P", "N", "N", "N", "P", "N", ""],
        ["N", "P", "P", "N", "N", "P", "P", "N"],
    ]
    for r in range(3):
        y = 2 - r
        for c, val in enumerate(data[r]):
            if val == "":
                fc, tc, ec, lw, lbl = panel, muted, "#cbd5e1", 0.6, "—"
            else:
                diff = (r > 0 and val == "P")
                fc = navy if val == "P" else tint
                tc = "white" if val == "P" else dark_navy
                ec = gold if diff else "#cbd5e1"
                lw = 1.4 if diff else 0.55
                lbl = val
            rect = patches.Rectangle(
                (c + 0.06, y + 0.10), 0.88, 0.80,
                facecolor=fc, edgecolor=ec, linewidth=lw, zorder=3 if (val == "P") else 2,
            )
            ax3.add_patch(rect)
            ax3.text(c + 0.5, y + 0.5, lbl, ha="center", va="center",
                     fontsize=7.7, fontweight="bold" if val else "normal", color=tc, zorder=4)

    ax3.set_xlim(0, len(a_vals))
    ax3.set_ylim(-0.02, 3.02)
    ax3.set_xticks([i + 0.5 for i in range(len(a_vals))])
    ax3.set_xticklabels([str(a) for a in a_vals], fontsize=7.6, color=ink)
    ax3.set_yticks([2.5, 1.5, 0.5])
    ax3.set_yticklabels(decks, fontsize=8.0, fontweight="bold", color=ink)
    ax3.tick_params(length=0, pad=3)
    for sp in ax3.spines.values():
        sp.set_visible(False)
    ax3.set_xlabel(r"Rising $a$ (N = 1st wins, P = 2nd wins)", fontsize=7.1, color=muted, labelpad=3)
    ax3.set_title(r"(c) Misère $(a, 4)$: period-4 on $\mathbb{Z}$", fontsize=8.0, fontweight="bold",
                  color=ink, pad=4)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f"Wrote {out_path} (6.35x1.52 in, 300 DPI, ratio=4.18:1)")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "-o", "--output", type=Path,
        default=Path(__file__).resolve().parent / "hero_run_game_on_the_integers.png",
        help="output PNG path",
    )
    args = parser.parse_args()
    make_hero(args.output)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
