#!/usr/bin/env python3
"""Render the body figure (winning replies and d = 4, 5 outcome subgrid) for run-game-on-the-integers Draft 5."""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches


def make_second_moves_and_outcomes(out_path: Path) -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica", "DejaVu Sans", "Arial"],
        "font.size": 8.0,
    })

    fig = plt.figure(figsize=(7.05, 2.72), dpi=300)
    gs = fig.add_gridspec(
        1, 2, width_ratios=[1.12, 1.05], wspace=0.28,
        left=0.07, right=0.985, top=0.84, bottom=0.17,
    )

    navy = "#1B4F72"
    dark_navy = "#163A54"
    gold = "#D49B1A"
    tint = "#EDF3F7"
    panel = "#F2F4F6"
    muted = "#4A5568"
    ink = "#1A1A1A"

    ax1 = fig.add_subplot(gs[0, 0])
    a_rows = [4, 5, 6, 7, 8, 9]
    winning_replies = {
        4: set(),
        5: {-4, -3, -2, -1, 1, 2, 3},
        6: {-10, -9, -8, -7, -6, 6, 7, 8, 9, 10},
        7: set(),
        8: set(),
        9: {-6, -5, -4, -3, -2, -1, 1, 2, 3},
    }
    xs = list(range(-10, 11))
    n_r = len(a_rows)
    for r, a in enumerate(a_rows):
        y = n_r - 1 - r
        for c, x in enumerate(xs):
            if x == 0:
                fc, ec, lw = "white", dark_navy, 1.1
            elif x in winning_replies[a]:
                fc, ec, lw = navy, dark_navy, 0.55
            else:
                fc, ec, lw = tint, "#cbd5e1", 0.4
            rect = patches.Rectangle(
                (c + 0.06, y + 0.12), 0.88, 0.76,
                facecolor=fc, edgecolor=ec, linewidth=lw,
            )
            ax1.add_patch(rect)
            if x == 0:
                ax1.text(c + 0.5, y + 0.5, "0", ha="center", va="center",
                         fontsize=6.5, fontweight="bold", color=dark_navy)

    ax1.set_xlim(0, len(xs))
    ax1.set_ylim(0, n_r)
    tick_vals = [-10, -6, -4, -1, 0, 1, 3, 6, 10]
    ax1.set_xticks([xs.index(v) + 0.5 for v in tick_vals])
    ax1.set_xticklabels([str(v) for v in tick_vals], fontsize=7.3, color=ink)
    ax1.set_yticks([n_r - 0.5 - r for r in range(n_r)])
    ax1.set_yticklabels([f"a = {a}" for a in a_rows], fontsize=7.6, color=ink)
    ax1.tick_params(length=0, pad=2.5)
    for sp in ax1.spines.values():
        sp.set_visible(False)
    ax1.set_xlabel("Second card x after opening 0 (dark = wins for 2nd player)",
                   fontsize=7.3, color=muted, labelpad=4)
    ax1.set_title(r"(a) Winning replies in misère $(a, 4)$ on $\mathbb{Z}$",
                  fontsize=8.3, fontweight="bold", color=ink, pad=5)

    ax2 = fig.add_subplot(gs[0, 1])
    entries = [
        ("mis (4,4)", ("N", "N", "N")),
        ("mis (5,4)", ("N", "P", "P")),
        ("mis (6,4)", ("N", "N", "P")),
        ("mis (7,4)", ("N", "N", "N")),
        ("mis (8,4)", ("N", "N", "N")),
        ("mis (9,4)", ("N", "P", "P")),
        ("mis (10,4)", ("N", "N", "P")),
        ("mis (11,4)", ("N", "", "N")),
        ("nor (5,5)", ("N", "N", "N")),
        ("nor (6,5)", ("N", "P", "P")),
        ("nor (7,5)", ("N", "N", "P")),
        ("mis (5,5)", ("N", "N", "N")),
    ]
    left_half = entries[:6]
    right_half = entries[6:]

    for side, subset in enumerate([left_half, right_half]):
        x_off = side * 4.55
        for c, dk in enumerate([r"$\mathbb{Q}$", r"$\mathbb{N}$", r"$\mathbb{Z}$"]):
            ax2.text(x_off + 1.55 + c * 0.82, 6.22, dk, ha="center", va="bottom",
                     fontsize=7.8, fontweight="bold", color=ink)
        for r, (lbl, vals) in enumerate(subset):
            y = 5 - r
            ax2.text(x_off + 1.08, y + 0.45, lbl, ha="right", va="center",
                     fontsize=7.3, color=ink)
            for c, val in enumerate(vals):
                cx = x_off + 1.18 + c * 0.82
                if val == "":
                    fc, tc, ec, lw, txt = panel, muted, "#cbd5e1", 0.5, "—"
                else:
                    diff = (c > 0 and val != vals[0])
                    fc = navy if val == "P" else tint
                    tc = "white" if val == "P" else dark_navy
                    ec = gold if diff else "#cbd5e1"
                    lw = 1.4 if diff else 0.5
                    txt = val
                rect = patches.Rectangle(
                    (cx, y + 0.08), 0.74, 0.74,
                    facecolor=fc, edgecolor=ec, linewidth=lw,
                    zorder=3 if (val == "P") else 2,
                )
                ax2.add_patch(rect)
                ax2.text(cx + 0.37, y + 0.45, txt, ha="center", va="center",
                         fontsize=7.5, fontweight="bold" if val else "normal",
                         color=tc, zorder=4)

    ax2.set_xlim(-0.15, 8.25)
    ax2.set_ylim(-0.08, 6.75)
    ax2.axis("off")
    ax2.text(4.1, -0.35, r"Gold rim = all 9 cells where $\mathbb{N}$ or $\mathbb{Z}$ disagrees with $\mathbb{Q}$ (— = uncomputed)",
             ha="center", va="top", fontsize=7.1, color=muted)
    ax2.set_title(r"(b) Outcome grid for $d = 4, 5$ families",
                  fontsize=8.3, fontweight="bold", color=ink, pad=5)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print(f"Wrote {out_path} (7.05x2.72 in, 300 DPI)")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "-d", "--dir", type=Path,
        default=Path(__file__).resolve().parent,
        help="output directory for body figures",
    )
    args = parser.parse_args()
    make_second_moves_and_outcomes(args.dir / "second_moves_and_outcomes.png")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
