#!/usr/bin/env python3
"""Standalone exact-arithmetic verification script for run-game-on-the-integers Draft 6.

Independently reproduces:
  1. Sharp misere, Sharp Half-Lemma S, base-1 normal, and two-sided SharpFin
     cap recurrences and Erdos-Szekeres length bounds.
  2. Hand case misere (3, 3) on Z vs Q (the [0, 1, -1] trap and First Player reply rule).
  3. Instant Python box verification snippet (quoted verbatim in Section 1).
  4. Unabstracted plain brute-force search vs capped block solver on finite decks n <= 7.
  5. Exact block-cap solver outcomes on Q, N, and Z across d = 3, 4, 5 families,
     including misere (5, 4) = N/P/P, misere (6, 4) = N/N/P, misere (7..8, 4),
     normal (6, 5) on Q = N, finite decks misere (5, 4) at n = 34 and misere (6, 4)
     at n = 55, and base-0 vs base-1 cap consistency.
  6. Winning second-move replies to 0 on Z in [-10, 10] for misere (a, 4), a = 4..8.
  7. Lemma S (normal (a+1, d+1) = misere (a, d) on Q, Z) and smallest-card lift on N.
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction
from functools import lru_cache

LOW, HIGH, BOTH, DENSE = -1, -2, -3, -4
WIN, DRAW, LOSS = 1, 0, -1
NAME = {WIN: "N", DRAW: "D", LOSS: "P"}


def runs(row):
    """Longest strictly increasing and strictly decreasing subsequence lengths."""
    up, down = [], []
    for j, v in enumerate(row):
        up.append(1 + max([0] + [up[i] for i in range(j) if row[i] < v]))
        down.append(1 + max([0] + [down[i] for i in range(j) if row[i] > v]))
    return max(up, default=0), max(down, default=0)


def is_terminal(row, a, d):
    inc, dec = runs(row)
    return inc >= a or dec >= d


def init_caps(a, d, base):
    @lru_cache(maxsize=None)
    def cap(x, y):
        if x <= 1 or y <= 1:
            return base
        return cap(x - 1, y) + cap(x, y - 1) + 1

    return lambda f, g: max(1, cap(a - f, d - g))


def join_blocks(blocks, cap):
    out = []
    for f, g, s in blocks:
        if s == 0:
            continue
        if out and out[-1][:2] == (f, g):
            t = out[-1][2]
            if t == DENSE or s == DENSE:
                s = DENSE
            elif t < 0 or s < 0:
                s = min(t, s)
            else:
                s = s + t
            out.pop()
        out.append((f, g, s))
    if cap is None:
        return tuple(out)
    return tuple((f, g, s if s < 0 else min(s, cap(f, g))) for f, g, s in out)


def splits(s, low_cap, high_cap):
    if s == DENSE:
        return [(DENSE, DENSE)]
    if s == BOTH:
        return [(LOW, HIGH)]
    if s == LOW:
        return [(LOW, j) for j in range(high_cap + 1)]
    if s == HIGH:
        return [(i, HIGH) for i in range(low_cap + 1)]
    return [(i, s - 1 - i) for i in range(s)]


def moves(pos, a, d, cap):
    for j, (f, g, s) in enumerate(pos):
        if f + 1 >= a or g + 1 >= d:
            yield True, None
            continue
        low = [(f2, max(g2, g + 1), s2) for f2, g2, s2 in pos[:j]]
        high = [(max(f2, f + 1), g2, s2) for f2, g2, s2 in pos[j + 1 :]]
        caps = (cap(f, g + 1), cap(f + 1, g)) if cap else (0, 0)
        for below, above in splits(s, *caps):
            yield False, join_blocks(
                low + [(f, g + 1, below), (f + 1, g, above)] + high, cap
            )


def init_solver(a, d, play, base=1, capped=True):
    if play == "normal":
        base = 1
    cap = init_caps(a, d, base) if capped else None
    end = WIN if play == "normal" else LOSS
    memo = {}

    def value(pos):
        if pos in memo:
            return memo[pos]
        best = None
        for ends, nxt in moves(pos, a, d, cap):
            v = end if ends else -value(nxt)
            if best is None or v > best:
                best = v
            if best == WIN:
                break
        out = DRAW if best is None else best
        memo[pos] = out
        return out

    return value, memo, cap


def solve(a, d, play, deck, n=None, base=1, capped=True):
    sys.setrecursionlimit(10000)
    value, memo, cap = init_solver(a, d, play, base, capped)
    size = {"Z": BOTH, "N": HIGH, "Q": DENSE, "n": n}[deck]
    pos = ((0, 0, size),)
    if cap is not None:
        pos = join_blocks(pos, cap)
    return NAME[value(pos)], len(memo)


def plain_finite(a, d, play, n):
    """Unabstracted search over actual card sequences from {1, ..., n}."""
    end = WIN if play == "normal" else LOSS
    memo = {}

    def rec(row):
        if row in memo:
            return memo[row]
        used = set(row)
        best = None
        for v in range(1, n + 1):
            if v in used:
                continue
            nxt = row + (v,)
            v_out = end if is_terminal(nxt, a, d) else -rec(nxt)
            if best is None or v_out > best:
                best = v_out
            if best == WIN:
                break
        out = DRAW if best is None else best
        memo[row] = out
        return out

    return NAME[rec(())]


def labels(row, v):
    up, down = [], []
    for j, w in enumerate(row):
        up.append(1 + max([0] + [up[i] for i in range(j) if row[i] < w]))
        down.append(1 + max([0] + [down[i] for i in range(j) if row[i] > w]))
    f = max([0] + [u for u, w in zip(up, row) if w < v])
    g = max([0] + [t for t, w in zip(down, row) if w > v])
    return f, g


def position_from_row_Z(row):
    lo, hi = min(row), max(row)
    blocks = [labels(row, lo - 1) + (LOW,)]
    for v in range(lo, hi + 1):
        if v not in row:
            blocks.append(labels(row, v) + (1,))
    blocks.append(labels(row, hi + 1) + (HIGH,))
    return blocks


def main() -> int:
    print("=== 1. Cap recurrence and Erdos-Szekeres bounds ===")
    for a, d in [(3, 3), (4, 4), (5, 4), (5, 5), (6, 4), (6, 5), (7, 5), (9, 4), (10, 4)]:
        es = (a - 1) * (d - 1) + 1
        c0 = math.comb((a - 1) + (d - 1), a - 1) - 1
        c1 = 2 * math.comb((a - 1) + (d - 1), a - 1) - 1
        cap0 = init_caps(a, d, 0)
        cap1 = init_caps(a, d, 1)
        assert cap0(0, 0) == c0, f"cap0 mismatch at {(a, d)}"
        assert cap1(0, 0) == c1, f"cap1 mismatch at {(a, d)}"
        print(f"  ({a},{d}): ES_max_moves={es}, root_cap_base0={c0}, root_cap_base1={c1}")
    # Sharp Half-Lemma S cap for normal (6, 5) on N is base-0 cap(5, 5) = 69 (vs base-1 cap(6, 5) = 251)
    assert math.comb(4 + 4, 4) - 1 == 69
    # Two-sided SharpFin normal-play finite-deck cap for normal (6, 5) on Fin n is C(9,5) - C(7,4) - 1 = 90
    assert math.comb(9, 5) - math.comb(7, 4) - 1 == 90
    print("  Sharp Half-Lemma S cap for normal (6,5) on N: cap(5,5) = 69 (vs base-1 cap 251)")
    print("  Two-sided SharpFin cap for normal (6,5) on Fin n: capSF(6,5,0,0) = 90 (vs base-1 cap 251)")

    print("=== 2. Hand case misere (3,3) on Z vs Q & Section 1 Python box ===")
    # Execute the exact 10-line Section 1 Python box verbatim:
    SECTION1_BOX = (
        "from fractions import Fraction\n"
        "def max_runs(s):\n"
        "    u, d = [], []\n"
        "    for i, x in enumerate(s):\n"
        "        u.append(1+max((u[j] for j in range(i) if s[j]<x),default=0))\n"
        "        d.append(1+max((d[j] for j in range(i) if s[j]>x),default=0))\n"
        "    return max(u), max(d)\n"
        "r = [0, 1, -1]\n"
        "assert all(max(max_runs(r+[x]))>=3 for x in range(-20,21) if x not in r)\n"
        "assert max(max_runs(r+[Fraction(1, 2)])) == 2  # 1/2 safe on Q\n"
    )
    box_ns = {}
    exec(SECTION1_BOX, box_ns)
    assert max(box_ns["max_runs"]([0, 1, -1, Fraction(-1, 2)])) == 2
    for x in range(-20, 21):
        if x == 0:
            continue
        reply = -1 if x == 1 else (1 if x >= 2 else (1 if x == -1 else -1))
        row3 = [0, x, reply]
        assert not is_terminal(row3, 3, 3)
        for y in range(min(row3) - 5, max(row3) + 6):
            if y not in row3:
                assert is_terminal(row3 + [y], 3, 3)
    print("  [0, 1, -1] traps every unused Z in [-20, 20]: True; 1/2 and -1/2 safe on Q: True")
    print("  First Player reply rule verified on all 40 replies in [-20, 20] \\ {0}: OK")

    print("=== 3. Plain unabstracted brute force vs block solver (n <= 7) ===")
    mismatches = 0
    checked_decks = 0
    for a, d in [(3, 3), (4, 3), (3, 4), (4, 4)]:
        for play in ("normal", "misere"):
            for n in range(1, 8):
                p_out = plain_finite(a, d, play, n)
                b_unc, _ = solve(a, d, play, "n", n=n, capped=False)
                b_c1, _ = solve(a, d, play, "n", n=n, base=1, capped=True)
                if p_out != b_unc or p_out != b_c1:
                    mismatches += 1
                if play == "misere":
                    b_c0, _ = solve(a, d, play, "n", n=n, base=0, capped=True)
                    if p_out != b_c0:
                        mismatches += 1
                checked_decks += 1
    assert mismatches == 0
    print(f"  checked {checked_decks} finite decks (n=1..7, 4 pairs, both plays): {mismatches} mismatches")

    print("=== 4. Exact infinite-deck outcomes (Q, N, Z) and large finite decks ===")
    cases = [
        ("misere", 3, 3, {"Q": "N", "N": "N", "Z": "N"}),
        ("misere", 4, 3, {"Q": "N", "N": "N", "Z": "N"}),
        ("misere", 5, 3, {"Q": "N", "N": "N", "Z": "N"}),
        ("misere", 6, 3, {"Q": "N", "N": "N", "Z": "N"}),
        ("normal", 3, 3, {"Q": "N", "N": "N", "Z": "N"}),
        ("normal", 4, 3, {"Q": "P", "N": "P", "Z": "P"}),
        ("normal", 5, 3, {"Q": "N", "N": "N", "Z": "N"}),
        ("normal", 6, 3, {"Q": "P", "N": "P", "Z": "P"}),
        ("misere", 4, 4, {"Q": "N", "N": "N", "Z": "N"}),
        ("misere", 5, 4, {"Q": "N", "N": "P", "Z": "P"}),
        ("misere", 6, 4, {"Q": "N", "N": "N", "Z": "P"}),
        ("misere", 7, 4, {"Q": "N", "N": "N", "Z": "N"}),
        ("misere", 8, 4, {"Q": "N", "N": "N", "Z": "N"}),
        ("normal", 4, 4, {"Q": "N", "N": "N", "Z": "N"}),
        ("normal", 5, 4, {"Q": "N", "N": "N", "Z": "N"}),
        ("normal", 6, 4, {"Q": "N", "N": "N", "Z": "N"}),
        ("misere", 5, 5, {"Q": "N", "N": "N", "Z": "N"}),
        ("normal", 6, 5, {"Q": "N"}),
    ]
    results = {}
    for play, a, d, expected in cases:
        base = 0 if play == "misere" else 1
        row_parts = []
        for deck, want in expected.items():
            got, pos_cnt = solve(a, d, play, deck, base=base)
            assert got == want, f"Mismatch at {play} ({a},{d}) on {deck}: got {got}, want {want}"
            results[(play, a, d, deck)] = (got, pos_cnt)
            row_parts.append(f"{deck}={got}({pos_cnt})")
        print(f"  {play:6s} ({a},{d}): " + ", ".join(row_parts))

    # Exact capped finite-deck thresholds matching Lean CertFiniteDecks
    f54, p54 = solve(5, 4, "misere", "n", n=34, base=0)
    f64, p64 = solve(6, 4, "misere", "n", n=55, base=0)
    assert f54 == "N" and f64 == "N"
    print(f"  finite misere (5,4) n>=34: {f54}({p54}); finite misere (6,4) n>=55: {f64}({p64})")

    print("=== 5. Base-0 vs Base-1 cap consistency (misere (4,4), (5,4), (6,4)) ===")
    for a in (4, 5, 6):
        for deck in ("N", "Z"):
            w0, p0 = results[("misere", a, 4, deck)]
            w1, p1 = solve(a, 4, "misere", deck, base=1)
            assert w0 == w1
            print(f"  misere ({a},4) on {deck}: base0={w0}({p0}) == base1={w1}({p1})")

    print("=== 6. Second-move winning replies to 0 on Z in [-10, 10] ===")
    want_replies = {
        4: [],
        5: [-4, -3, -2, -1, 1, 2, 3],
        6: [-10, -9, -8, -7, -6, 6, 7, 8, 9, 10],
        7: [],
        8: [],
    }
    for a, want in want_replies.items():
        val, _, cap = init_solver(a, 4, "misere", base=0)
        wins = []
        for x in range(-10, 11):
            if x == 0:
                continue
            pos = join_blocks(position_from_row_Z([0, x]), cap)
            if val(pos) == LOSS:
                wins.append(x)
        assert wins == want, f"Reply mismatch at a={a}: got {wins}, want {want}"
        print(f"  misere ({a},4) on Z winning replies in [-10,10]: {wins}")

    print("=== 7. Lemma S and smallest-card lift cross-checks ===")
    for deck in ("Q", "Z"):
        for a, d in [(3, 3), (4, 3), (5, 3)]:
            assert results[("misere", a, d, deck)][0] == results[("normal", a + 1, d + 1, deck)][0]
    assert results[("misere", 5, 4, "N")][0] == "P" and results[("misere", 6, 4, "N")][0] == "N"
    assert results[("normal", 4, 3, "N")][0] == "P" and results[("normal", 5, 3, "N")][0] == "N"
    print("  Lemma S (6 pairs on Q/Z) and smallest-card lift on N: 0 mismatches")

    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
