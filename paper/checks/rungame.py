"""An exact solver for the run game (the monotonic sequence game).

Two players take turns adding an unused card of a deck to the right end
of one row. The game ends when the row holds a rising run of a cards or
a falling run of d cards (the cards of a run need not be next to each
other). In normal play the player who completes a run wins; in misere
play that player loses. Decks: the integers 'Z', the whole numbers 'N'
(1, 2, 3, ...), the fractions 'Q' and the finite deck 'n' (1 to n).

Written for this folder by a documentation unit (an agent), without
reading the swarm's three solvers. The idea is the reviewer's state (a
different program): give every unused card v the label (f, g), where f
is the longest rising run of the row ending at a card below v and g the
longest falling run ending at a card above v. Playing v makes a rising
run of f + 1 and a falling run of g + 1 that end at v; the cards above v
get f at least f + 1 and the cards below get g at least g + 1. So the
labels of the unused cards decide everything still to come; the used
cards can be forgotten. f only rises with the card and g only falls, so
cards of one label sit together: a position is the list of blocks of
unused cards with equal labels, low to high, with their sizes.

A finite block at or above its cap C(a - f, d - g) is stored at the cap.
That every size at or above the cap gives the same outcome is Albert et
al.'s Proposition 6 (2009) with infinite ends, as re-proved by the
falsifier and the reviewer; see the README. With the base cap 1 the root
cap is their Proposition 6 bound (69 for misere (5,4)); base 0, the
units' sharper misere cap (34 at the root of misere (5,4)), is used for
the larger misere runs, and base 1 is run beside it as a check.
"""
# Standard Library
import sys
from functools import lru_cache

# Sizes of the infinite blocks.
LOW = -1  # unbounded below: the bottom end of Z
HIGH = -2  # unbounded above: the top end of Z and N
BOTH = -3  # the whole of Z, before the first card
DENSE = -4  # an interval of Q
WIN, DRAW, LOSS = 1, 0, -1  # the outcome for the player to move
NAME = {WIN: 'N', DRAW: 'D', LOSS: 'P'}


def init_position(deck, n=None):
    """The empty row: one block of label (0, 0)."""
    size = {'Z': BOTH, 'N': HIGH, 'Q': DENSE, 'n': n}[deck]
    return ((0, 0, size), )


def init_caps(a, d, base):
    """C(x, y) = C(x - 1, y) + C(x, y - 1) + 1, C = base on a dead block."""

    @lru_cache(maxsize=None)
    def cap(x, y):
        if x <= 1 or y <= 1:
            return base
        return cap(x - 1, y) + cap(x, y - 1) + 1

    return lambda f, g: max(1, cap(a - f, d - g))


def join(blocks, cap):
    """Drop empty blocks, merge equal neighbours, cap finite sizes."""
    out = []
    for f, g, s in blocks:
        if s == 0:
            continue
        if out and out[-1][:2] == (f, g):
            t = out[-1][2]
            if t == DENSE or s == DENSE:
                s = DENSE
            elif t < 0 or s < 0:
                s = min(t, s)  # an infinite end absorbs a finite block
            else:
                s = s + t
            out.pop()
        out.append((f, g, s))
    if cap is None:
        return tuple(out)
    return tuple((f, g, s if s < 0 else min(s, cap(f, g)))
                 for f, g, s in out)


def splits(s, low_cap, high_cap):
    """(cards below, cards above) the new card inside a block of size s."""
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
    """Yield (ends the game?, next position) for every move."""
    for j, (f, g, s) in enumerate(pos):
        if f + 1 >= a or g + 1 >= d:
            yield True, None
            continue
        low = [(f2, max(g2, g + 1), s2) for f2, g2, s2 in pos[:j]]
        high = [(max(f2, f + 1), g2, s2) for f2, g2, s2 in pos[j + 1:]]
        caps = (cap(f, g + 1), cap(f + 1, g)) if cap else (0, 0)
        for below, above in splits(s, *caps):
            yield False, join(low + [(f, g + 1, below), (f + 1, g, above)]
                              + high, cap)


def init_solver(a, d, play, base=1, capped=True):
    """A memoised solver; play is 'normal' or 'misere'.

    The base cap 0 holds in misere play only (a card in a dead block
    loses at once); normal play always uses base 1.
    """
    if play == 'normal':
        base = 1
    cap = init_caps(a, d, base) if capped else None
    end = WIN if play == 'normal' else LOSS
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
    """Return ('N', 'P' or 'D', positions stored)."""
    sys.setrecursionlimit(10000)
    value, memo, cap = init_solver(a, d, play, base, capped)
    pos = init_position(deck, n)
    if cap is not None:
        pos = join(pos, cap)
    return NAME[value(pos)], len(memo)


def labels(row, v):
    """(f, g) of the unused card v after the row."""
    up, down = ends(row)
    f = max([0] + [u for u, w in zip(up, row) if w < v])
    g = max([0] + [t for t, w in zip(down, row) if w > v])
    return f, g


def ends(row):
    """Longest rising and falling runs ending at each card of the row."""
    up, down = [], []
    for j, v in enumerate(row):
        up.append(1 + max([0] + [up[i] for i in range(j) if row[i] < v]))
        down.append(1 + max([0] + [down[i] for i in range(j)
                                   if row[i] > v]))
    return up, down


def position_from_row(row):
    """The block position of a nonempty row of integers on the deck Z."""
    lo, hi = min(row), max(row)
    blocks = [labels(row, lo - 1) + (LOW, )]
    for v in range(lo, hi + 1):
        if v not in row:
            blocks.append(labels(row, v) + (1, ))
    blocks.append(labels(row, hi + 1) + (HIGH, ))
    return blocks


def runs(row):
    """Longest rising and longest falling run (subsequence) of a row."""
    up, down = ends(row)
    return max(up, default=0), max(down, default=0)
