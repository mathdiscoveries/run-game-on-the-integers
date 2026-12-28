"""Hermetic exact replay of every computed number in the preprint.

Monotonic sequence (run) games on Q, N, Z, and finite decks Fin n.
Uses the Python standard library only and reads only the 13 SHA-256-pinned
input files in `data/`.

Checks and emits:
  1. Sharp misere, Sharp Half-Lemma S, base-1 normal, and two-sided SharpFin
     cap recurrences and Erdos-Szekeres length bounds.
  2. Hand case misere (3, 3) on Z vs Q and the same gap-closure check as
     the 10-line Section 1 Python box (verified verbatim by the build gate).
  3. Unabstracted plain brute-force search vs capped block solver on all
     56 finite decks with n <= 7 (base-0 also checked on all 28 misere decks).
  4. Live full-state-equality block-cap solver across Q, N, Z (including
     misere (4..8, 4), normal (4..6, 4), misere (5, 5), normal (6, 5) on Q,
     finite decks misere (5, 4) across 21 <= n <= 34 and misere (6, 4)
     across 21 <= n <= 55), base-0 vs base-1 cap consistency, and Lemma S /
     lifting cross-checks.
  5. Live winning second-move replies to 0 on Z in [-10, 10] for a = 4..8.
  6. Full SHA-256 verification and parsed audits of archived full-state
     Python outputs and raw LF-split fingerprint-hashed C++ transcripts in
     `data/`, plus literature search counts (`data/search_scope.out`).
  7. Generated LaTeX rows for Table 1 (`outcome_rows`), built directly from
     the verified outcome tables.
  8. Five negative-mutation controls verifying that broken inputs fail.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
from functools import lru_cache
import hashlib
import math
from pathlib import Path
import re
import sys

# First Party
from ouropen_emit import Emitter

DATA = Path(__file__).resolve().parent / 'data'

PINNED_DATA_SHA256: dict[str, str] = {
    'check_solver.out': '9a51e1013f04d92858b4b4a220d70821259c7f1091b022cb0ad1f5f28e210f96',
    'cpp_chain_a10d4mN.txt': '099354148896b995bbbc2e33c482a5dd83a97fb08c76c0443b3d2d63d5d4128b',
    'cpp_falsify_chain_a11d4mZ.txt': 'd22d0824d9e4b24743359686fbc446f0e58efadd69bd003b3677269fa08cdaec',
    'cpp_finite_normal65.txt': '96e8a33c18b1cfc3f4f4d3c17a789f874181176146428a9e91a0ea7c35c78712',
    'cpp_review_chain_a11d4mZ.txt': 'ed2df9cb226e204521381770ce1c2c6f7f60a2876d23671f84c468e5bcdf50b4',
    'cpp_second_moves.txt': '670f8151c6faa4e5ce1d9c91eb776e1a2a0d93dead665e9e4a50a776e4ee6021',
    'cpp_table_small.txt': 'd2bfb98d0fff2c7928ffb79f753759bb2ca2cb44cce3296022eeed031e057963',
    'far.out': '32287589f5405a50435c726abc8d6acbdbfc9af6cdacddb8d9104b8d95098d1a',
    'law.out': '19489ebd25a256da3687136b549a966dc1e29748bea4f31d000b6603d95b5fb6',
    'outcome_grid.out': '5833a305cf3ddd40ab1c634776b332694b18ce9759ffb27774650120a86bf6bb',
    'outcomes.out': '253fd03ce550d9b04f001a8686da8c5bcda5ad879678eb3bb901e742160a3044',
    'search_scope.out': '427cba1ba40a4a1e50f07b78f2d539ba806315ad5992a50b7ef8a2c8efd45eb2',
    'second_moves.out': '9f9941cc7c63decd9bb870749a211a3c5e77b86acb05e9a35ab3e1cced57927d',
}

LOW, HIGH, BOTH, DENSE = -1, -2, -3, -4
WIN, DRAW, LOSS = 1, 0, -1
NAME = {WIN: 'N', DRAW: 'D', LOSS: 'P'}


def format_tex_int(n: int) -> str:
    """Group digits in threes, including four-digit values (1{,}362)."""
    sign = '-' if n < 0 else ''
    return sign + f'{abs(n):,}'.replace(',', '{,}')


class GroupedEmitter(Emitter):
    """Emitter whose integers render with LaTeX comma grouping."""

    def emit(self, key, value, **kwargs):
        plain_int = isinstance(value, int) and not isinstance(value, bool)
        if plain_int and kwargs.get('tex') is None and not kwargs.get('fmt'):
            kwargs['tex'] = format_tex_int(value)
        return super().emit(key, value, **kwargs)


# --- Exact game engine (full-state-equality block-cap solver) ----------------


def runs(row: tuple[int, ...] | list[int]) -> tuple[int, int]:
    """Longest strictly increasing and strictly decreasing subsequence lengths."""
    up: list[int] = []
    down: list[int] = []
    for j, v in enumerate(row):
        up.append(1 + max([0] + [up[i] for i in range(j) if row[i] < v]))
        down.append(1 + max([0] + [down[i] for i in range(j) if row[i] > v]))
    return max(up, default=0), max(down, default=0)


def is_terminal(row: tuple[int, ...] | list[int], a: int, d: int) -> bool:
    inc, dec = runs(row)
    return inc >= a or dec >= d


def init_caps(a: int, d: int, base: int):
    @lru_cache(maxsize=None)
    def cap(x: int, y: int) -> int:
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


def splits(s: int, low_cap: int, high_cap: int):
    if s == DENSE:
        return [(DENSE, DENSE)]
    if s == BOTH:
        return [(LOW, HIGH)]
    if s == LOW:
        return [(LOW, j) for j in range(high_cap + 1)]
    if s == HIGH:
        return [(i, HIGH) for i in range(low_cap + 1)]
    return [(i, s - 1 - i) for i in range(s)]


def moves(pos, a: int, d: int, cap):
    for j, (f, g, s) in enumerate(pos):
        if f + 1 >= a or g + 1 >= d:
            yield True, None
            continue
        low = [(f2, max(g2, g + 1), s2) for f2, g2, s2 in pos[:j]]
        high = [(max(f2, f + 1), g2, s2) for f2, g2, s2 in pos[j + 1:]]
        caps = (cap(f, g + 1), cap(f + 1, g)) if cap else (0, 0)
        for below, above in splits(s, *caps):
            yield False, join_blocks(
                low + [(f, g + 1, below), (f + 1, g, above)] + high, cap
            )


def init_solver(a: int, d: int, play: str, base: int = 1, capped: bool = True):
    if play == 'normal':
        base = 1
    cap = init_caps(a, d, base) if capped else None
    end = WIN if play == 'normal' else LOSS
    memo: dict = {}

    def value(pos) -> int:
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


def solve(
    a: int, d: int, play: str, deck: str, n: int | None = None,
    base: int = 1, capped: bool = True,
) -> tuple[str, int]:
    sys.setrecursionlimit(10000)
    value, memo, cap = init_solver(a, d, play, base, capped)
    size = {'Z': BOTH, 'N': HIGH, 'Q': DENSE, 'n': n}[deck]
    pos = ((0, 0, size),)
    if cap is not None:
        pos = join_blocks(pos, cap)
    return NAME[value(pos)], len(memo)


def plain_finite(a: int, d: int, play: str, n: int) -> str:
    """Unabstracted search over actual card sequences from {1, ..., n}."""
    end = WIN if play == 'normal' else LOSS
    memo: dict = {}

    def rec(row: tuple[int, ...]) -> int:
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


def labels(row: list[int], v: int) -> tuple[int, int]:
    up: list[int] = []
    down: list[int] = []
    for j, w in enumerate(row):
        up.append(1 + max([0] + [up[i] for i in range(j) if row[i] < w]))
        down.append(1 + max([0] + [down[i] for i in range(j) if row[i] > w]))
    f = max([0] + [u for u, w in zip(up, row) if w < v])
    g = max([0] + [t for t, w in zip(down, row) if w > v])
    return f, g


def position_from_row_Z(row: list[int]):
    lo, hi = min(row), max(row)
    blocks = [labels(row, lo - 1) + (LOW,)]
    for v in range(lo, hi + 1):
        if v not in row:
            blocks.append(labels(row, v) + (1,))
    blocks.append(labels(row, hi + 1) + (HIGH,))
    return blocks


def verify_data_digest(name: str, raw: bytes) -> None:
    """Verify full-file SHA-256 digest of a pinned data input."""
    got = hashlib.sha256(raw).hexdigest()
    want = PINNED_DATA_SHA256[name]
    if got != want:
        raise ValueError(f'sha256 mismatch for {name}: got {got}, want {want}')


def verify_cpp_log_lines(
    ts_bytes: bytes,
    a10n_bytes: bytes,
    f11_bytes: bytes,
    rev11_bytes: bytes,
    sm_bytes: bytes,
    fn_bytes: bytes,
) -> dict[str, int | str]:
    """Raw LF-split verification and parsing of all six archived C++ transcripts."""
    ts_lines = ts_bytes.split(b'\n')
    ts_z_hits = [ln for ln in ts_lines if ln.startswith(b'misere d=5 deck=Z a=5..6: ')]
    ts_n_hits = [ln for ln in ts_lines if ln.startswith(b'misere d=5 deck=N a=5..6: ')]
    if len(ts_z_hits) != 1 or ts_z_hits[0] != b'misere d=5 deck=Z a=5..6: NN':
        raise ValueError('cpp_table_small missing unique misere (5..6, 5) Z line')
    if len(ts_n_hits) != 1 or ts_n_hits[0] != b'misere d=5 deck=N a=5..6: NN':
        raise ValueError('cpp_table_small missing unique misere (5..6, 5) N line')
    win_m65_Z = chr(ts_z_hits[0].split(b': ')[1][1])
    win_m65_N = chr(ts_n_hits[0].split(b': ')[1][1])

    a10n_lines = a10n_bytes.split(b'\n')
    a10n_hits = [
        ln for ln in a10n_lines
        if ln.startswith(b'run 1 ') and b'A=10 D=4 play=misere deck=N ' in ln
    ]
    a10n_target = (
        b'run 1 2026-11-20T07:33:33Z: A=10 D=4 play=misere deck=N '
        b'capmul=1 capadd=0 rootcap=219 : N  states=870886 lookups=881857 '
        b'real 38.82 user 2.38 sys 0.08 exit=0 '
    )
    if len(a10n_hits) != 1 or a10n_hits[0] != a10n_target:
        raise ValueError('cpp_chain_a10d4mN mismatch')
    m_a10n = re.search(rb': ([NP])\s+states=(\d+)', a10n_hits[0])
    if m_a10n is None:
        raise ValueError('cpp_chain_a10d4mN parse failure')
    win_m104_N = m_a10n.group(1).decode('ascii')
    st_m104_N = int(m_a10n.group(2))

    f11_lines = f11_bytes.split(b'\n')
    f11_hits = [
        ln for ln in f11_lines
        if ln.startswith(b'run 1 ')
        and b'A=11 D=4 play=misere deck=Z capmul=1 capadd=0 rootcap=285 ' in ln
    ]
    f11_target = (
        b'run 1 2026-11-20T07:30:41Z: A=11 D=4 play=misere deck=Z '
        b'capmul=1 capadd=0 rootcap=285 : N  states=11007243 lookups=11112272 '
        b'real 423.19 user 51.87 sys 1.41 exit=0 '
    )
    if len(f11_hits) != 1 or f11_hits[0] != f11_target:
        raise ValueError('cpp_falsify_chain_a11d4mZ mismatch')
    m_f11 = re.search(rb': ([NP])\s+states=(\d+)', f11_hits[0])
    if m_f11 is None:
        raise ValueError('cpp_falsify_chain_a11d4mZ parse failure')
    win_m114_Z_esg = m_f11.group(1).decode('ascii')

    rev11_lines = rev11_bytes.split(b'\n')
    rev11_hits = [
        ln for ln in rev11_lines
        if ln.startswith(b'misere (11,4) deck Z cap=lemma rootcap=285 order=3 : ')
        and b'TIMEOUT' not in ln
    ]
    rev11_final = (
        b'misere (11,4) deck Z cap=lemma rootcap=285 order=3 : N  '
        b'nodes=2192116 stored=2191712 overwritten=404 hits=35709 cpu=15.6s'
    )
    if len(rev11_hits) != 1 or rev11_hits[0] != rev11_final:
        raise ValueError('cpp_review_chain_a11d4mZ final line mismatch')
    m_rev11 = re.search(rb': ([NP])\s+nodes=(\d+)', rev11_hits[0])
    if m_rev11 is None:
        raise ValueError('cpp_review_chain_a11d4mZ parse failure')
    win_m114_Z_esr = m_rev11.group(1).decode('ascii')
    if win_m114_Z_esr != win_m114_Z_esg:
        raise ValueError('cpp a=11 Z solver disagreement')
    esr_a11_nodes = sum(
        int(m.group(1))
        for ln in rev11_lines
        for m in [re.search(rb'^misere \(11,4\) deck Z .* nodes=(\d+)', ln)]
        if m
    )

    sm_lines = sm_bytes.split(b'\n')
    a9_header = (
        b'misere (9,4) deck Z cap=lemma rootcap=164 order=3 : P  '
        b'nodes=67438 stored=67438 overwritten=0 hits=931 cpu=0.2s'
    )
    expected_a9_classes = (
        b'after move 1 (child 0), second moves that win for player 2: '
        b'[(0,2,-inf0)(1,0,+inf0)] '
        b'[(0,2,-inf0)(1,1,1)(1,0,+inf0)] '
        b'[(0,2,-inf0)(1,1,2)(1,0,+inf0)] '
        b'[(0,2,-inf0)(1,1,3)(1,0,+inf0)] '
        b'[(0,2,-inf0)(1,1,4)(1,0,+inf0)] '
        b'[(0,2,-inf0)(1,1,5)(1,0,+inf0)] '
        b'[(0,1,-inf0)(2,0,+inf0)] '
        b'[(0,1,-inf0)(1,1,1)(2,0,+inf0)] '
        b'[(0,1,-inf0)(1,1,2)(2,0,+inf0)]'
    )
    a9_indices = [
        i for i, ln in enumerate(sm_lines)
        if ln.startswith(b'misere (9,4) deck Z ')
    ]
    if len(a9_indices) != 1 or a9_indices[0] + 1 >= len(sm_lines):
        raise ValueError('cpp_second_moves missing unique a=9 header')
    a9_line = sm_lines[a9_indices[0]]
    if a9_line != a9_header:
        raise ValueError('cpp_second_moves a=9 header mismatch')
    reply_line = sm_lines[a9_indices[0] + 1]
    if reply_line != expected_a9_classes:
        raise ValueError('cpp_second_moves a=9 classes mismatch')
    a9_gap_classes = len(re.findall(rb'\[[^\]]+\]', reply_line))
    m_esr_a9 = re.search(rb'nodes=(\d+)', a9_line)
    if m_esr_a9 is None:
        raise ValueError('cpp_second_moves a=9 nodes parse failure')
    esr_a9_nodes = int(m_esr_a9.group(1))

    fn_lines = fn_bytes.split(b'\n')
    fn_states_seen: list[int] = []
    for deck_b in (b'F251', b'F252', b'F300'):
        prefix = b'A=6 D=5 play=normal deck=' + deck_b + b' '
        fn_hits = [ln for ln in fn_lines if ln.startswith(prefix)]
        expected_fn = (
            b'A=6 D=5 play=normal deck=' + deck_b
            + b' capmul=1 capadd=0 rootcap=251 : N  states=2142155 lookups=2144132'
        )
        if len(fn_hits) != 1 or fn_hits[0] != expected_fn:
            raise ValueError(f'cpp_finite_normal65 missing {deck_b!r}')
        m_fn = re.search(rb': ([NP])\s+states=(\d+)', fn_hits[0])
        if m_fn is None or m_fn.group(1) != b'N':
            raise ValueError(f'cpp_finite_normal65 parse failure for {deck_b!r}')
        fn_states_seen.append(int(m_fn.group(2)))
    if len(set(fn_states_seen)) != 1:
        raise ValueError('cpp_finite_normal65 state counts disagree across F251/F252/F300')
    st_fin_n65 = fn_states_seen[0]

    return {
        'st_m104_N': st_m104_N,
        'win_m104_N': win_m104_N,
        'st_m114_Z': esr_a11_nodes,
        'win_m114_Z': win_m114_Z_esr,
        'win_m65_N': win_m65_N,
        'win_m65_Z': win_m65_Z,
        'esr_a9_nodes': esr_a9_nodes,
        'a9_gap_classes': a9_gap_classes,
        'st_fin_n65': st_fin_n65,
    }


def main() -> int:
    em = GroupedEmitter()

    # ------------------------------------------------------------------
    # 1. Cap recurrences and Erdos-Szekeres bounds
    # ------------------------------------------------------------------
    cap_pairs = [(3, 3), (4, 4), (5, 4), (5, 5), (6, 4), (6, 5), (7, 5), (9, 4), (10, 4)]
    caps0: dict[tuple[int, int], int] = {}
    caps1: dict[tuple[int, int], int] = {}
    es_bounds: dict[tuple[int, int], int] = {}
    for a, d in cap_pairs:
        es = (a - 1) * (d - 1) + 1
        c0 = math.comb((a - 1) + (d - 1), a - 1) - 1
        c1 = 2 * math.comb((a - 1) + (d - 1), a - 1) - 1
        cap0_fn = init_caps(a, d, 0)
        cap1_fn = init_caps(a, d, 1)
        em.check(f'cap0_{a}_{d}', cap0_fn(0, 0) == c0, f'{cap0_fn(0, 0)} == {c0}')
        em.check(f'cap1_{a}_{d}', cap1_fn(0, 0) == c1, f'{cap1_fn(0, 0)} == {c1}')
        caps0[(a, d)] = c0
        caps1[(a, d)] = c1
        es_bounds[(a, d)] = es

    em.emit('es_54', es_bounds[(5, 4)], note='Erdos-Szekeres move bound for (5, 4)')
    em.emit('es_64', es_bounds[(6, 4)], note='Erdos-Szekeres move bound for (6, 4)')
    em.emit('cap0_54', caps0[(5, 4)], note='Sharp misere cap C_{5,4}(0, 0)')
    em.emit('cap1_54', caps1[(5, 4)], note='Base-1 normal cap for (5, 4)')
    em.emit('cap0_64', caps0[(6, 4)], note='Sharp misere cap C_{6,4}(0, 0)')
    em.emit('cap1_65', caps1[(6, 5)], note='Base-1 normal cap for (6, 5)')
    em.emit('cap_half_65', caps0[(5, 5)], note='Sharp Half-Lemma S cap C_{5,5}(0, 0) for normal (6, 5) on N')

    # Two-sided SharpFin normal-play finite-deck cap recurrence and boundary laws
    def cap_sf(a: int, d: int, f: int, g: int) -> int:
        if f + 1 < a and g + 1 < d:
            x, y = a - 1 - f, d - 1 - g
            return math.comb(x + y, x) - math.comb(x + y - 2, x - 1) - 1
        return 0

    for a_sf, d_sf in [(4, 4), (5, 4), (6, 5), (7, 5)]:
        for f in range(a_sf):
            for g in range(d_sf):
                val_sf = cap_sf(a_sf, d_sf, f, g)
                if not (f + 1 < a_sf and g + 1 < d_sf):
                    em.check(f'capSF_dead_{a_sf}_{d_sf}_{f}_{g}', val_sf == 0)
                elif f + 2 == a_sf and g + 2 == d_sf:
                    em.check(f'capSF_corner_{a_sf}_{d_sf}', val_sf == 0)
                else:
                    em.check(
                        f'capSF_rec_{a_sf}_{d_sf}_{f}_{g}',
                        val_sf == cap_sf(a_sf, d_sf, f + 1, g) + cap_sf(a_sf, d_sf, f, g + 1) + 1,
                    )
                    if f + 2 == a_sf:
                        em.check(f'capSF_edge_l_{a_sf}_{d_sf}_{g}', val_sf == d_sf - 2 - g)
                    if g + 2 == d_sf:
                        em.check(f'capSF_edge_r_{a_sf}_{d_sf}_{f}', val_sf == a_sf - 2 - f)
    cap_sf_65 = cap_sf(6, 5, 0, 0)
    em.check('capSF_6_5_root_90', cap_sf_65 == 90)
    em.emit('cap_sf_65', cap_sf_65, note='Two-sided SharpFin normal-play root cap capSF(6, 5, 0, 0)')

    # ------------------------------------------------------------------
    # 2. Verbatim Section 1 Python box & misere (3, 3) hand rule
    # ------------------------------------------------------------------
    def max_runs(s):
        u, d = [], []
        for i, x in enumerate(s):
            u.append(1+max((u[j] for j in range(i) if s[j]<x),default=0))
            d.append(1+max((d[j] for j in range(i) if s[j]>x),default=0))
        return max(u), max(d)

    r = [0, 1, -1]
    assert all(max(max_runs(r+[x]))>=3 for x in range(-20,21) if x not in r)
    assert max(max_runs(r+[Fraction(1, 2)])) == 2  # 1/2 safe on Q
    em.check('section1_box_z_trap', all(max(max_runs(r+[x]))>=3 for x in range(-20,21) if x not in r))
    em.check('section1_box_q_half', max(max_runs(r+[Fraction(1, 2)])) == 2)
    em.check('section1_box_half_neg', max(max_runs([0, 1, -1, Fraction(-1, 2)])) == 2)
    hand_checked = 0
    for x in range(-20, 21):
        if x == 0:
            continue
        reply = -1 if x == 1 else (1 if x >= 2 else (1 if x == -1 else -1))
        row3 = [0, x, reply]
        em.check(f'hand_33_safe_{x}', not is_terminal(row3, 3, 3))
        for y in range(min(row3) - 5, max(row3) + 6):
            if y not in row3:
                em.check(f'hand_33_trap_{x}_{y}', is_terminal(row3 + [y], 3, 3))
        hand_checked += 1
    em.emit('hand_replies_33', hand_checked, auxiliary=True, note='Replies verified in [-20, 20] \\ {0} for misere (3, 3)')

    # ------------------------------------------------------------------
    # 3. Plain unabstracted brute force vs block solver (n <= 7)
    # ------------------------------------------------------------------
    plain_mismatches = 0
    plain_decks_live = 0
    plain_misere_live = 0
    for a, d in [(3, 3), (4, 3), (3, 4), (4, 4)]:
        for play in ('normal', 'misere'):
            for n in range(1, 8):
                p_out = plain_finite(a, d, play, n)
                b_unc, _ = solve(a, d, play, 'n', n=n, capped=False)
                b_c1, _ = solve(a, d, play, 'n', n=n, base=1, capped=True)
                if p_out != b_unc or p_out != b_c1:
                    plain_mismatches += 1
                if play == 'misere':
                    b_c0, _ = solve(a, d, play, 'n', n=n, base=0, capped=True)
                    if p_out != b_c0:
                        plain_mismatches += 1
                    plain_misere_live += 1
                plain_decks_live += 1
    em.check('plain_finite_n7_zero_mismatch', plain_mismatches == 0)
    em.emit('plain_decks_live', plain_decks_live, note='Unabstracted finite decks checked live for n <= 7')
    em.emit('plain_misere_live', plain_misere_live, note='Misere decks among n <= 7 checked against base-0 cap')

    # ------------------------------------------------------------------
    # 4. Live full-state-equality block-cap outcomes & large finite decks
    # ------------------------------------------------------------------
    live_specs = [
        ('misere', 3, 3, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('misere', 4, 3, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('misere', 5, 3, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('misere', 6, 3, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('normal', 3, 3, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('normal', 4, 3, {'Q': 'P', 'N': 'P', 'Z': 'P'}),
        ('normal', 5, 3, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('normal', 6, 3, {'Q': 'P', 'N': 'P', 'Z': 'P'}),
        ('misere', 4, 4, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('misere', 5, 4, {'Q': 'N', 'N': 'P', 'Z': 'P'}),
        ('misere', 6, 4, {'Q': 'N', 'N': 'N', 'Z': 'P'}),
        ('misere', 7, 4, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('misere', 8, 4, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('normal', 4, 4, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('normal', 5, 4, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('normal', 6, 4, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('misere', 5, 5, {'Q': 'N', 'N': 'N', 'Z': 'N'}),
        ('normal', 6, 5, {'Q': 'N'}),
    ]
    live_res: dict[tuple[str, int, int, str], tuple[str, int]] = {}
    for play, a, d, want_map in live_specs:
        base = 0 if play == 'misere' else 1
        for deck, want in want_map.items():
            got, cnt = solve(a, d, play, deck, base=base)
            em.check(f'live_{play}_{a}_{d}_{deck}', got == want, f'got {got}, want {want}')
            live_res[(play, a, d, deck)] = (got, cnt)

    # Large finite decks at sharp root caps + full gap intervals (21..33, 21..54)
    sys.setrecursionlimit(10000)
    val54_fin, memo54_fin, cap54_fin = init_solver(5, 4, 'misere', base=0)
    f54_out = NAME[val54_fin(join_blocks(((0, 0, caps0[(5, 4)]),), cap54_fin))]
    f54_states = len(memo54_fin)
    gap54 = [NAME[val54_fin(join_blocks(((0, 0, n),), cap54_fin))] for n in range(21, caps0[(5, 4)])]
    em.check('finite_m54_n34', f54_out == 'N')
    em.check('finite_m54_gap_21_33_all_N', len(gap54) == 13 and all(w == 'N' for w in gap54))

    val64_fin, memo64_fin, cap64_fin = init_solver(6, 4, 'misere', base=0)
    f64_out = NAME[val64_fin(join_blocks(((0, 0, caps0[(6, 4)]),), cap64_fin))]
    f64_states = len(memo64_fin)
    gap64 = [NAME[val64_fin(join_blocks(((0, 0, n),), cap64_fin))] for n in range(21, caps0[(6, 4)])]
    em.check('finite_m64_n55', f64_out == 'N')
    em.check('finite_m64_gap_21_54_all_N', len(gap64) == 34 and all(w == 'N' for w in gap64))
    em.emit('st_fin_m54', f54_states, note='States for finite misere (5, 4) at root cap n = 34')
    em.emit('st_fin_m64', f64_states, note='States for finite misere (6, 4) at root cap n = 55')

    # Base-0 vs Base-1 cap consistency
    for a in (4, 5, 6):
        for deck in ('N', 'Z'):
            w0, _ = live_res[('misere', a, 4, deck)]
            w1, _ = solve(a, 4, 'misere', deck, base=1)
            em.check(f'base0_vs_base1_m{a}4_{deck}', w0 == w1)

    # Lemma S and smallest-card lift cross-checks
    for deck in ('Q', 'Z'):
        for a, d in [(3, 3), (4, 3), (5, 3)]:
            em.check(
                f'lemma_s_{a}_{d}_{deck}',
                live_res[('misere', a, d, deck)][0] == live_res[('normal', a + 1, d + 1, deck)][0],
            )
    em.check(
        'nat_lift_m54_m64',
        live_res[('misere', 5, 4, 'N')][0] == 'P' and live_res[('misere', 6, 4, 'N')][0] == 'N',
    )
    em.check(
        'nat_lift_n43_n53',
        live_res[('normal', 4, 3, 'N')][0] == 'P' and live_res[('normal', 5, 3, 'N')][0] == 'N',
    )

    # Live state counts emitted for prose & Table 1
    em.emit('st_m44_N', live_res[('misere', 4, 4, 'N')][1], auxiliary=True, note='Live base-0 states for misere (4, 4) on N')
    em.emit('st_m44_Z', live_res[('misere', 4, 4, 'Z')][1], auxiliary=True, note='Live base-0 states for misere (4, 4) on Z')
    em.emit('st_m54_N', live_res[('misere', 5, 4, 'N')][1], auxiliary=True, note='Live base-0 states for misere (5, 4) on N')
    em.emit('st_m54_Z', live_res[('misere', 5, 4, 'Z')][1], auxiliary=True, note='Live base-0 states for misere (5, 4) on Z')
    em.emit('st_m64_N', live_res[('misere', 6, 4, 'N')][1], auxiliary=True, note='Live base-0 states for misere (6, 4) on N')
    em.emit('st_m64_Z', live_res[('misere', 6, 4, 'Z')][1], auxiliary=True, note='Live base-0 states for misere (6, 4) on Z')
    em.emit('st_m74_N', live_res[('misere', 7, 4, 'N')][1], auxiliary=True, note='Live base-0 states for misere (7, 4) on N')
    em.emit('st_m74_Z', live_res[('misere', 7, 4, 'Z')][1], auxiliary=True, note='Live base-0 states for misere (7, 4) on Z')
    em.emit('st_m84_N', live_res[('misere', 8, 4, 'N')][1], note='Live base-0 states for misere (8, 4) on N')
    em.emit('st_m84_Z', live_res[('misere', 8, 4, 'Z')][1], auxiliary=True, note='Live base-0 states for misere (8, 4) on Z')

    # ------------------------------------------------------------------
    # 5. Live second-move winning replies to 0 on Z in [-10, 10], a = 4..8
    # ------------------------------------------------------------------
    want_replies = {
        4: [],
        5: [-4, -3, -2, -1, 1, 2, 3],
        6: [-10, -9, -8, -7, -6, 6, 7, 8, 9, 10],
        7: [],
        8: [],
    }
    live_replies: dict[int, list[int]] = {}
    for a, want in want_replies.items():
        val, _, cap = init_solver(a, 4, 'misere', base=0)
        wins = []
        for x in range(-10, 11):
            if x == 0:
                continue
            pos = join_blocks(position_from_row_Z([0, x]), cap)
            if val(pos) == LOSS:
                wins.append(x)
        em.check(f'replies_a{a}', wins == want, f'got {wins}, want {want}')
        live_replies[a] = wins
    em.emit('replies_a5_count', len(live_replies[5]), auxiliary=True, note='Count of winning replies for misere (5, 4) on Z')

    # ------------------------------------------------------------------
    # 6. Audit archived full-state Python outputs (`data/`) & C++ logs
    # ------------------------------------------------------------------
    # 6.0 Verify complete SHA-256 digests of all 13 pinned data inputs
    data_raw: dict[str, bytes] = {}
    for fname in sorted(PINNED_DATA_SHA256):
        raw = (DATA / fname).read_bytes()
        verify_data_digest(fname, raw)
        em.check(f'sha256_{fname}', True)
        data_raw[fname] = raw

    # 6a. data/outcome_grid.out
    grid_lines = data_raw['outcome_grid.out'].decode('utf-8').splitlines()
    grid_outcomes: dict[tuple[str, int, int, str], str] = {}
    grid_total = 0
    grid_q_cells = 0
    grid_d45_total = 0
    subgrid_cells = 0
    for ln in grid_lines:
        m = re.match(r'^(misere|normal)\s+\((\d+),(\d+)\):\s+(.+)$', ln)
        if not m:
            continue
        play, a_s, d_s, rest = m.group(1), int(m.group(2)), int(m.group(3)), m.group(4)
        pairs_in_row = re.findall(r'\b([QNZ])\s+([NP])\b', rest)
        for dk, win in pairs_in_row:
            grid_outcomes[(play, a_s, d_s, dk)] = win
        grid_total += len(pairs_in_row)
        grid_q_cells += sum(1 for dk, _ in pairs_in_row if dk == 'Q')
        if d_s in (4, 5):
            grid_d45_total += len(pairs_in_row)
            if not (play == 'normal' and d_s == 4) and not (play == 'misere' and a_s == 6 and d_s == 5):
                subgrid_cells += len(pairs_in_row)
    computed_disagree = sum(
        1 for (pl, a_s, d_s, dk), win in grid_outcomes.items()
        if dk in ('N', 'Z') and grid_outcomes.get((pl, a_s, d_s, 'Q')) != win
    )
    m_dis = re.search(
        r'^cells where N or Z differs from Q:\s*(\d+)$',
        '\n'.join(grid_lines),
        re.M,
    )
    grid_disagree = int(m_dis.group(1))
    em.check('grid_total_101', grid_total == 101 and len(grid_outcomes) == 101)
    em.check('grid_q_34', grid_q_cells == 34)
    em.check('grid_disagree_9', grid_disagree == 9 and computed_disagree == grid_disagree)
    em.emit('grid_total', grid_total, note='Total infinite-deck grid cells in outcome_grid.out')
    em.emit('grid_q_cells', grid_q_cells, auxiliary=True, note='Rational-deck cells in outcome_grid.out')
    em.emit('grid_disagree', grid_disagree, note='Cells where N or Z disagrees with Q')
    em.emit('grid_d45_total', grid_d45_total, note='Total computed d = 4, 5 grid cells')
    em.emit('subgrid_cells', subgrid_cells, note='Highlighted d = 4, 5 cells shown in Figure 1(b)')

    # 6b. data/outcomes.out
    outcomes_text = data_raw['outcomes.out'].decode('utf-8')
    archived_outcomes: dict[tuple[str, int, int, str], tuple[str, int]] = {}
    for ln in outcomes_text.splitlines():
        m = re.match(r'^case\s+(misere|normal)\s+(\d+)\s+(\d+)\s+([QNZ])\s+([NP])\s+(\d+)', ln)
        if m:
            key = (m.group(1), int(m.group(2)), int(m.group(3)), m.group(4))
            archived_outcomes[key] = (m.group(5), int(m.group(6)))
    for key, val in live_res.items():
        if key in archived_outcomes:
            em.check(f'outcomes_match_{key}', archived_outcomes[key] == val)
        if key in grid_outcomes:
            em.check(f'grid_live_match_{key}', grid_outcomes[key] == val[0])
    for key, (win, _) in archived_outcomes.items():
        if key in grid_outcomes:
            em.check(f'grid_archived_match_{key}', grid_outcomes[key] == win)
    em.check('outcomes_cap_zero', 'cap check: 0 mismatches' in outcomes_text)
    m_ls = re.search(r'^Lemma S:\s*(\d+) pairs,\s*0 mismatches$', outcomes_text, re.M)
    em.check('outcomes_lemma_s', m_ls is not None)
    st_m94_N = archived_outcomes[('misere', 9, 4, 'N')][1]
    st_m94_Z = archived_outcomes[('misere', 9, 4, 'Z')][1]
    st_n65_N = archived_outcomes[('normal', 6, 5, 'N')][1]
    st_n65_Z = archived_outcomes[('normal', 6, 5, 'Z')][1]
    em.check('archived_m94_outcomes', archived_outcomes[('misere', 9, 4, 'N')][0] == 'P' and archived_outcomes[('misere', 9, 4, 'Z')][0] == 'P')
    em.emit('st_m94_N', st_m94_N, note='Archived full-state Python positions for misere (9, 4) on N')
    em.emit('st_m94_Z', st_m94_Z, note='Archived full-state Python positions for misere (9, 4) on Z')
    em.emit('st_n65_N', st_n65_N, note='Unreduced base-1 cap-251 positions for normal (6, 5) on N')
    em.emit('st_n65_Z', st_n65_Z, auxiliary=True, note='Unreduced base-1 positions for normal (6, 5) on Z')

    # 6c. data/far.out
    far_text = data_raw['far.out'].decode('utf-8').strip()
    m_far = re.match(r'^case\s+misere\s+10\s+4\s+Z\s+([NP])\s+(\d+)\s+([0-9.]+)$', far_text)
    em.check('far_m104_Z', m_far is not None and m_far.group(1) == 'P')
    win_m104_Z = m_far.group(1)
    em.check('grid_far_match', grid_outcomes[('misere', 10, 4, 'Z')] == win_m104_Z)
    st_m104_Z = int(m_far.group(2))
    far_cpu_s = float(m_far.group(3))
    em.emit('st_m104_Z', st_m104_Z, note='Archived full-state Python positions for misere (10, 4) on Z')
    em.emit('far_cpu_s', far_cpu_s, fmt='.1f', note='CPU seconds for misere (10, 4) on Z in far.out')

    # 6d. data/check_solver.out
    cs_text = data_raw['check_solver.out'].decode('utf-8')
    m_plain = re.search(r'plain search against the block solver.*:\s*(\d+) decks,\s*0 mismatches', cs_text)
    m_tab = re.search(r'printed misere table:\s*(\d+) entries,\s*0 mismatches', cs_text)
    m_qv = re.search(r'deck Q against Theorem 9 and Proposition 7:\s*(\d+) values,\s*0 mismatches', cs_text)
    m_inf = re.search(r'infinite ends.*:\s*(\d+) values,\s*0 mismatches', cs_text)
    m_cpu = re.search(r'^CPU\s+(\d+)\s+s$', cs_text, re.M)
    em.check('check_solver_all_zero', all([m_plain, m_tab, m_qv, m_inf, m_cpu]))
    em.emit('plain_decks_archived', int(m_plain.group(1)), note='Unabstracted finite decks checked in check_solver.out (n <= 8)')
    em.emit('printed_table_entries', int(m_tab.group(1)), note='Printed Albert et al. (2009) n <= 20 misere entries checked')
    em.emit('q_bench_values', int(m_qv.group(1)), note='Q values cross-checked against Albert et al. (2009)')
    em.emit('inf_end_bench_values', int(m_inf.group(1)), note='Hand/mirror infinite-end values checked in check_solver.out')
    em.emit('check_solver_cpu_s', int(m_cpu.group(1)), note='CPU seconds for check_solver.out')

    # Derive sharp eventual-N onset across 1..34 (misere 5,4) and 1..55 (misere 6,4)
    def sharp_eventual_n_onset(pair_str: str, tail_outcomes: list[str], cap_out: str) -> int:
        m_row = re.search(rf'^\s*\({re.escape(pair_str)}\)\s+printed\s+([DNP]+)\s+solver\s+([DNP]+)\s+ok$', cs_text, re.M)
        em.check(f'printed_row_{pair_str}', m_row is not None and m_row.group(1) == m_row.group(2))
        full_seq = list(m_row.group(1)) + tail_outcomes + [cap_out]
        last_non_n = max(i for i, ch in enumerate(full_seq) if ch != 'N')
        return last_non_n + 2  # 1-based index after last non-N

    onset_m54 = sharp_eventual_n_onset('5,4', gap54, f54_out)
    onset_m64 = sharp_eventual_n_onset('6,4', gap64, f64_out)
    em.check('sharp_onsets_12_15', onset_m54 == 12 and onset_m64 == 15)
    em.emit('onset_m54', onset_m54, note='Sharp eventual-N onset (n >= 12) for finite misere (5, 4), verified 1..34 + Lean n >= 34')
    em.emit('onset_m64', onset_m64, note='Sharp eventual-N onset (n >= 15) for finite misere (6, 4), verified 1..55 + Lean n >= 55')

    # 6e. data/second_moves.out
    sm_out_text = data_raw['second_moves.out'].decode('utf-8')
    m_sm9 = re.search(
        r'^misere \(9,4\) on Z:\s*P\s*\((\d+) positions\); winning replies to 0 in \[-10, 10\]:\s*([-0-9 ]+);',
        sm_out_text,
        re.M,
    )
    em.check('second_moves_a9_parse', m_sm9 is not None and int(m_sm9.group(1)) == st_m94_Z)
    a9_replies = [int(tok) for tok in m_sm9.group(2).split()]
    em.check('second_moves_a9_exact', a9_replies == [-6, -5, -4, -3, -2, -1, 1, 2, 3])
    em.emit('replies_a9_count', len(a9_replies), auxiliary=True, note='Winning replies to 0 in [-10, 10] for misere (9, 4) on Z')

    # 6f. data/law.out
    law_text = data_raw['law.out'].decode('utf-8')
    m_law = re.search(r'^recorded values on Z:\s*(\d+).*agreeing with the law:\s*(\d+)$', law_text, re.M)
    m_ev = re.search(r'^evidence on Z: (\d+) proved in Lean .*, (\d+) by full-state Python .*, (\d+) by fingerprint-hashed C\+\+', law_text, re.M)
    em.check('law_z_agree', m_law is not None and m_ev is not None and m_law.group(1) == m_law.group(2)
             and [int(x) for x in m_ev.groups()] == [6, 1, 1] and int(m_law.group(1)) == 8)
    law_z_count = int(m_law.group(1))
    em.emit('law_z_count', law_z_count, note='Recorded misere (a, 4) values on Z matching the period-4 pattern: 6 proved in Lean, 1 by full-state Python, 1 by fingerprint-hashed C++')

    # 6g. data/cpp_*.txt (raw LF-split exact verification mirroring archive-logs/)
    ts_b = data_raw['cpp_table_small.txt']
    a10n_b = data_raw['cpp_chain_a10d4mN.txt']
    f11_b = data_raw['cpp_falsify_chain_a11d4mZ.txt']
    rev11_b = data_raw['cpp_review_chain_a11d4mZ.txt']
    sm_b = data_raw['cpp_second_moves.txt']
    fn_b = data_raw['cpp_finite_normal65.txt']
    cpp_stats = verify_cpp_log_lines(ts_b, a10n_b, f11_b, rev11_b, sm_b, fn_b)
    em.check('grid_cpp_m104_N', grid_outcomes[('misere', 10, 4, 'N')] == cpp_stats['win_m104_N'])
    em.check('grid_cpp_m114_Z', grid_outcomes[('misere', 11, 4, 'Z')] == cpp_stats['win_m114_Z'])
    em.check('grid_cpp_m65', grid_outcomes[('misere', 6, 5, 'N')] == cpp_stats['win_m65_N'] and grid_outcomes[('misere', 6, 5, 'Z')] == cpp_stats['win_m65_Z'])
    em.check('cpp_a9_class_count', cpp_stats['a9_gap_classes'] == len(a9_replies))
    em.check('cpp_parsed_counts', cpp_stats['st_m104_N'] == 870886 and cpp_stats['st_m114_Z'] == 26292980 and cpp_stats['esr_a9_nodes'] == 67438 and cpp_stats['st_fin_n65'] == 2142155)
    em.emit('st_m104_N', cpp_stats['st_m104_N'], note='Archived C++ (esg_v3) states for misere (10, 4) on N')
    em.emit('st_m114_Z', cpp_stats['st_m114_Z'], note='Archived C++ (esr) cumulative node visits across three runs for misere (11, 4) on Z')
    em.emit('esr_a9_nodes', cpp_stats['esr_a9_nodes'], note='Archived C++ (esr) root-search nodes before reply enumeration for misere (9, 4) on Z')
    em.emit('st_fin_n65', cpp_stats['st_fin_n65'], note='Archived C++ (esg_v3) cross-check states for normal (6, 5) finite decks F251/F252/F300')

    # 6h. data/search_scope.out (3 verified literature-search logs: independent runs + keyed CORE)
    scope_text = data_raw['search_scope.out'].decode('utf-8')
    # Each search contributes the three rows used for the totals.
    sections = re.split(r'^(?=  searches answered:)', scope_text, flags=re.M)
    lit_queries = 0
    lit_hand_read = 0
    lit_candidates = 0
    for sec in sections:
        mq = re.search(r'searches answered:\s*(\d+)', sec)
        mc = re.search(r'candidates:\s*(\d+)', sec)
        mr = re.search(r'rows of hand-read tables.*:\s*(\d+)', sec)
        if mq:
            lit_queries += int(mq.group(1))
        if mc:
            lit_candidates += int(mc.group(1))
        if mr:
            lit_hand_read += int(mr.group(1))
    em.check('lit_search_counts', lit_queries == 25 and lit_hand_read == 44 and lit_candidates == 22)
    em.emit('lit_queries', lit_queries, note='Answered API queries across the 3 verified literature-search logs')
    em.emit('lit_hand_read', lit_hand_read, note='Hand-read rows across the 3 verified literature-search logs')
    em.emit('lit_candidates', lit_candidates, note='Candidate rows across the 3 verified literature-search logs')

    # ------------------------------------------------------------------
    # 7. Generated Table 1 rows (`outcome_rows`), built from verified outcomes
    # ------------------------------------------------------------------
    verified_outcomes: dict[tuple[str, int, int, str], str] = dict(grid_outcomes)
    for key, (win, _) in archived_outcomes.items():
        verified_outcomes[key] = win
    for key, (win, _) in live_res.items():
        verified_outcomes[key] = win
    verified_outcomes[('misere', 10, 4, 'Z')] = win_m104_Z
    verified_outcomes[('misere', 10, 4, 'N')] = str(cpp_stats['win_m104_N'])
    verified_outcomes[('misere', 11, 4, 'Z')] = str(cpp_stats['win_m114_Z'])
    # Normal (7, 5) follows by Lemma S on Q, Z and smallest-card lifting from normal (6, 5) on N
    em.check(
        'normal_75_derived',
        verified_outcomes[('normal', 7, 5, 'Q')] == verified_outcomes[('misere', 6, 4, 'Q')]
        and verified_outcomes[('normal', 7, 5, 'Z')] == verified_outcomes[('misere', 6, 4, 'Z')]
        and verified_outcomes[('normal', 6, 5, 'N')] == 'P'
        and verified_outcomes[('normal', 7, 5, 'N')] == 'N',
    )

    def fmt_outcome_triple(play: str, a_s: int, d_s: int) -> str:
        q_w = verified_outcomes[(play, a_s, d_s, 'Q')]
        parts = [rf'\mathrm{{{q_w}}}']
        for dk in ('N', 'Z'):
            w = verified_outcomes.get((play, a_s, d_s, dk))
            if w is None:
                parts.append(r'\text{---}')
            elif w != q_w:
                parts.append(rf'\mathbf{{{w}}}')
            else:
                parts.append(rf'\mathrm{{{w}}}')
        return '$' + '/'.join(parts) + '$'

    table_rows = [
        (
            r'mis\`ere $(4, 4)$',
            fmt_outcome_triple('misere', 4, 4),
            f'${format_tex_int(live_res[("misere", 4, 4, "N")][1])}$',
            f'${format_tex_int(live_res[("misere", 4, 4, "Z")][1])}$',
            r'\textbf{Lean~4} (Prop.~\ref{prop:grid-finite})',
        ),
        (
            r'mis\`ere $(5, 4)$',
            fmt_outcome_triple('misere', 5, 4),
            f'${format_tex_int(live_res[("misere", 5, 4, "N")][1])}$',
            f'${format_tex_int(live_res[("misere", 5, 4, "Z")][1])}$',
            r'\textbf{Lean~4} (Thm.~\ref{thm:misere54})',
        ),
        (
            r'mis\`ere $(6, 4)$',
            fmt_outcome_triple('misere', 6, 4),
            f'${format_tex_int(live_res[("misere", 6, 4, "N")][1])}$',
            f'${format_tex_int(live_res[("misere", 6, 4, "Z")][1])}$',
            r'\textbf{Lean~4} (Thm.~\ref{thm:misere64})',
        ),
        (
            r'mis\`ere $(7, 4)$',
            fmt_outcome_triple('misere', 7, 4),
            f'${format_tex_int(live_res[("misere", 7, 4, "N")][1])}$',
            f'${format_tex_int(live_res[("misere", 7, 4, "Z")][1])}$',
            r'\textbf{Lean~4} (Prop.~\ref{prop:grid-finite})',
        ),
        (
            r'mis\`ere $(8, 4)$',
            fmt_outcome_triple('misere', 8, 4),
            f'${format_tex_int(live_res[("misere", 8, 4, "N")][1])}$',
            f'${format_tex_int(live_res[("misere", 8, 4, "Z")][1])}$',
            r'\textbf{Lean~4} (Prop.~\ref{prop:grid-finite})',
        ),
        (
            r'mis\`ere $(9, 4)$',
            fmt_outcome_triple('misere', 9, 4),
            f'${format_tex_int(st_m94_N)}$',
            f'${format_tex_int(st_m94_Z)}$',
            r'\textbf{Lean~4} (Prop.~\ref{prop:grid-finite})',
        ),
        (
            r'mis\`ere $(10, 4)$',
            fmt_outcome_triple('misere', 10, 4),
            f'${format_tex_int(cpp_stats["st_m104_N"])}^\\dagger$',
            f'${format_tex_int(st_m104_Z)}$',
            r'\textbf{Lean~4} + \texttt{far.out}',
        ),
        (
            r'mis\`ere $(11, 4)$',
            fmt_outcome_triple('misere', 11, 4),
            r'---',
            f'${format_tex_int(cpp_stats["st_m114_Z"])}^\\dagger$',
            r'\textbf{Lean~4} ($\mathbb{Q}$) + 2 C++',
        ),
        (
            r'normal $(6, 5)$',
            fmt_outcome_triple('normal', 6, 5),
            f'${format_tex_int(st_n65_N)}$',
            f'${format_tex_int(st_n65_Z)}$',
            r'\textbf{Lean~4} (Thm.~\ref{thm:normal65})',
        ),
        (
            r'normal $(7, 5)$',
            fmt_outcome_triple('normal', 7, 5),
            r'---',
            r'---',
            r'\textbf{Lean~4} (Prop.~\ref{prop:normal75})',
        ),
    ]
    latex_rows = '\n'.join(' & '.join(row) + r' \\' for row in table_rows)
    em.emit_table('outcome_rows', latex_rows)

    # ------------------------------------------------------------------
    # 8. Negative-mutation controls
    # ------------------------------------------------------------------
    controls_caught = 0

    # Control 1: widening [0, 1, -1] to [0, 1, -2] leaves -1 safe on Z
    if not is_terminal([0, 1, -2, -1], 3, 3):
        controls_caught += 1

    # Control 2: replacing safe rational 1/2 by integer 2 breaks the box assertion
    if max(max_runs([0, 1, -1, 2])) >= 3:
        controls_caught += 1

    # Control 3: playing far reply x = 5 in misere (5, 4) on Z loses for Second Player
    val54, _, cap54 = init_solver(5, 4, 'misere', base=0)
    if val54(join_blocks(position_from_row_Z([0, 5]), cap54)) == WIN:
        controls_caught += 1

    # Control 4: playing near reply x = 3 in misere (6, 4) on Z loses for Second Player
    val64, _, cap64 = init_solver(6, 4, 'misere', base=0)
    if val64(join_blocks(position_from_row_Z([0, 3]), cap64)) == WIN:
        controls_caught += 1

    # Control 5: appending unrelated bytes fails SHA-256 verification and CRLF fails raw LF-split check
    sha_caught = False
    lf_caught = False
    try:
        verify_data_digest('cpp_table_small.txt', ts_b + b'extra\n')
    except ValueError:
        sha_caught = True
    try:
        verify_cpp_log_lines(ts_b.replace(b'\n', b'\r\n'), a10n_b, f11_b, rev11_b, sm_b, fn_b)
    except ValueError:
        lf_caught = True
    if sha_caught and lf_caught:
        controls_caught += 1

    em.check('all_five_controls_caught', controls_caught == 5)
    em.emit('controls', controls_caught, note='Negative-mutation controls caught by compute.py')

    em.save()
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
