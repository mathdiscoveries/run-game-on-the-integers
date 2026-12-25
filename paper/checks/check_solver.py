"""Check rungame.py where the truth is known without the cap lemma.

1. Finite decks 1..n, n <= 8: a plain search over actual rows of cards
   (no labels, no blocks, no caps) against the block solver, uncapped and
   capped (cap bases 0 and 1).
2. Albert et al.'s printed misere table (Sec. 4.2, decks 1..20): every
   entry, by the capped solver (base 1, their Proposition 6 bound).
3. The deck Q: their Theorem 9 and Proposition 7.
4. The infinite ends: values on N found by hand, and the mirror
   symmetry of Z (rising and falling swap when Z is turned upside down).
"""
# Standard Library
import argparse
import time
from functools import lru_cache

# First Party
from rungame import solve

# Albert et al. 2009, Sec. 4.2, "Misere winner", n = 1 to 20, as printed
# in arXiv math/0602630 (spaces of the printed layout removed).
TABLE = {
    (3, 3): 'DDDNNNNNNNNNNNNNNNNN',
    (4, 3): 'DDDDPNNNNNNNNNNNNNNN',
    (5, 3): 'DDDDDNPPPNNNNNNNNNNN',
    (6, 3): 'DDDDDDDNNNNNNNNNNNNN',
    (7, 3): 'DDDDDDDDPNNNNNNNNNNN',
    (8, 3): 'DDDDDDDDDNPPNNNNNNNN',
    (9, 3): 'DDDDDDDDDDDNNNNNNNNN',
    (4, 4): 'DDDDDNPNNNNNNNNNNNNN',
    (5, 4): 'DDDDDDDNNNPNNNNNNNNN',
    (6, 4): 'DDDDDDDDDNPNPPNNNNNN',
    (7, 4): 'DDDDDDDDDNPNNNNNNNNN',
    (8, 4): 'DDDDDDDDDDDNNNDNNNNP',
    (9, 4): 'DDDDDDDDDDDDDNPNPNND',
    (5, 5): 'DDDDDDDDDDDNPNPNNNNN',
    (6, 5): 'DDDDDDDDDDDNPNNNPNNN',
    (7, 5): 'DDDDDDDDDDDNDNPNPNNP',
}


def init_parser():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-n', '--brute-max', type=int, default=8,
                        help='largest deck for the plain search (default 8)')
    parser.add_argument('-t', '--table-max', type=int, default=20,
                        help='largest deck of the printed table (default 20)')
    return parser


def brute(a, d, play, n):
    """Plain minimax over rows of the cards 1..n."""
    end = 1 if play == 'normal' else -1

    @lru_cache(maxsize=None)
    def value(row):
        best = None
        for v in range(1, n + 1):
            if v in row:
                continue
            up = 1 + max([0] + [u for u, w in zip(ups(row), row) if w < v])
            down = 1 + max([0] + [u for u, w in zip(downs(row), row)
                                  if w > v])
            x = end if (up >= a or down >= d) else -value(row + (v, ))
            best = x if best is None else max(best, x)
            if best == 1:
                break
        return 0 if best is None else best

    @lru_cache(maxsize=None)
    def ups(row):
        out = []
        for j, v in enumerate(row):
            out.append(1 + max([0] + [out[i] for i in range(j)
                                      if row[i] < v]))
        return tuple(out)

    @lru_cache(maxsize=None)
    def downs(row):
        out = []
        for j, v in enumerate(row):
            out.append(1 + max([0] + [out[i] for i in range(j)
                                      if row[i] > v]))
        return tuple(out)

    return {1: 'N', 0: 'D', -1: 'P'}[value(())]


def check_brute(nmax):
    params = [(3, 3), (4, 3), (3, 4), (5, 3), (4, 4), (2, 4), (4, 2)]
    total = bad = 0
    for a, d in params:
        for play in ('normal', 'misere'):
            got = []
            for n in range(1, nmax + 1):
                want = brute(a, d, play, n)
                runs = [solve(a, d, play, 'n', n, capped=False)[0],
                        solve(a, d, play, 'n', n, base=0)[0],
                        solve(a, d, play, 'n', n, base=1)[0]]
                total += 1
                bad += any(r != want for r in runs)
                got.append(want)
            print('  (%d,%d) %-6s n=1..%d plain search %s' %
                  (a, d, play, nmax, ''.join(got)))
    print('plain search against the block solver (uncapped, base 0, '
          'base 1): %d decks, %d mismatches' % (total, bad))


def check_table(nmax):
    total = bad = 0
    for (a, d), printed in TABLE.items():
        got = ''.join(solve(a, d, 'misere', 'n', n, base=1)[0]
                      for n in range(1, nmax + 1))
        diff = sum(x != y for x, y in zip(got, printed))
        total += len(got)
        bad += diff
        print('  (%d,%d) printed %s solver %s %s' %
              (a, d, printed[:nmax], got, 'ok' if diff == 0 else
               '%d differ' % diff))
    print('printed misere table: %d entries, %d mismatches' % (total, bad))


def check_q():
    rows = []
    for a in range(3, 9):
        rows.append(('normal (%d,3,Q)' % a, 'N' if a % 2 else 'P',
                     solve(a, 3, 'normal', 'Q')[0]))
    for a in range(4, 9):
        rows.append(('normal (%d,4,Q)' % a, 'N',
                     solve(a, 4, 'normal', 'Q')[0]))
    for a in range(5, 9):
        rows.append(('normal (%d,5,Q)' % a, 'N',
                     solve(a, 5, 'normal', 'Q')[0]))
    for a, d in [(4, 4), (5, 4), (6, 4), (5, 5), (6, 5), (7, 5), (8, 5)]:
        rows.append(('misere (%d,%d,Q) = normal (%d,%d,Q)' %
                     (a - 1, d - 1, a, d), solve(a, d, 'normal', 'Q')[0],
                     solve(a - 1, d - 1, 'misere', 'Q')[0]))
    bad = 0
    for name, want, got in rows:
        bad += want != got
        print('  %-34s print %s solver %s' % (name, want, got))
    print('deck Q against Theorem 9 and Proposition 7: %d values, '
          '%d mismatches' % (len(rows), bad))


def check_ends():
    """The infinite ends: hand values on N, and mirror symmetry of Z."""
    rows = []
    # Normal (a,2) on N: a fall wins at once, so the row must climb
    # 1, 2, 3, ... and move a wins: N exactly when a is odd. Normal
    # (2,d) on N: any card above the first wins, so P.
    for a in (3, 4, 5, 6):
        rows.append(('normal (%d,2,N), by hand' % a,
                     'N' if a % 2 else 'P', solve(a, 2, 'normal', 'N')[0]))
    for d in (3, 4, 5):
        rows.append(('normal (2,%d,N), by hand' % d, 'P',
                     solve(2, d, 'normal', 'N')[0]))
    # Turning Z upside down swaps rising and falling runs.
    pairs = {'normal': [(3, 4), (3, 5), (4, 5)],
             'misere': [(3, 4), (3, 5), (4, 5), (4, 6)]}
    for play in ('normal', 'misere'):
        for a, d in pairs[play]:
            rows.append(('%s (%d,%d,Z) = (%d,%d,Z)' % (play, a, d, d, a),
                         solve(d, a, play, 'Z')[0],
                         solve(a, d, play, 'Z')[0]))
    bad = 0
    for name, want, got in rows:
        bad += want != got
        print('  %-34s want %s solver %s' % (name, want, got))
    print('infinite ends (hand values on N, mirror on Z): %d values, '
          '%d mismatches' % (len(rows), bad))


def main(args=None):
    args = init_parser().parse_args(args)
    t = time.process_time()
    check_brute(args.brute_max)
    check_table(args.table_max)
    check_q()
    check_ends()
    print('CPU %.0f s' % (time.process_time() - t))


if __name__ == '__main__':
    main()
