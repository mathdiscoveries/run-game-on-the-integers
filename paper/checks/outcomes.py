"""Who wins the run game on Q, N and Z, by this folder's solver.

One line per case: play, a, d, deck, winner (N: the first player, P:
the second), positions stored, CPU seconds. Then three checks: the cap
base (0 against 1), Lemma S on Z (normal (a+1, d+1) = misere (a, d)),
and the remark on N (a P at (a, d) gives an N at (a+1, d)).
outcome_grid.py and law.py read the lines that start with 'case'.
"""
# Standard Library
import argparse
import time

# First Party
from rungame import solve

DECKS = ('Q', 'N', 'Z')


def init_parser():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-m', '--misere4-max', type=int, default=9,
                        help='largest a for misere (a,4) on Q, N and Z '
                        '(default 9)')
    parser.add_argument('-c', '--cap-check-max', type=int, default=6,
                        help='largest a for the base-1 cap check of '
                        'misere (a,4) (default 6)')
    return parser


def families(m):
    """(play, d, range of a) for every family of the table."""
    return [('misere', 3, range(3, 11)), ('normal', 3, range(3, 11)),
            ('misere', 4, range(4, m + 1)), ('normal', 4, range(4, 8)),
            ('normal', 5, range(5, 7)), ('misere', 5, range(5, 6))]


def run(play, a, d, deck, base=0):
    t = time.process_time()
    win, count = solve(a, d, play, deck, base=base)
    return win, count, time.process_time() - t


def main(args=None):
    args = init_parser().parse_args(args)
    t0 = time.process_time()
    got = {}
    print('kind  play   a  d deck winner positions cpu_s')
    for play, d, span in families(args.misere4_max):
        for a in span:
            for deck in DECKS:
                win, count, cpu = run(play, a, d, deck)
                got[play, a, d, deck] = win
                print('case  %-6s %2d %2d %-4s %-6s %9d %6.1f' %
                      (play, a, d, deck, win, count, cpu), flush=True)
    print('\ncap base 1 (Albert et al. Proposition 6) against base 0:')
    bad = 0
    for a in range(4, args.cap_check_max + 1):
        for deck in ('N', 'Z'):
            win, count, cpu = run('misere', a, 4, deck, base=1)
            bad += win != got['misere', a, 4, deck]
            print('  misere (%d,4) on %s: base 1 %s (%d positions), '
                  'base 0 %s' % (a, deck, win, count,
                                 got['misere', a, 4, deck]))
    print('cap check: %d mismatches' % bad)
    print('\nLemma S on Z, normal (a+1, d+1) = misere (a, d):')
    bad = total = 0
    for play, a, d, deck in sorted(got):
        key = ('normal', a + 1, d + 1, deck)
        if play == 'misere' and deck in ('Z', 'Q') and key in got:
            total += 1
            bad += got[key] != got[play, a, d, deck]
            print('  %s: misere (%d,%d) %s, normal (%d,%d) %s' %
                  (deck, a, d, got[play, a, d, deck], a + 1, d + 1,
                   got[key]))
    print('Lemma S: %d pairs, %d mismatches' % (total, bad))
    print('\non N, a P at (a, d) gives an N at (a+1, d):')
    bad = total = 0
    for (play, a, d, deck), win in sorted(got.items()):
        key = (play, a + 1, d, deck)
        if deck == 'N' and win == 'P' and key in got:
            total += 1
            bad += got[key] != 'N'
            print('  %s (%d,%d) P, so (%d,%d) is %s' %
                  (play, a, d, a + 1, d, got[key]))
    print('remark: %d pairs, %d mismatches' % (total, bad))
    print('\nCPU %.0f s' % (time.process_time() - t0))


if __name__ == '__main__':
    main()
