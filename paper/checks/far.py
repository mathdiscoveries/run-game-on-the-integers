"""Misere (a,4) on Z for larger a, by this folder's solver.

Prints 'case' lines in the form of outcomes.out (law.py and
outcome_grid.py read them), with positions stored and CPU seconds.
far.out holds a = 10. A run at a = 11 was stopped by hand after about
7 CPU-minutes, at 3.4 GB of memory and growing: the positions grew
about 27-fold from a = 9 to a = 10, beyond what this Python program can
hold on this Mac.
"""
# Standard Library
import argparse
import time

# First Party
from rungame import solve


def init_parser():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-a', '--rising', type=int, nargs='+', default=[10],
                        help='rising lengths a to solve (default 10)')
    parser.add_argument('-k', '--deck', default='Z', choices=['Z', 'N'],
                        help='the deck (default Z)')
    return parser


def main(args=None):
    args = init_parser().parse_args(args)
    for a in args.rising:
        t = time.process_time()
        win, count = solve(a, 4, 'misere', args.deck, base=0)
        print('case  %-6s %2d %2d %-4s %-6s %9d %6.1f' %
              ('misere', a, 4, args.deck, win, count,
               time.process_time() - t), flush=True)


if __name__ == '__main__':
    main()
