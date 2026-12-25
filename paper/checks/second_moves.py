"""Which second cards win for the second player, misere (a,4) on Z.

The first player writes 0 (on Z every first card is alike). For each
reply x of the second player, solve the position exactly and print
whether x wins for the second player. Draws second-moves.png.
"""
# Standard Library
import argparse
import time
from pathlib import Path

# Third Party
from matplotlib.patches import Rectangle

# First Party
from rungame import LOSS, init_solver, join, position_from_row, solve
from style import BLUES, EMPTY, INK, plt, save

HERE = Path(__file__).resolve().parent


def init_parser():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-a', '--rising', type=int, nargs='+',
                        default=[4, 5, 6, 7, 8, 9],
                        help='rising lengths a to solve (default 4 to 9)')
    parser.add_argument('-w', '--width', type=int, default=10,
                        help='replies from -w to w (default 10)')
    parser.add_argument('-o', '--outdir', default=str(HERE),
                        help='folder for the PNG file')
    return parser


def replies(a, width):
    """{x: True if the reply x wins for the second player}."""
    value, memo, cap = init_solver(a, 4, 'misere', base=0)
    out = {}
    for x in range(-width, width + 1):
        if x == 0:
            continue
        pos = join(position_from_row((0, x)), cap)
        out[x] = value(pos) == LOSS  # the first player, to move, loses
    return out


def draw(table, width, outfile):
    rows = sorted(table)
    fig, ax = plt.subplots(figsize=(8.2, 0.75 + 0.42 * len(rows)))
    for y, a in enumerate(rows):
        whole = table[a]['root']
        ax.text(-width - 1.2, y, 'a = %d  (%s)' % (a, whole), ha='right',
                va='center', fontsize=8, color=INK)
        for x in range(-width, width + 1):
            if x == 0:
                ax.add_patch(Rectangle((x - 0.45, y - 0.4), 0.9, 0.8,
                                       facecolor='white', edgecolor=INK,
                                       lw=1.0))
                ax.text(x, y, '0', ha='center', va='center', fontsize=7,
                        color=INK, weight='bold')
                continue
            win = table[a]['replies'][x]
            ax.add_patch(Rectangle((x - 0.45, y - 0.4), 0.9, 0.8,
                                   facecolor=BLUES[4] if win else EMPTY,
                                   lw=0))
    for x in range(-width, width + 1, 2):
        ax.text(x, len(rows) - 0.35, str(x), ha='center', va='top',
                fontsize=7, color=INK)
    ax.text(0, len(rows) + 0.25, 'the second card x (the first card is 0)',
            ha='center', va='top', fontsize=8, color=INK)
    ax.set_xlim(-width - 6.5, width + 0.6)
    ax.set_ylim(len(rows) + 0.7, -1.3)
    ax.axis('off')
    ax.text(-width - 6.4, -1.05, 'Misere (a, 4) on Z: the second card x '
            'that wins for the second player (dark)', fontsize=10,
            color=INK, ha='left', va='center')
    ax.text(-width - 6.4, -0.6, 'Light: after that reply the first player '
            'can still force a win. In brackets: who wins the whole game.',
            fontsize=8, color=INK, ha='left', va='center')
    save(fig, outfile)


def main(args=None):
    args = init_parser().parse_args(args)
    table = {}
    for a in args.rising:
        t = time.process_time()
        root, count = solve(a, 4, 'misere', 'Z', base=0)
        out = replies(a, args.width)
        wins = [x for x, w in out.items() if w]
        table[a] = {'root': root, 'replies': out}
        print('misere (%d,4) on Z: %s (%d positions); winning replies to 0 '
              'in [-%d, %d]: %s; CPU %.1f s' %
              (a, root, count, args.width, args.width,
               ' '.join(map(str, wins)) or 'none',
               time.process_time() - t))
        for x in wins:
            gap = abs(x) - 1
            print('  x = %3d: %d unused cards between 0 and x, %s' %
                  (x, gap, 'above' if x > 0 else 'below'))
    draw(table, args.width, Path(args.outdir) / 'second-moves.png')


if __name__ == '__main__':
    main()
