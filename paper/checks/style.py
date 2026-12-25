"""The figure style of the base-6 Lychrel explainer, shared here."""
# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402,F401

# One blue ramp, light to dark.
BLUES = ['#cde2fb', '#9ec5f4', '#6da7ec', '#3987e5', '#1c5cab', '#0d366b']
EMPTY = '#f4f3f0'
INK = '#3b3b38'
MONO = 'DejaVu Sans Mono'


def save(fig, outfile):
    fig.savefig(outfile, dpi=150, bbox_inches='tight', facecolor='white')
    plt.close(fig)
    print('wrote %s' % outfile.name)
