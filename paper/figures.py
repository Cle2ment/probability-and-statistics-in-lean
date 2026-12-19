"""根据解析式生成正文插图。所有边界判断均在有理数域内进行。"""

from fractions import Fraction as Q
from math import ceil, comb
from pathlib import Path
from sys import argv

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.pyplot as plt

OUT = Path(__file__).resolve().parent / "figures"
INK = "black"
mpl.rcParams.update(
    {
        "font.family": "serif",
        "font.serif": ["STIXGeneral"],
        "font.size": 8.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 9,
        "pdf.fonttype": 42,
        "svg.fonttype": "none",
        "mathtext.fontset": "stix",
        "figure.facecolor": "white",
        "axes.facecolor": "white",
        "axes.grid": False,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.linewidth": 0.7,
        "axes.edgecolor": INK,
        "text.color": INK,
        "axes.labelcolor": INK,
        "xtick.color": INK,
        "ytick.color": INK,
        "legend.frameon": False,
    }
)


def coef(c, n, k):
    return c * Q(k * (n - k), n * (n - 1))


def threshold(n):
    return Q(n * (n - 1), n * n // 4)


def minimum(c):
    if c == 4:
        return None
    return max(2, 2 * ceil(Q(2) / (4 - c)) - 1)


def check():
    for n in range(2, 61):
        b = [coef(1, n, k) for k in range(n + 1)]
        assert max(b) * threshold(n) == 1
        assert threshold(n) == 4 - Q(2, (n + 1) // 2)
        for k in range(1, n):
            assert b[k] * comb(n, k) == comb(n - 2, k - 1)
        for p in (Q(0), Q(1, 7), Q(1, 2), Q(2, 3), Q(1)):
            val = sum(
                comb(n, k) * v * p**k * (1 - p) ** (n - k) for k, v in enumerate(b)
            )
            assert val == p * (1 - p)
    for i in range(1, 400):
        c = Q(i, 100)
        n = minimum(c)
        assert threshold(n) >= c and (n == 2 or threshold(n - 1) < c)
    for m in range(2, 101):
        assert minimum(4 - Q(2, m)) == 2 * m - 1
    for c, n in [
        (1, 2),
        (2, 2),
        (Q(5, 2), 3),
        (3, 3),
        (Q(16, 5), 5),
        (Q(7, 2), 7),
        (Q(19, 5), 19),
        (4, None),
    ]:
        assert minimum(c) == n
    print("OK: 59 degrees, 399 interior values, 99 jump points, 8 table rows")


def canvas():
    fig, ax = plt.subplots(figsize=(130 / 25.4, 50 / 25.4))
    fig.subplots_adjust(left=0.115, right=0.978, bottom=0.21, top=0.94)
    ax.tick_params(length=3, width=0.65, pad=3.5, direction="out")
    return fig, ax


def save(fig, name):
    fig.savefig(OUT / (name + ".pdf"), metadata={"CreationDate": None, "ModDate": None})
    if "--export" in argv:
        fig.savefig(OUT / (name + ".svg"))
        fig.savefig(OUT / (name + ".png"), dpi=600)
    plt.close(fig)


def coefficients():
    fig, ax = canvas()
    x = [i / 400 for i in range(401)]
    ax.plot(x, [3 * t * (1 - t) for t in x], lw=1.15, color=INK, label=r"$g_3(p)$")
    x2, x3 = ([k / n for k in range(n + 1)] for n in (2, 3))
    a2, a3 = ([float(coef(3, n, k)) for k in range(n + 1)] for n in (2, 3))
    circle = dict(marker="o", ms=3.2, mfc=INK, mec=INK, mew=0.65)
    square = dict(marker="s", ms=6, mfc="white", mec=INK, mew=0.75)
    # 外侧线段完全重合，只画一次；三阶独有的水平线段用短划线。
    ax.plot(
        x2,
        a2,
        ls=(0, (4.5, 2.7)),
        color=INK,
        lw=0.9,
        markevery=[1],
        label=r"$n=2$",
        **circle,
    )
    ax.plot(
        x3[1:-1],
        a3[1:-1],
        ls=(0, (1.2, 2)),
        color=INK,
        lw=0.9,
        label=r"$n=3$",
        **square,
    )
    # 共同端点处把圆点置于空心方点内，展示两种标记而不偏移坐标。
    ax.plot([x3[0], x3[-1]], [a3[0], a3[-1]], ls="none", color=INK, zorder=3, **square)
    ax.plot([x2[0], x2[-1]], [a2[0], a2[-1]], ls="none", color=INK, zorder=4, **circle)
    ax.set(
        xlim=(-0.02, 1.02),
        ylim=(-0.09, 1.6),
        xticks=[0, 0.25, 0.5, 0.75, 1],
        yticks=[0, 0.5, 1, 1.5],
        xlabel=r"$p,\ k/n$",
        ylabel=r"$g_3(p),\ a_{k,n}$",
    )
    fig.subplots_adjust(top=0.80)
    ax.legend(loc="lower center", bbox_to_anchor=(0.5, 1.02), ncols=3, handlelength=2.8)
    save(fig, "coefficients")


def staircase():
    fig, ax = canvas()
    for m in range(2, 11):
        left = max(Q(11, 4), 4 - Q(2, m - 1))
        right = 4 - Q(2, m)
        y = minimum(right)
        ax.plot(
            [float(left), float(right)],
            [y, y],
            lw=1.0,
            color=INK,
            solid_capstyle="butt",
        )
        ax.plot(float(right), y, "o", color=INK, ms=4, mew=0.75, zorder=3)
        if m > 2:
            ax.plot(
                float(left), y, "o", color=INK, mfc="white", ms=4, mew=0.75, zorder=3
            )
    ax.set(
        xlim=(2.75, 3.835),
        ylim=(1.6, 20),
        xticks=[2.8, 3, 3.2, 3.4, 3.6, 3.8],
        yticks=range(3, 20, 2),
        xlabel=r"$c$",
        ylabel=r"$N_{\mathrm{R}}(c)$",
    )
    save(fig, "threshold")


if __name__ == "__main__":
    check()
    OUT.mkdir(exist_ok=True)
    coefficients()
    staircase()
