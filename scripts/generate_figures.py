#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI figures for Cycle #8:
  fig1_k_phase_diagram.png:
    Two-panel phase diagram of quantum k-antidistinguishability:
      (a) Upper/lower envelope across k/(n-1) at n = 1024 showing equiangular cone (1 - k/(n-1)),
          exact Beta(1, k-1) Grassmannian collapse sqrt(1 - n^{-1/(k-1)}), and Cauchy-Binet lower bound.
      (b) Critical scaling curve along k - 1 = gamma * ln n: c_opt <= sqrt(1 - e^{-1/gamma}) < 1,
          highlighting the gamma = 1 transition (0.7951) and supercritical decay sqrt(1/gamma) -> 0.
  fig2_grassmannian_vs_equiangular.png:
    Two-panel explicit collapse comparison:
      (a) Infinite asymptotic separation: SIC-POVM (n=k^2, 1/sqrt(k+1)) and MUB (n=k(k+1), 1/sqrt(k))
          collapsing to 0 while equiangular cones tend to 1, plus certified Paley ETF(12,6), ETF(14,7), Hesse SIC(9,3).
      (b) Exact k = 2 landscape (n = 4..14): exact c_opt(4,2) = 1/3, Z_5 (1/sqrt(5)) & Z_6 (1/2)
          equiangular shatterings, Woodbury cross-polytopes (n=8, 12), vs. equiangular & Cauchy-Binet bounds.
  fig3_hypersimplex_and_exact_k_n_minus_2.png:
    Two-panel exact laws:
      (a) Exact all-n closed form c_opt(n, n-2) = 1/(n-1) (matching upper & lower bounds) and
          n = 14 slice across k = 1..13 highlighting Paley ETF(14,7) at k = 7.
      (b) Sharp dimension transition at d = k vs. d = k + 1: full-spark frames in C^k (never k-anti,
          Tr(G^2) >= n^2/k) versus tight frames in C^{k+1} (always k-anti by Cauchy-Binet, lambda_max = 1/(k+1)).
"""

import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10.0,
    "axes.titlesize": 11.0,
    "axes.labelsize": 10.0,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 9.0,
    "ytick.labelsize": 9.0,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
})

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "figures")
os.makedirs(OUT_DIR, exist_ok=True)


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.4))

    # Panel (a): n = 1024 slice across k = 2 .. 1022 (log x-axis in k)
    n = 1024
    ks = np.unique(np.concatenate([np.arange(2, 40), np.round(np.logspace(np.log10(40), np.log10(1022), 250)).astype(int)]))
    c_eq = (n - ks - 1.0) / (n - 1.0)
    c_beta = np.sqrt(1.0 - (n ** (-1.0 / (ks - 1.0))))
    c_cb_lo = (n - ks - 1.0) / ((ks + 1.0) * (n - 1.0))

    c_upper = np.minimum(c_eq, c_beta)
    ax1.fill_between(ks, c_cb_lo, c_upper, color="#2b6cb0", alpha=0.14,
                     label=r"Certified $(n, k)$ corridor ($n = 1024$)")
    ax1.plot(ks, c_eq, color="#718096", lw=1.8, ls="--",
             label=r"Equiangular cone $\frac{n-k-1}{n-1}$ (Theorem 2(b))")
    ax1.plot(ks, c_beta, color="#c53030", lw=2.3,
             label=r"Full-spark $\mathrm{Beta}(1,k-1)$ $\sqrt{1 - n^{-1/(k-1)}}$")
    ax1.plot(ks, c_cb_lo, color="#1a365d", lw=2.1,
             label=r"Cauchy-Binet floor $\frac{n-k-1}{(k+1)(n-1)}$")

    k_crit = 1.0 + math.log(n)
    ax1.axvline(k_crit, color="#dd6b20", lw=1.4, ls=":")
    ax1.annotate(r"$k - 1 = \ln n$" + f"\n($k \\approx {k_crit:.1f}$)",
                 xy=(k_crit, 0.795), xytext=(15.5, 0.87),
                 arrowprops=dict(arrowstyle="->", color="#dd6b20", lw=1.1),
                 fontsize=8.0, color="#9c4221", fontweight="bold")

    ax1.set_xscale("log")
    ax1.set_xlim(2, 1024)
    ax1.set_ylim(0.0, 1.04)
    ax1.set_xlabel(r"Excluded state count $k$ ($n = 1024$)")
    ax1.set_ylabel(r"$k$-antidistinguishability threshold $c_{\mathrm{opt}}(n, k)$")
    ax1.set_title(r"(a) $(n, k)$ Collapse at $n = 1024$: Beta Tube vs. Cone")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.94, fontsize=7.6)

    # Panel (b): Critical phase-transition curve along k - 1 = gamma * ln n
    gammas = np.linspace(0.08, 12.0, 500)
    beta_crit = np.sqrt(1.0 - np.exp(-1.0 / gammas))
    log_asymp = np.minimum(1.0, np.sqrt(1.0 / gammas))

    ax2.fill_between(gammas, 0.0, beta_crit, color="#c53030", alpha=0.11,
                     label=r"Admissible region $c_{\mathrm{opt}} \leq \sqrt{1 - e^{-1/\gamma}}$")
    ax2.plot(gammas, beta_crit, color="#c53030", lw=2.4,
             label=r"Exact $\mathrm{Beta}(1,k-1)$ ceiling $\sqrt{1 - e^{-1/\gamma}}$")
    ax2.plot(gammas, log_asymp, color="#2b6cb0", lw=1.7, ls="--",
             label=r"Supercritical envelope $\sqrt{1/\gamma} = \sqrt{\ln n / (k-1)}$")

    y1 = math.sqrt(1.0 - math.exp(-1.0))
    ax2.scatter([1.0], [y1], color="#c53030", edgecolor="white", s=65, zorder=7)
    ax2.annotate(r"Critical point $\gamma = 1$" + "\n" + r"($k - 1 = \ln n$): $\sqrt{1 - e^{-1}} \approx 0.7951$",
                 xy=(1.0, y1), xytext=(2.8, 0.80),
                 arrowprops=dict(arrowstyle="->", color="#9b2c2c", lw=1.1),
                 fontsize=8.0, color="#742a2a",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#fff5f5", ec="#feb2b2"))

    ax2.set_xlim(0.08, 12.0)
    ax2.set_ylim(0.0, 1.05)
    ax2.set_xlabel(r"Scaling parameter $\gamma = (k - 1) / \ln n$")
    ax2.set_ylabel(r"Asymptotic upper ceiling on $c_{\mathrm{opt}}(n, k)$")
    ax2.set_title(r"(b) Critical Phase Transition Along $k - 1 = \gamma \ln n$")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=7.8)

    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig1_k_phase_diagram.png")
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.4))

    # Panel (a): Infinite separation of SIC-POVM (n=k^2) and MUB (n=k(k+1)) vs. Equiangular Cone
    ks = np.arange(3, 41)
    c_sic = 1.0 / np.sqrt(ks + 1.0)
    c_mub = 1.0 / np.sqrt(ks)
    eq_sic = (ks * ks - ks - 1.0) / (ks * ks - 1.0)
    eq_paley = (ks - 1.0) / (2.0 * ks - 1.0)
    c_paley = 1.0 / np.sqrt(2.0 * ks - 1.0)

    ax1.plot(ks, eq_sic, color="#718096", lw=1.9, ls="--",
             label=r"Equiangular cone at $n = k^2$: $1 - \frac{k}{k^2-1} \to 1$")
    ax1.plot(ks, eq_paley, color="#a0aec0", lw=1.5, ls=":",
             label=r"Equiangular cone at $n = 2k$: $\frac{k-1}{2k-1} \to \frac{1}{2}$")
    ax1.plot(ks, c_mub, color="#dd6b20", lw=2.0, ls="-.",
             label=r"Zariski-pert. MUBs ($n = k(k+1)$): $1/\sqrt{k} \to 0$")
    ax1.plot(ks, c_sic, color="#c53030", lw=2.3,
             label=r"SIC-POVMs (Zauner, $n = k^2$): $1/\sqrt{k+1} \to 0$")
    ax1.plot(ks, c_paley, color="#2b6cb0", lw=2.0,
             label=r"Paley ETFs ($n = 2k$): $1/\sqrt{2k-1} \to 0$")

    # Certified exact points
    pts = [
        (3, 0.5, r"Hesse SIC$(9,3)$", (6.5, 0.61)),
        (6, 1.0 / math.sqrt(11.0), r"Paley$^{\mathbb{C}}(12,6)$", (11.0, 0.43)),
        (7, 1.0 / math.sqrt(13.0), r"Paley$^{\mathbb{R}}(14,7)$", (13.0, 0.14)),
    ]
    for xv, yv, lbl, xy_t in pts:
        ax1.scatter([xv], [yv], color="#1a365d", edgecolor="white", s=58, zorder=8, marker="D")
        ax1.annotate(lbl, xy=(xv, yv), xytext=xy_t,
                     arrowprops=dict(arrowstyle="->", color="#1a365d", lw=0.9),
                     fontsize=7.9, color="#1a365d", fontweight="bold")

    ax1.set_xlim(2.5, 40.5)
    ax1.set_ylim(0.05, 1.05)
    ax1.set_xlabel(r"Excluded state count $k$")
    ax1.set_ylabel(r"Upper bound on $c_{\mathrm{opt}}(n, k)$")
    ax1.set_title(r"(a) Infinite Separation: Grassmannian Frames vs. Cones")
    ax1.legend(loc="center right", frameon=True, framealpha=0.94, fontsize=7.2)

    # Panel (b): Exact k = 2 landscape (n = 4 .. 14)
    ns = np.arange(4, 15)
    eq2 = (ns - 3.0) / (ns - 1.0)
    cb2 = (ns - 3.0) / (3.0 * (ns - 1.0))
    ax2.plot(ns, eq2, color="#718096", lw=1.9, ls="--", marker="o", ms=3.5,
             label=r"Equiangular cone $\frac{n-3}{n-1}$")
    ax2.plot(ns, cb2, color="#1a365d", lw=2.0, marker="^", ms=3.5,
             label=r"Cauchy-Binet floor $\frac{n-3}{3(n-1)}$")

    # Exact & shattering points at k = 2
    ax2.scatter([4], [1.0 / 3.0], color="#2f855a", edgecolor="white", s=78, zorder=9, marker="s",
                label=r"Exact $c_{\mathrm{opt}}(4, 2) = 1/3$ (Theorem 2(a))")
    ax2.scatter([5, 6], [1.0 / math.sqrt(5.0), 0.5], color="#c53030", edgecolor="white", s=78, zorder=9, marker="D",
                label=r"$\mathbb{Z}_5, \mathbb{Z}_6$ shattering: $1/\sqrt{5},\; 1/2$")
    ax2.scatter([8, 12], [2.0 / 3.0, 6.0 / 8.0], color="#dd6b20", edgecolor="white", s=70, zorder=9, marker="P",
                label=r"Woodbury cross-polytopes ($n = 8, 12$: $2/3,\; 3/4$)")

    ax2.annotate(r"$n=5$: $1/\sqrt{5} < 1/2$", xy=(5, 1.0 / math.sqrt(5.0)), xytext=(5.6, 0.34),
                 arrowprops=dict(arrowstyle="->", color="#9b2c2c", lw=1.0),
                 fontsize=7.9, color="#742a2a", fontweight="bold")
    ax2.annotate(r"$n=6$: $1/2 < 3/5$", xy=(6, 0.5), xytext=(8.2, 0.46),
                 arrowprops=dict(arrowstyle="->", color="#9b2c2c", lw=1.0),
                 fontsize=7.9, color="#742a2a", fontweight="bold")

    ax2.set_xlim(3.5, 14.5)
    ax2.set_ylim(0.05, 0.90)
    ax2.set_xlabel(r"Number of states $n$ ($k = 2$)")
    ax2.set_ylabel(r"$2$-antidistinguishability threshold $c_{\mathrm{opt}}(n, 2)$")
    ax2.set_title(r"(b) Exact $k = 2$ Landscape and Cone Shattering")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=7.4)

    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig2_grassmannian_vs_equiangular.png")
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.4))

    # Panel (a): n = 14 complete slice k = 1 .. 13 showing exact k=12, k=13, Paley(14,7) at k=7
    n = 14
    ks = np.arange(1, 14)
    eq14 = (n - ks - 1.0) / (n - 1.0)
    cb14 = (n - ks - 1.0) / ((ks + 1.0) * (n - 1.0))

    ax1.plot(ks, eq14, color="#718096", lw=2.0, ls="--", marker="o", ms=4.0,
             label=r"Equiangular cone $\frac{13 - k}{13}$")
    ax1.plot(ks, cb14, color="#1a365d", lw=2.1, marker="^", ms=4.0,
             label=r"Cauchy-Binet floor $\frac{13 - k}{13(k+1)}$")
    ax1.scatter([7], [1.0 / math.sqrt(13.0)], color="#c53030", edgecolor="white", s=82, zorder=9, marker="D",
                label=r"Paley ETF$(14, 7)$: $1/\sqrt{13} \approx 0.2774$")
    ax1.scatter([12, 13], [1.0 / 13.0, 0.0], color="#2f855a", edgecolor="white", s=82, zorder=9, marker="s",
                label=r"Exact $k = 12$ ($1/13$) and $k = 13$ ($0$)")

    ax1.annotate(r"Paley ETF$(14,7)$" + "\n" + r"$1.66\times$ below cone",
                 xy=(7, 1.0 / math.sqrt(13.0)), xytext=(7.8, 0.56),
                 arrowprops=dict(arrowstyle="->", color="#9b2c2c", lw=1.0),
                 fontsize=7.9, color="#742a2a", fontweight="bold")
    ax1.annotate(r"Exact $c_{\mathrm{opt}}(14,12) = \frac{1}{13}$",
                 xy=(12, 1.0 / 13.0), xytext=(7.2, 0.14),
                 arrowprops=dict(arrowstyle="->", color="#276749", lw=1.0),
                 fontsize=7.9, color="#22543d", fontweight="bold")

    ax1.set_xlim(0.5, 13.5)
    ax1.set_ylim(-0.04, 1.02)
    ax1.set_xlabel(r"Excluded state count $k$ ($n = 14$)")
    ax1.set_ylabel(r"Threshold $c_{\mathrm{opt}}(14, k)$")
    ax1.set_title(r"(a) Complete $n = 14$ Slice ($k = 1$ to $k = 13$)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.4)

    # Panel (b): Sharp Dimension Transition d = k vs. d = k + 1 (spectral purity & lambda_max)
    ks_b = np.arange(1, 11)
    lam_k = 1.0 / ks_b
    lam_kp1 = 1.0 / (ks_b + 1.0)
    w = 0.36
    ax2.bar(ks_b - w / 2, lam_k, width=w, color="#c53030", alpha=0.86,
            label=r"Full-spark tight frame in $\mathbb{C}^k$: $\lambda_{\max}(\rho) = \frac{1}{k}$ (NEVER $k$-anti)")
    ax2.bar(ks_b + w / 2, lam_kp1, width=w, color="#2b6cb0", alpha=0.88,
            label=r"Tight frame in $\mathbb{C}^{k+1}$: $\lambda_{\max}(\rho) = \frac{1}{k+1}$ (ALWAYS $k$-anti)")

    ax2.set_xticks(ks_b)
    ax2.set_ylim(0.0, 1.12)
    ax2.set_xlabel(r"Excluded state count $k$")
    ax2.set_ylabel(r"Average-state spectral norm $\lambda_{\max}(\rho)$")
    ax2.set_title(r"(b) Sharp Dimensional Cliff: $d = k$ vs. $d = k + 1$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.4)

    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig3_hypersimplex_and_exact_k_n_minus_2.png")
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
