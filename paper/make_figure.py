#!/usr/bin/env python3
"""Generate Figure 1 (paper/fig_overview.pdf) using matplotlib."""
import math
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
})

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), dpi=300)

# Panel (a): 2D extremizer [-1,1]^2 vs near-extremizer K_{1,3}
poly_sq = patches.Polygon(
    [(-1, -1), (1, -1), (1, 1), (-1, 1)],
    closed=True, facecolor="#dbeafe", edgecolor="#1d4ed8", linewidth=1.8,
    alpha=0.65, label=r"$[-1,1]^2$: $G=9, M=3, A=4, R=3/2$"
)
poly_k13 = patches.Polygon(
    [(0, 1), (3, 1), (0, -1), (-3, -1)],
    closed=True, facecolor="#fef3c7", edgecolor="#b45309", linewidth=1.6,
    linestyle="--", alpha=0.45,
    label=r"$K_{1,3}$: $G=11, M=3, A=6, R=11/(3\sqrt{6})$"
)
ax1.add_patch(poly_k13)
ax1.add_patch(poly_sq)

# Lattice points
for x in range(-3, 4):
    for y in range(-2, 3):
        in_sq = (-1 <= x <= 1) and (-1 <= y <= 1)
        # K_{1,3} = conv((0,1),(3,1),(0,-1),(-3,-1)): |y| <= 1 and -3/2 <= x - 3y/2 <= 3/2?
        # Wait: at y=1, x in [0,3]; at y=-1, x in [-3,0]; at y=0, x in [-3/2, 3/2] => -1.5 <= x - 1.5*y <= 1.5
        in_k13 = (abs(y) <= 1) and (-1.5 <= x - 1.5 * y <= 1.5)
        if in_sq and in_k13:
            ax1.plot(x, y, "o", color="#1e3a8a", markersize=5.2, zorder=5)
        elif in_sq:
            ax1.plot(x, y, "s", color="#1d4ed8", markersize=4.8, zorder=5)
        elif in_k13:
            ax1.plot(x, y, "^", color="#b45309", markersize=5.2, zorder=5)
        else:
            ax1.plot(x, y, ".", color="#9ca3af", markersize=3.0, zorder=2)

ax1.axhline(0, color="#6b7280", linewidth=0.6, zorder=1)
ax1.axvline(0, color="#6b7280", linewidth=0.6, zorder=1)
ax1.set_xlim(-3.6, 3.6)
ax1.set_ylim(-1.9, 1.9)
ax1.set_aspect("equal")
ax1.set_xlabel(r"$x_1$")
ax1.set_ylabel(r"$x_2$")
ax1.set_title(r"(a) Exact 2D Extremizer $[-1,1]^2$ vs. $K_{1,3}$")
ax1.legend(loc="lower right", frameon=True, framealpha=0.92)
ax1.grid(True, linestyle=":", alpha=0.4)

# Panel (b): Affine-to-central constant Q_k lower vs upper bounds
ks = [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 30, 50, 100]
q_lb_prism = []
for k in ks:
    best = 0.0
    for m in range(0, 2 * k + 5):
        M = 2 * m + 1
        r1 = ((M + 1.0) / M) ** k
        r2 = (M + 1.0) ** k / (2.0 * (M + 1.0) ** (k - 1) + M ** (k - 1))
        val = min(r1, r2)
        if val > best:
            best = val
    q_lb_prism.append(best)

q_lb_asym = [k / (2.0 * math.log(k)) for k in ks]

# Exact numerical inf_tau max(((1+tau)/(1-tau))^k, k/tau + 1) for ellipsoids
q_ub_ell = []
for k in ks:
    lo, hi = 1e-6, 0.499
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if ((1 + mid) / (1 - mid)) ** k < k / mid + 1:
            lo = mid
        else:
            hi = mid
    q_ub_ell.append(k / (0.5 * (lo + hi)) + 1.0)

q_ub_sq = [float(k * k) for k in ks]

ax2.loglog(ks, q_ub_sq, ":", color="#6b7280", linewidth=1.3, label=r"$k^2$ (reference scale)")
ax2.loglog(ks, q_ub_ell, "-s", color="#1d4ed8", markersize=3.8, linewidth=1.6,
           label=r"Ellipsoid UB $\inf_\tau \max(\cdot)$ (Thm. 2)")
ax2.loglog(ks, q_lb_prism, "-o", color="#b45309", markersize=4.0, linewidth=1.6,
           label=r"Prism LB $K_{k,2m+1}$ (Thm. 3)")
ax2.loglog(ks, q_lb_asym, "--", color="#dc2626", linewidth=1.4,
           label=r"Closed-form LB $k/(2\ln k)$")

ax2.set_xlabel(r"Slice dimension $k$")
ax2.set_ylabel(r"Affine-to-central ratio $Q_k$")
ax2.set_title(r"(b) Affine-to-Central Bounds: $\Omega(k/\ln k)$ vs. $O(k^2/\ln k)$")
ax2.legend(loc="upper left", frameon=True, framealpha=0.92)
ax2.grid(True, which="both", linestyle=":", alpha=0.4)

fig.tight_layout()
out = pathlib.Path(__file__).resolve().parent / "fig_overview.pdf"
fig.savefig(out, bbox_inches="tight")
print("Saved", out)
