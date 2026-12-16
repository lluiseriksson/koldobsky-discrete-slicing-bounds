# Exact Planar Constant, Symmetric Flatness Bounds, and Affine-to-Central Separations in Koldobsky's Discrete Slicing Problem

**Author:** Lluis Eriksson (`editor@airr.science`)  
**License:** MIT

Companion verification repository for five theorems on Alexander Koldobsky's (2013) discrete slicing problem:

1. **Theorem 1.1 (Exact planar constant):** $d_2 = 3/2$ is exact, with equality for $K \in \mathcal{K}_{os}^2$ ($\dim(K \cap \mathbb{Z}^2) = 2$) if and only if $K = U([-1, 1]^2)$ for some $U \in \mathrm{GL}_2(\mathbb{Z})$ (sharpening Alexander-Henk-Zvavitch 2017, $d_2 \le 4$).
2. **Theorem 1.2 & Corollary 1.3 (Symmetric convex-hull covering & symmetric flatness reduction):** $G(K \cap A) \le ((1+\mu_0)/(1-\mu_0))^k G(K \cap L)$ for $\mu_0 = \mu_{\Lambda_0}(K \cap L) < 1$, yielding $Q_k = O(k\,\omega_{\mathrm{sym}}(k)/\log(k+1))$ and $d_n = O(n^2\omega_{\mathrm{sym}}(n-1)/\log(n+1))$. Classical Banaszczyk (1996) alone gives $Q_k = O(k^2)$ and $d_n = O(n^3)$ (eliminating all logarithmic factors from Freyer-Henk 2024); ellipsoids (Banaszczyk 1993) give $Q_k^{\mathrm{ell}} \le (1+o(1))k^2/\ln k$ and $d_n^{\mathrm{ell}} \le (1+o(1))\frac{3}{\pi e} n^3/\ln n$; $B$-convex bodies give $O(n^3/\log(n+1))$.
3. **Theorem 1.4 (Super-constant lower bound on $Q_k$ & exact $Q_1$):** $Q_1 = 4/3$ exact and $Q_k > k/(2\ln k)$ for every integer $k \ge 2$ via oblique lattice prisms $K_{k,2m+1}$.
4. **Theorem 1.5 (Dual projection-width bound & linear large-width regime):** $\mathrm{wdt}_{\Lambda_0}(K \cap H_0) \ge \frac{1}{2}\mathrm{wdt}(K)$ (sharp in every $n \ge 2$), giving linear order $O(n)$ whenever $\mathrm{wdt}(K) \ge 4(n-1)\omega_{\mathrm{sym}}(n-1)$.
5. **Theorem 1.6 (Sharp-order $\Theta(\sqrt{n})$ lattice Busemann-Klartag volume slicing):** Sharp order $\Theta(\sqrt{n})$ for the continuous lattice-normalized volume slicing problem (upper bound via Busemann 1949 + Hensley 1980 + Minkowski + Klartag-Lehec 2024; lower bound via $B_2^n$ and Minkowski-Hlawka).

## Verification Layers and Scope

- `verify/verify_zero_float.py`: Exact zero-float rational/integer verifier (`AST_AUDIT=(0,0,0)`), including certified rational series bounds for $\ln k$, $\pi$, and $e$.
- `verify/hp_check.py`: 50-digit arbitrary-precision check (`mpmath`, `HP_ALL_PASS`).
- `verify/check_tex_sync.py`: Digit-for-digit certificate sync, 29/29 Lean declaration sync, and style audit.
- `tests/test_verification.py`: Adversarial `pytest -v -W error` suite with negative controls.
- `lean/`: Pure-`Init` Lean 4.36.0 development (`-DwarningAsError=true`, 29 audited `Int`/`Nat` declarations, standard `Init` axioms contained in `{propext, Quot.sound}`). Transcendental inequalities and continuous convex-geometric theorems are not formalized in pure-`Init` Lean and are verified in Python / proved analytically in `paper/main.tex`.
