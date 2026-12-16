# Exact Planar Constant, Symmetric Flatness Bounds, and Affine-to-Central Separations in Koldobsky's Discrete Slicing Problem

**Author:** Lluis Eriksson (`editor@airr.science`)  
**License:** MIT

Companion verification repository for five unconditional theorems on Alexander Koldobsky's (2013) discrete slicing problem:

1. **Theorem 1 (Exact planar constant):** $d_2 = 3/2$ is exact, with equality for $K \in \mathcal{K}_{os}^2$ ($\dim(K \cap \mathbb{Z}^2) = 2$) if and only if $K = U([-1, 1]^2)$ for some $U \in \mathrm{GL}_2(\mathbb{Z})$ (sharpening Alexander-Henk-Zvavitch 2017, $d_2 \le 4$).
2. **Theorem 2 (Symmetric convex-hull covering & symmetric flatness reduction):** $G(K \cap A) \le ((1+\mu_0)/(1-\mu_0))^k G(K \cap L)$ for $\mu_0 = \mu_{\Lambda_0}(K \cap L) < 1$, yielding $Q_k = O(k\,\omega_{\mathrm{sym}}(k)/\log(k+1))$ and $d_n = O(n^2\omega_{\mathrm{sym}}(n-1)/\log(n+1))$. Classical Banaszczyk (1996) alone gives $Q_k = O(k^2)$ and $d_n = O(n^3)$ (eliminating all logarithmic factors from Freyer-Henk 2024); Letwin-Reis-Rothvoss (2026) gives $O(n^3/\sqrt{\log n})$; ellipsoids (Banaszczyk 1993) give $Q_k^{\mathrm{ell}} \le (1+o(1))k^2/\ln k$ and $d_n^{\mathrm{ell}} \le (1+o(1))\frac{3}{\pi e} n^3/\ln n$.
3. **Theorem 3 (First super-constant lower bound on $Q_k$):** $Q_1 = 4/3$ exact and $Q_k > k/(2\ln k)$ for every integer $k \ge 2$ via oblique lattice prisms $K_{k,2m+1}$.
4. **Theorem 4 (Sharp Projection-Width Lemma & linear large-width regime):** $\mathrm{wdt}_{\Lambda_0}(K \cap H_0) \ge \frac{1}{2}\mathrm{wdt}(K)$ (sharp in every $n \ge 2$), giving optimal linear order $O(n)$ whenever $\mathrm{wdt}(K) \ge 4(n-1)\omega_{\mathrm{sym}}(n-1)$.
5. **Theorem 5 (Sharp $\Theta(\sqrt{n})$ lattice Busemann-Klartag volume slicing):** Sharp $\Theta(\sqrt{n})$ constant for the continuous lattice-normalized volume slicing problem (upper bound via Busemann 1949 + Hensley 1980 + Minkowski + Klartag-Lehec 2024; lower bound via $B_2^n$ and Minkowski-Hlawka).

## Verification Layers

```bash
# 1. Exact zero-float rational verification (AST (0, 0, 0))
python3 verify/verify_zero_float.py

# 2. 50-digit arbitrary-precision verification (mpmath)
python3 verify/hp_check.py

# 3. Digit-for-digit LaTeX certificate sync and style check
python3 verify/check_tex_sync.py

# 4. Adversarial test suite
pytest -v -W error tests/test_verification.py

# 5. Pure-Init Lean 4.36.0 formalization (standard axioms <= {propext, Quot.sound})
cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean
```
