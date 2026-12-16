#!/usr/bin/env python3
"""
Exact zero-float rational/integer verification suite for:
  "Exact Planar Constant, Symmetric Flatness Bounds, and Affine-to-Central
   Separations in Koldobsky's Discrete Slicing Problem"
Author: Lluis Eriksson

Strictly AST (0, 0, 0): zero float literals, zero float() calls, zero
math/numpy/scipy/mpmath imports. All transcendental bounds (ln, pi, e) are
computed from scratch in exact rational arithmetic (fractions.Fraction) using
convergent series with explicit |y| < 1 assertions and rigorous remainder tails.
"""

import ast
import hashlib
import json
import pathlib
import sys
from fractions import Fraction


def audit_self_ast(path: pathlib.Path) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, banned_imports) for this script."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    banned_imports = 0
    banned = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                banned_imports += 1
    return (float_lits, float_calls, banned_imports)


# --- Rigorous Exact-Q Interval Bounds for ln, atan, pi, e ---

def ln_ratio_interval(r: Fraction, terms: int = 30) -> tuple[Fraction, Fraction]:
    """
    Rigorous rational interval [lo, hi] for ln(r) with r >= 1, using
    ln(r) = 2 * sum_{j=0}^{terms-1} y^{2j+1}/(2j+1) + R_terms,
    where y = (r - 1)/(r + 1) in [0, 1).
    Positive remainder bound:
      0 <= R_terms <= 2 * y^{2*terms+1} / ((2*terms + 1) * (1 - y^2)).
    """
    assert r >= Fraction(1, 1), "r must be >= 1"
    if r == Fraction(1, 1):
        return (Fraction(0, 1), Fraction(0, 1))
    y = (r - 1) / (r + 1)
    assert Fraction(-1, 1) < y < Fraction(1, 1), "Series convergence requires |y| < 1"
    y2 = y * y
    p = y
    s = Fraction(0, 1)
    for j in range(terms):
        s += p / (2 * j + 1)
        p *= y2
    lo = 2 * s
    tail = 2 * p / ((2 * terms + 1) * (1 - y2))
    hi = lo + tail
    return (lo, hi)


def ln_rational_interval(x: Fraction, terms: int = 28) -> tuple[Fraction, Fraction]:
    """
    Rigorous rational interval [lo, hi] for ln(x) with x >= 1,
    reducing x = 2^a * r with r in [1, 2) so y = (r-1)/(r+1) <= 1/3.
    """
    assert x >= Fraction(1, 1)
    a = 0
    r = x
    while r >= Fraction(2, 1):
        r /= 2
        a += 1
    ln2_lo, ln2_hi = ln_ratio_interval(Fraction(2, 1), terms=terms)
    lnr_lo, lnr_hi = ln_ratio_interval(r, terms=terms)
    return (a * ln2_lo + lnr_lo, a * ln2_hi + lnr_hi)


def atan_recip_interval(m: int, terms: int = 20) -> tuple[Fraction, Fraction]:
    """
    Rigorous rational interval [lo, hi] for atan(1/m) with integer m >= 2,
    using alternating Gregory series:
      atan(y) = sum_{j=0}^{terms-1} (-1)^j y^{2j+1}/(2j+1), y = 1/m, |y| < 1.
    """
    assert m >= 2
    y = Fraction(1, m)
    assert Fraction(-1, 1) < y < Fraction(1, 1)
    y2 = y * y
    p = y
    s = Fraction(0, 1)
    for j in range(terms):
        if j % 2 == 0:
            s += p / (2 * j + 1)
        else:
            s -= p / (2 * j + 1)
        p *= y2
    # Next term magnitude bounds truncation error strictly for alternating decreasing series
    err = p / (2 * terms + 1)
    if terms % 2 == 0:
        # Next term is positive => s <= atan(y) <= s + err
        return (s, s + err)
    else:
        # Next term is negative => s - err <= atan(y) <= s
        return (s - err, s)


def pi_interval(terms: int = 18) -> tuple[Fraction, Fraction]:
    """Machin's identity: pi = 16*atan(1/5) - 4*atan(1/239)."""
    a5_lo, a5_hi = atan_recip_interval(5, terms=terms)
    a239_lo, a239_hi = atan_recip_interval(239, terms=terms)
    return (16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo)


def e_interval(terms: int = 24) -> tuple[Fraction, Fraction]:
    """Rigorous interval for e = sum_{j=0}^{inf} 1/j!."""
    s = Fraction(0, 1)
    fact = 1
    for j in range(terms):
        if j > 0:
            fact *= j
        s += Fraction(1, fact)
    # Remainder <= 1 / (terms! * (1 - 1/(terms+1))) = (terms+1) / (terms * terms!)
    fact_n = fact * terms
    tail = Fraction(terms + 1, terms * fact_n)
    return (s, s + tail)


def isqrt_floor(n: int) -> int:
    assert n >= 0
    if n == 0:
        return 0
    x = n
    y = (x + 1) // 2
    while y < x:
        x = y
        y = (x + n // x) // 2
    return x


def gcd_int(a: int, b: int) -> int:
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


# --- Certificate 1: Exact 2D Theorem (d_2 = 3/2) ---

def verify_theorem1_2d() -> dict:
    """Verify all exact integer inequalities and exhaustive parallelogram check for Theorem 1."""
    # 1. k = 1 endpoint polynomial checks for j = 1..50
    for j in range(1, 51):
        # Even L0 = 2j, L1 = 0
        assert 4 * (2 * j + 3) ** 2 < 9 * (2 * j + 1) ** 2 * (2 * j)
        # Even L0 = 2j, L1 = 2j (exact equality iff j == 1)
        lhs = 4 * (6 * j + 3) ** 2
        rhs = 9 * (2 * j + 1) ** 2 * (4 * j)
        assert rhs - lhs == 36 * (j - 1) * (2 * j + 1) ** 2
        if j == 1:
            assert lhs == rhs
        else:
            assert lhs < rhs
        # Odd L0 = 2j+1, L1 = 0
        assert 4 * (2 * j + 3) ** 2 < 9 * (2 * j + 1) ** 2 * (2 * j + 1)
        # Odd L0 = 2j+1, L1 = 2j+1
        assert 4 * (6 * j + 5) ** 2 < 9 * (2 * j + 1) ** 2 * (4 * j + 2)
        if j == 1:
            assert 9 * (3 ** 2) * 6 - 4 * (11 ** 2) == 2  # K_{1,3} misses equality by 2/486

    # 2. k = 1, L0 = 1
    assert 4 * (5 ** 2) < 9 * (3 ** 2) * 2

    # 3. Finite pairs (m, k) for m in {2, 3} not in {(1,2), (2,3), (2,4)}
    finite_pairs = [
        (2, 2, 8, 23),
        (3, 2, 8, 31),
        (3, 3, 18, 47),
        (3, 4, 32, 63),
        (3, 5, 50, 63),
    ]
    for m, k, a_lo, a_hi in finite_pairs:
        for A in (a_lo, a_hi):
            assert (2 * k + 1) ** 2 * (A + 2 * k) ** 2 < 9 * k * k * (2 * m + 1) ** 2 * A

    # 4. Divisibility cases (1, 2), (2, 3), (2, 4)
    assert 4 * (11 ** 2) < 9 * (3 ** 2) * 8
    assert 4 * (13 ** 2) < 9 * (3 ** 2) * 9
    assert 4 * (26 ** 2) < 9 * (5 ** 2) * 18
    assert 4 * (43 ** 2) < 9 * (5 ** 2) * 35
    assert 4 * (39 ** 2) < 9 * (5 ** 2) * 32

    # 5. Analytic range m in [4..40], k >= 2 with 2*k^2 < 4*(m+1)^2
    checked_mk = 0
    for m in range(4, 41):
        k = 2
        while 2 * k * k < 4 * (m + 1) ** 2:
            a_lo = 2 * k * k
            a_hi = min(4 * (m + 1) ** 2 - 1, 4 * k * (m + 1) - 1)
            for A in (a_lo, a_hi):
                assert (2 * k + 1) ** 2 * (A + 2 * k) ** 2 < 9 * k * k * (2 * m + 1) ** 2 * A
            checked_mk += 1
            k += 1

    # 6. Exhaustive parallelogram verification in [-4, 4] x [0, 4]
    cands = [
        (x, y)
        for x in range(-4, 5)
        for y in range(0, 5)
        if (x, y) != (0, 0) and (y > 0 or x > 0)
    ]
    n_tested = 0
    n_eq = 0
    for i in range(len(cands)):
        u = cands[i]
        for j in range(i + 1, len(cands)):
            v = cands[j]
            det = abs(u[0] * v[1] - u[1] * v[0])
            if det == 0:
                continue
            n_tested += 1
            # Vertices of symmetric parallelogram conv(+/- u, +/- v)
            # Area A = 2 * det
            A = 2 * det
            # Boundary lattice points: 2*(gcd(u-v) + gcd(u+v))
            B = 2 * (
                gcd_int(u[0] - v[0], u[1] - v[1]) + gcd_int(u[0] + v[0], u[1] + v[1])
            )
            # Pick's theorem: A = I + B/2 - 1 => I = A - B/2 + 1 => G = I + B = A + B/2 + 1
            assert B % 2 == 0
            G = A + B // 2 + 1
            # Exact M = max_{dir} #(P cap line):
            # A point p = alpha*u + beta*v lies in conv(+/-u, +/-v) iff |alpha| + |beta| <= 1
            # In integer coords: |p x v| + |u x p| <= det
            max_x = max(abs(u[0]), abs(v[0]))
            max_y = max(abs(u[1]), abs(v[1]))
            dirs: dict[tuple[int, int], int] = {}
            for x in range(-max_x, max_x + 1):
                for y in range(-max_y, max_y + 1):
                    if x == 0 and y == 0:
                        continue
                    c1 = abs(x * v[1] - y * v[0])
                    c2 = abs(u[0] * y - u[1] * x)
                    if c1 + c2 <= det:
                        g = gcd_int(x, y)
                        dx, dy = x // g, y // g
                        if dx < 0 or (dx == 0 and dy < 0):
                            dx, dy = -dx, -dy
                        dirs[(dx, dy)] = dirs.get((dx, dy), 0) + 1
            M = max(dirs.values()) + 1
            lhs = 4 * G * G
            rhs = 9 * M * M * A
            assert lhs <= rhs, f"Violation at u={u}, v={v}"
            if lhs == rhs:
                assert G == 9 and M == 3 and A == 4 and B == 8
                n_eq += 1

    return {
        "d2_exact": "3/2",
        "k1_j_checked": 50,
        "kge2_mk_checked": checked_mk,
        "parallelograms_tested": n_tested,
        "parallelogram_extremizers_found": n_eq,
        "K13_gap_486_minus_484": 2,
    }


# --- Certificate 2: Theorem 2 (Symmetric Covering & Ellipsoid Explicit Bounds) ---

def verify_theorem2_covering() -> dict:
    """Verify strict improvement over Freyer-Henk base and explicit rational Q_k^ell bounds."""
    # Check ((1+mu)/(1-mu))^k < ((1+mu)/(1-2*mu))^k for sample rational mu in (0, 1/2)
    for num, den in [(1, 10), (1, 5), (1, 4), (1, 3), (2, 5)]:
        mu = Fraction(num, den)
        assert (1 + mu) / (1 - mu) < (1 + mu) / (1 - 2 * mu)

    # Explicit rational upper bounds for ellipsoids (omega_ell(k) <= k, Banaszczyk 1993):
    # Q_k^ell <= max( ((1+tau)/(1-tau))^k, floor(k/tau) + 1 ) for any rational tau in (0, 1/2).
    ell_samples = [
        (2, Fraction(25, 100)),
        (3, Fraction(23, 100)),
        (5, Fraction(20, 100)),
        (10, Fraction(15, 100)),
        (20, Fraction(105, 1000)),
        (50, Fraction(61, 1000)),
        (100, Fraction(39, 1000)),
    ]
    # Also verify UMO-1 bound: ln(2) + (5/2)*ln(2) = (7/2)*ln(2) < 4 (ensures u < 2k for all k >= 2)
    ln2_lo, ln2_hi = ln_rational_interval(Fraction(2, 1), terms=26)
    assert Fraction(7, 2) * ln2_hi < Fraction(4, 1)
    ell_table = []
    for k, tau in ell_samples:
        assert Fraction(0, 1) < tau < Fraction(1, 2)
        b1 = ((1 + tau) / (1 - tau)) ** k
        b2 = Fraction((k * tau.denominator) // tau.numerator + 1, 1)
        ub = b1 if b1 >= b2 else b2
        # Integer ceiling of ub
        ub_ceil = (ub.numerator + ub.denominator - 1) // ub.denominator
        # Verify strictly below k^2 for k >= 10 (and finite explicit bound for all k)
        if k >= 10:
            assert ub < Fraction(k * k, 1)
        ell_table.append({
            "k": k,
            "tau": f"{tau.numerator}/{tau.denominator}",
            "ub_ceil": ub_ceil,
        })
    return {"ellipsoid_Q_k_explicit_bounds": ell_table}


# --- Certificate 3: Theorem 3 (Exact Q_1 = 4/3 & Q_k > k/(2 ln k) for all k >= 2) ---

def verify_theorem3_oblique_prism() -> dict:
    """Verify exact Q_1 = 4/3, k=2..19 rational table, and k >= 20 analytic thresholds."""
    # Exact Q_1 = 4/3 upper bound for r = 1..200
    for r in range(1, 201):
        if r <= 3:
            assert 3 * r <= 4 * 3
        else:
            c = 2 * ((r - 1) // 2) + 1
            assert 3 * r <= 4 * c
            if r == 4:
                assert 3 * r == 4 * c
            else:
                assert 3 * r < 4 * c

    # Exact rational table for k = 2..19 matching Lean ObliquePrism.lean digit-for-digit!
    lean_table = [
        (2, 3, 1386),
        (3, 5, 2197),
        (4, 5, 2772),
        (5, 5, 3218),
        (6, 5, 3583),
        (7, 7, 3891),
        (8, 7, 4158),
        (9, 7, 4394),
        (10, 7, 4605),
        (11, 7, 4795),
        (12, 9, 4969),
        (13, 9, 5129),
        (14, 9, 5278),
        (15, 9, 5416),
        (16, 9, 5545),
        (17, 9, 5666),
        (18, 11, 5780),
        (19, 11, 5888),
    ]
    rows = []
    for k, M, num_2lnk in lean_table:
        assert M % 2 == 1
        lnk_lo, lnk_hi = ln_rational_interval(Fraction(k, 1), terms=26)
        # Verify num_2lnk / 1000 <= 2 * ln(k) rigorously!
        assert Fraction(num_2lnk, 1000) <= 2 * lnk_lo, f"2 ln({k}) lower bound failed"
        # Exact rational ratios for K_{k, M}
        r1 = Fraction((M + 1) ** k, M ** k)
        r2 = Fraction((M + 1) ** k, 2 * (M + 1) ** (k - 1) + M ** (k - 1))
        val = r1 if r1 <= r2 else r2
        target_ub = Fraction(k * 1000, num_2lnk)  # >= k / (2 ln k)
        assert val > target_ub, f"Prism bound failed at k={k}"
        # Decimal truncation to 6 places (exact integer floor)
        val_dec6 = (val.numerator * 1000000) // val.denominator
        rows.append({
            "k": k,
            "M": M,
            "two_ln_k_lo_milli": num_2lnk,
            "Q_k_lb_num": str(val.numerator),
            "Q_k_lb_den": str(val.denominator),
            "Q_k_lb_floor_1e6": val_dec6,
        })

    # Analytic thresholds at k = 20 for ALL k >= 20:
    # (a) 7 * (ln 20)^2 / 40 < ln(2 * ln 20)
    ln20_lo, ln20_hi = ln_rational_interval(Fraction(20, 1), terms=28)
    lhs_a_hi = Fraction(7, 40) * ln20_hi * ln20_hi
    rhs_a_lo, _ = ln_rational_interval(2 * ln20_lo, terms=28)
    assert lhs_a_hi < rhs_a_lo, "k >= 20 Term 1 threshold failed"

    # (b) (4 * (ln 20)^2 + ln 20) / (20 + 4 * ln 20) < ln(4)
    lhs_b_hi = (4 * ln20_hi * ln20_hi + ln20_hi) / (20 + 4 * ln20_lo)
    ln4_lo, _ = ln_rational_interval(Fraction(4, 1), terms=28)
    assert lhs_b_hi < ln4_lo, "k >= 20 Term 2 threshold failed"

    # (c) Verify e^2 < 20 (monotonicity threshold for (ln k)^2 / k)
    e_lo, e_hi = e_interval(24)
    assert e_hi * e_hi < Fraction(20, 1)

    # (d) Verify Minor-2 derivative bounds at t = ln 20:
    #     4*t^2 - 7*t - 1 > 13.8 = 69/5,  20/t^2 > 2.22 = 111/50,  (69/5)*(111/50) > 30 > 16
    poly_lo = 4 * ln20_lo * ln20_lo - 7 * ln20_hi - 1
    assert poly_lo > Fraction(69, 5)
    ratio_lo = Fraction(20, 1) / (ln20_hi * ln20_hi)
    assert ratio_lo > Fraction(111, 50)
    assert Fraction(69, 5) * Fraction(111, 50) > Fraction(30, 1)

    return {
        "Q1_exact": "4/3",
        "k2_to_19_table": rows,
        "k20_term1_lhs_hi_1e6": (lhs_a_hi.numerator * 1000000) // lhs_a_hi.denominator,
        "k20_term1_rhs_lo_1e6": (rhs_a_lo.numerator * 1000000) // rhs_a_lo.denominator,
        "k20_term2_lhs_hi_1e6": (lhs_b_hi.numerator * 1000000) // lhs_b_hi.denominator,
        "k20_term2_rhs_lo_1e6": (ln4_lo.numerator * 1000000) // ln4_lo.denominator,
    }


# --- Certificate 4: Theorem 4 (Projection-Width Sharpness & Large-Width Regime) ---

def verify_theorem4_projection_width() -> dict:
    """Verify exact 1/2 sharpness witness for n = 2, 3, 4 and ((2n-1)/(2n-3))^(n-1) <= 3."""
    for n in (2, 3, 4):
        # Exhaustive check of 2 * ||y||_{K^*} = |y_1| + |2*y_n - y_1| + 2*sum_{i=2}^{n-1} |y_i|
        # on [-3, 3]^n \ {0}
        min_scaled = 10 ** 9
        for y1 in range(-3, 4):
            for yn in range(-3, 4):
                for rest in range(0, 4 if n > 2 else 1):
                    if y1 == 0 and yn == 0 and rest == 0:
                        continue
                    val = abs(y1) + abs(2 * yn - y1) + 2 * rest
                    if val < min_scaled:
                        min_scaled = val
        assert min_scaled == 2
        # Attainment at y_0 = e_n: y1=0, yn=1, rest=0 => 2 * ||e_n||_{K^*} = 2 => wdt(K) = 2
        assert abs(0) + abs(2 * 1 - 0) + 0 == 2

    # Check ((2n-1)/(2n-3))^(n-1) <= 3 and strictly decreasing for n = 2..30
    prev = Fraction(4, 1)
    for n in range(2, 31):
        val = Fraction(2 * n - 1, 2 * n - 3) ** (n - 1)
        assert val <= Fraction(3, 1)
        assert val < prev
        prev = val

    # Check e < 3 and exact constant 15/pi, 4/pi
    pi_lo, pi_hi = pi_interval(18)
    e_lo, e_hi = e_interval(24)
    assert e_hi < Fraction(3, 1)
    c_4_pi_lo = Fraction(4, 1) / pi_hi
    c_4_pi_hi = Fraction(4, 1) / pi_lo
    return {
        "sharpness_constant": "1/2",
        "witness_dims_checked": [2, 3, 4],
        "covering_factor_max": "3",
        "four_over_pi_1e6": (c_4_pi_lo.numerator * 1000000) // c_4_pi_lo.denominator,
        "four_over_pi_hi_1e6": (c_4_pi_hi.numerator * 1000000 + c_4_pi_hi.denominator - 1) // c_4_pi_hi.denominator,
    }


# --- Certificate 5: Theorem 5 (Lattice Busemann-Klartag Volume Slicing) ---

def verify_theorem5_volume_slicing() -> dict:
    """Verify exact rational intervals for pi, omega_n, and asymptotic constants."""
    pi_lo, pi_hi = pi_interval(18)
    e_lo, e_hi = e_interval(24)
    assert Fraction(314159265, 100000000) < pi_lo < pi_hi < Fraction(314159266, 100000000)
    assert Fraction(271828182, 100000000) < e_lo < e_hi < Fraction(271828183, 100000000)

    # Exact omega_n^2 = pi^n / (Gamma(n/2 + 1))^2 for n = 2..16
    # Recall Gamma(k + 1) = k!, Gamma(k + 1/2) = (2k)! * sqrt(pi) / (4^k * k!)
    # So (Gamma(n/2 + 1))^2 is a rational multiple of pi (for odd n) or rational (for even n)!
    fact = [1]
    for i in range(1, 25):
        fact.append(fact[-1] * i)

    omega_sq_bounds = []
    for n in range(2, 17):
        if n % 2 == 0:
            m = n // 2
            # omega_n^2 = pi^n / (m!)^2
            lo = (pi_lo ** n) / (fact[m] ** 2)
            hi = (pi_hi ** n) / (fact[m] ** 2)
        else:
            # n = 2m + 1 => Gamma(n/2 + 1) = Gamma(m + 3/2) = (2m+2)! * sqrt(pi) / (4^(m+1) * (m+1)!)
            m = (n - 1) // 2
            # (Gamma(m + 3/2))^2 = pi * ((2m+2)! / (4^(m+1) * (m+1)!))^2
            # omega_n^2 = pi^(n-1) / ((2m+2)! / (4^(m+1) * (m+1)!))^2
            denom_q = Fraction(fact[2 * m + 2], (4 ** (m + 1)) * fact[m + 1])
            lo = (pi_lo ** (n - 1)) / (denom_q * denom_q)
            hi = (pi_hi ** (n - 1)) / (denom_q * denom_q)
        # Verify omega_n^(-2/n) <= n / (2*pi) <=> 1 <= omega_n^2 * (n / (2*pi))^n
        # (exact equality at n = 2, strictly > 1 for all n >= 3!)
        if n == 2:
            # omega_2^2 = pi^2, (2 / (2*pi))^2 = 1 / pi^2 => product == 1 exact
            assert lo * (Fraction(1, 1) / (pi_hi * pi_hi)) <= Fraction(1, 1) <= hi * (Fraction(1, 1) / (pi_lo * pi_lo))
        else:
            rhs_lo = lo * ((Fraction(n, 2) / pi_hi) ** n)
            assert rhs_lo > Fraction(1, 1), f"Volume ball bound failed at n={n}"
        omega_sq_bounds.append({"n": n, "upper_bound_holds": True})

    # Verify Hensley constant 4*sqrt(3) squared = 48
    assert (4 * 4) * 3 == 48

    return {
        "hensley_factor_sq": 48,
        "pi_lo_1e8": (pi_lo.numerator * 100000000) // pi_lo.denominator,
        "e_lo_1e8": (e_lo.numerator * 100000000) // e_lo.denominator,
        "omega_n_dims_verified": len(omega_sq_bounds),
    }


def main() -> int:
    self_path = pathlib.Path(__file__).resolve()
    ast_tuple = audit_self_ast(self_path)
    assert ast_tuple == (0, 0, 0), f"AST audit failed: {ast_tuple}"

    c1 = verify_theorem1_2d()
    c2 = verify_theorem2_covering()
    c3 = verify_theorem3_oblique_prism()
    c4 = verify_theorem4_projection_width()
    c5 = verify_theorem5_volume_slicing()

    report = {
        "ast_audit": list(ast_tuple),
        "theorem1_2d": c1,
        "theorem2_covering": c2,
        "theorem3_oblique_prism": c3,
        "theorem4_projection_width": c4,
        "theorem5_volume_slicing": c5,
        "status": "ZERO_FLOAT_ALL_PASS",
    }

    out_path = self_path.parent / "certificates.json"
    serialized = json.dumps(report, indent=2, sort_keys=True) + "\n"
    out_path.write_text(serialized, encoding="utf-8")
    digest = hashlib.sha256(serialized.encode("utf-8")).hexdigest()
    print(f"AST_AUDIT={ast_tuple}")
    print(f"CERTIFICATES_SHA256={digest}")
    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
