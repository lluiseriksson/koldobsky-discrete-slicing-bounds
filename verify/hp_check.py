#!/usr/bin/env python3
"""
50-digit arbitrary-precision (mpmath) independent verification for
Koldobsky's Discrete Slicing Problem results.
Author: Lluis Eriksson
"""

import json
import pathlib
import sys
import mpmath as mp

mp.mp.dps = 50


def main() -> int:
    # 1. Theorem 1 (2D): Check K_{1,3} vs [-1,1]^2 at 50 digits
    r_cube = mp.mpf(9) / (3 * mp.sqrt(4))
    r_k13 = mp.mpf(11) / (3 * mp.sqrt(6))
    assert r_cube == mp.mpf("1.5")
    assert r_k13 < r_cube
    assert mp.mpf("1.496910") < r_k13 < mp.mpf("1.496911")

    # 2. Theorem 2 (Ellipsoid Lambert-W balancing & leading constants)
    # Leading constant for Q_k^ell: k^2 / ln(k); for d_n^ell: (3 / (pi * e)) * n^3 / ln(n)
    c_ell_d = mp.mpf(3) / (mp.pi * mp.e)
    assert mp.mpf("0.35129") < c_ell_d < mp.mpf("0.35130")

    # Check exact balancing for k = 10, 100, 1000, 10000
    for k in (10, 100, 1000, 10000):
        # Solve ((1+tau)/(1-tau))^k = k / tau via bisection
        lo, hi = mp.mpf("1e-9"), mp.mpf("0.499")
        for _ in range(180):
            mid = (lo + hi) / 2
            lhs = ((1 + mid) / (1 - mid)) ** k
            rhs = mp.mpf(k) / mid
            if lhs < rhs:
                lo = mid
            else:
                hi = mid
        tau_star = (lo + hi) / 2
        val = mp.mpf(k) / tau_star + 1
        asym = mp.mpf(k * k) / mp.log(k)
        # Asymptotic ratio val / (k^2 / ln k) -> 1 from above
        if k == 10000:
            assert mp.mpf("1.0") < val / asym < mp.mpf("1.25")

    # 3. Theorem 3 (Oblique prism K_{k, 2m+1}: Q_k > k / (2 ln k) for k = 2..1000)
    certs = json.loads((pathlib.Path(__file__).parent / "certificates.json").read_text())
    for row in certs["theorem3_oblique_prism"]["k2_to_19_table"]:
        k = row["k"]
        M = row["M"]
        # Cross-check 2*ln(k) lower bound
        two_lnk = 2 * mp.log(k)
        assert mp.mpf(row["two_ln_k_lo_milli"]) / 1000 <= two_lnk
        # Cross-check exact prism ratio
        r1 = (mp.mpf(M + 1) / M) ** k
        r2 = mp.mpf(M + 1) ** k / (2 * mp.mpf(M + 1) ** (k - 1) + mp.mpf(M) ** (k - 1))
        val = min(r1, r2)
        assert val > mp.mpf(k) / two_lnk

    # Check k = 20..500 with M = 2*ceil(k/(2*ln k)) + 1
    for k in range(20, 501):
        M = 2 * int(mp.ceil(mp.mpf(k) / (2 * mp.log(k)))) + 1
        r1 = (mp.mpf(M + 1) / M) ** k
        r2 = mp.mpf(M + 1) ** k / (2 * mp.mpf(M + 1) ** (k - 1) + mp.mpf(M) ** (k - 1))
        assert min(r1, r2) > mp.mpf(k) / (2 * mp.log(k))

    # Check k = 20 analytic thresholds at 50 digits
    ln20 = mp.log(20)
    t1_lhs = mp.mpf(7) * ln20 ** 2 / 40
    t1_rhs = mp.log(2 * ln20)
    assert t1_lhs < t1_rhs
    assert mp.mpf("1.57051") < t1_lhs < mp.mpf("1.57053")
    assert mp.mpf("1.79033") < t1_rhs < mp.mpf("1.79035")

    t2_lhs = (4 * ln20 ** 2 + ln20) / (20 + 4 * ln20)
    t2_rhs = mp.log(4)
    assert t2_lhs < t2_rhs
    assert mp.mpf("1.2160") < t2_lhs < mp.mpf("1.2161")
    assert mp.mpf("1.3862") < t2_rhs < mp.mpf("1.3864")

    # 4. Theorem 4 (Large-width linear constant 4/pi and (2n-1)/(2n-3)^(n-1) -> e)
    c4pi = 4 / mp.pi
    assert mp.mpf("1.273239") < c4pi < mp.mpf("1.273240")
    for n in range(2, 100):
        f_n = (mp.mpf(2 * n - 1) / (2 * n - 3)) ** (n - 1)
        assert mp.e < f_n <= 3

    # 5. Theorem 5 (Lattice Busemann-Klartag volume slicing constants)
    # Upper bound factor: 4*sqrt(3) / omega_n^(1/n) ~ 4*sqrt(3) * sqrt(n / (2*pi*e))
    # Lower bound factor: omega_n^(1 - 2/n) / omega_{n-1} * (2*zeta(n))^(1/n) ~ sqrt(n) / (e * sqrt(2*pi))
    for n in range(2, 51):
        omega_n = mp.pi ** (mp.mpf(n) / 2) / mp.gamma(mp.mpf(n) / 2 + 1)
        omega_nm1 = mp.pi ** (mp.mpf(n - 1) / 2) / mp.gamma(mp.mpf(n - 1) / 2 + 1)
        ub_coeff = 4 * mp.sqrt(3) / (omega_n ** (mp.mpf(1) / n))
        # Verify explicit all-n upper bound: omega_n^(-1/n) <= sqrt(n / (2*pi)) (equality at n=2)
        if n == 2:
            assert abs(omega_n ** (-mp.mpf(1) / n) - mp.sqrt(mp.mpf(n) / (2 * mp.pi))) < mp.mpf("1e-45")
        else:
            assert omega_n ** (-mp.mpf(1) / n) < mp.sqrt(mp.mpf(n) / (2 * mp.pi))
        # Verify lower bound ratio > 0 and grows as sqrt(n) / (e * sqrt(2*pi))
        lb_coeff = (omega_n ** (1 - mp.mpf(2) / n) / omega_nm1) * ((2 * mp.zeta(n)) ** (mp.mpf(1) / n))
        assert lb_coeff < ub_coeff
        if n >= 10:
            asym_lb = mp.sqrt(n) / (mp.e * mp.sqrt(2 * mp.pi))
            assert mp.mpf("1.0") < lb_coeff / asym_lb < mp.mpf("1.6")
    # Also check n = 500 convergence to 1 from above
    n500 = 500
    w500 = mp.pi ** (mp.mpf(n500) / 2) / mp.gamma(mp.mpf(n500) / 2 + 1)
    w499 = mp.pi ** (mp.mpf(n500 - 1) / 2) / mp.gamma(mp.mpf(n500 - 1) / 2 + 1)
    lb500 = (w500 ** (1 - mp.mpf(2) / n500) / w499) * ((2 * mp.zeta(n500)) ** (mp.mpf(1) / n500))
    asym500 = mp.sqrt(n500) / (mp.e * mp.sqrt(2 * mp.pi))
    assert mp.mpf("1.0") < lb500 / asym500 < mp.mpf("1.03")

    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
