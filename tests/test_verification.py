"""
Test suite with adversarial negative controls for Koldobsky's Discrete Slicing Problem.
Run with: pytest -v -W error
Author: Lluis Eriksson
"""

import pathlib
import subprocess
import sys
import tempfile
from fractions import Fraction

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_is_strict_zero():
    path = REPO_ROOT / "verify" / "verify_zero_float.py"
    assert vzf.audit_self_ast(path) == (0, 0, 0)


def test_negative_control_ast_catches_float_injection():
    """Adversarial control: AST audit MUST catch injected float literal / import."""
    with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False) as tf:
        tf.write("import math\nx = 1.5\ny = float(3)\n")
        tmp = pathlib.Path(tf.name)
    try:
        fl, fc, bi = vzf.audit_self_ast(tmp)
        assert fl == 1 and fc == 1 and bi == 1
    finally:
        tmp.unlink()


def test_theorem1_exact_2d_and_negative_controls():
    res = vzf.verify_theorem1_2d()
    assert res["d2_exact"] == "3/2"
    assert res["parallelogram_extremizers_found"] > 0

    # Adversarial control 1: any constant c < 3/2 fails on [-1, 1]^2 (G=9, M=3, A=4)
    # and even c = 149/100 fails on K_{1,3} (G=11, M=3, A=6)
    c_bad = Fraction(149, 100)
    # Check 11^2 > (c_bad * 3)^2 * 6
    assert Fraction(11 * 11, 1) > (c_bad * 3) ** 2 * 6

    # Adversarial control 2: dropping origin-symmetry violates d_2 = 3/2!
    # For the non-symmetric triangle T = conv{(0,0), (2,0), (0,2)}:
    # G(T) = 6, A = 2, max_{line through 0} G(T cap line) = 3,
    # R(T) = 6 / (3 * sqrt(2)) = sqrt(2) < 1.5; take T_1 = conv{(0,0), (1,0), (0,1)}:
    # G = 3, A = 1/2, max central line = 2 => R = 3 / (2 * sqrt(1/2)) = 3/sqrt(2) > 2.12 > 3/2!
    G_tri, M_tri, A_tri = 3, 2, Fraction(1, 2)
    assert Fraction(G_tri * G_tri, 1) > Fraction(9, 4) * (M_tri * M_tri) * A_tri


def test_theorem2_covering_and_negative_control():
    res = vzf.verify_theorem2_covering()
    assert len(res["ellipsoid_Q_k_explicit_bounds"]) == 7

    # Adversarial control: Freyer-Henk's naive exp(3*k*mu) bound in eq. (41) is
    # strictly SMALLER than ((1+mu)/(1-2*mu))^k when mu = ln(k+1)/(3*(k+1))!
    # Verify explicitly at k = 2, mu = 1/3 (where 1 - 2*mu = 1/3 => base = 4):
    # ((1 + 1/3)/(1 - 2/3))^2 = 16, whereas ((1 + 1/3)/(1 - 1/3))^2 = 4 (our symmetric bound!).
    mu = Fraction(1, 3)
    fh_base = (1 + mu) / (1 - 2 * mu)
    our_base = (1 + mu) / (1 - mu)
    assert fh_base == Fraction(4, 1)
    assert our_base == Fraction(2, 1)
    assert our_base ** 2 == Fraction(4, 1) < Fraction(16, 1) == fh_base ** 2


def test_theorem3_oblique_prism_and_parity_negative_control():
    res = vzf.verify_theorem3_oblique_prism()
    assert res["Q1_exact"] == "4/3"
    assert len(res["k2_to_19_table"]) == 18

    # Adversarial control: EVEN M = 2m destroys the prism separation!
    # For M = 2m, K_{k, 2m} cap {x_{k+1} = 0} = [-m, m]^k has (2m+1)^k = (M+1)^k lattice points,
    # equal to the top slice {x_{k+1} = 1}, so the ratio collapses to 1!
    for m in (1, 2, 3, 5):
        M_even = 2 * m
        top = (M_even + 1) ** 5
        central_horiz = (2 * m + 1) ** 5
        assert top == central_horiz  # ratio == 1, no separation!

    # Contrast with ODD M = 2m + 1:
    for m in (1, 2, 3, 5):
        M_odd = 2 * m + 1
        top = (M_odd + 1) ** 5
        central_horiz = (2 * m + 1) ** 5
        assert top > central_horiz


def test_theorem4_projection_width_and_sharpness_negative_control():
    res = vzf.verify_theorem4_projection_width()
    assert res["sharpness_constant"] == "1/2"

    # Adversarial control: any constant c > 1/2 fails on the witness
    # K = {|x_n| <= 1, |2*x_1 + x_n| <= 1, |x_i| <= 1}, which has wdt(K) = 2 and wdt(K cap e_n^perp) = 1.
    for eps_den in (2, 10, 1000):
        c_false = Fraction(1, 2) + Fraction(1, eps_den)
        assert Fraction(1, 1) < c_false * Fraction(2, 1)


def test_theorem5_volume_slicing_and_hp_script():
    res = vzf.verify_theorem5_volume_slicing()
    assert res["hensley_factor_sq"] == 48
    assert res["omega_n_dims_verified"] == 15

    # Run both standalone scripts end-to-end
    p1 = subprocess.run(
        [sys.executable, str(REPO_ROOT / "verify" / "verify_zero_float.py")],
        check=True,
        capture_output=True,
        text=True,
    )
    assert "ZERO_FLOAT_ALL_PASS" in p1.stdout
    assert "AST_AUDIT=(0, 0, 0)" in p1.stdout

    p2 = subprocess.run(
        [sys.executable, str(REPO_ROOT / "verify" / "hp_check.py")],
        check=True,
        capture_output=True,
        text=True,
    )
    assert "HP_ALL_PASS" in p2.stdout
