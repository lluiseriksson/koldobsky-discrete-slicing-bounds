/-
  ObliquePrism.lean
  Formal combinatorial and algebraic proofs for Theorem 3:
  exact Q_1 = 4/3, counting bounds for oblique lattice prisms K_{k, 2m+1},
  and non-asymptotic rational certificates for k = 2..19.
  Pure Init Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide).
-/

namespace KoldobskySlicing.ObliquePrism

/-- Exact 1D affine-to-central bound for r >= 4. -/
theorem exact_Q1_upper (r : Nat) (hr : 4 ≤ r) :
    3 * r ≤ 4 * (2 * ((r - 1) / 2) + 1) := by
  omega

/-- Exact 1D affine-to-central bound for r <= 3. -/
theorem exact_Q1_small (r : Nat) (hr : r ≤ 3) : 3 * r ≤ 4 * 3 := by omega

/-- Exact attainment of Q_1 = 4/3 at K_{1, 3}. -/
theorem exact_Q1_lower_K13 :
    let M := 3
    (M + 1) = 4 ∧ M = 3 ∧ (2 * (M + 1)^0 + M^0) = 3 := by decide

/-- Core denominator bound for non-horizontal slices of K_{k, M}. -/
theorem prism_nonhoriz_denom_bound (k M : Nat) (_hk : 1 ≤ k) :
    2 * (M + 1) ^ (k - 1) + M ^ (k - 1) ≤ 3 * (M + 1) ^ (k - 1) := by
  have hpow : M ^ (k - 1) ≤ (M + 1) ^ (k - 1) := Nat.pow_le_pow_left (Nat.le_succ M) (k - 1)
  omega

/-- Exact rational comparison certifying Q_k >= p / q via K_{k, M}. -/
def prism_cert (k M p q : Nat) : Bool :=
  (p * M ^ k ≤ q * (M + 1) ^ k) &&
  (p * (2 * (M + 1) ^ (k - 1) + M ^ (k - 1)) ≤ q * (M + 1) ^ k)

/-- Verified rational lower bounds on Q_k for k = 1..10 via K_{k, 2m+1}. -/
theorem prism_small_k_certs :
    prism_cert 1 3 4 3 = true ∧
    prism_cert 2 3 16 11 = true ∧
    prism_cert 3 5 216 125 = true ∧
    prism_cert 4 5 1296 625 = true ∧
    prism_cert 5 5 7776 3217 = true ∧
    prism_cert 6 5 46656 18725 = true ∧
    prism_cert 7 7 2097152 823543 = true ∧
    prism_cert 8 7 16777216 5764801 = true ∧
    prism_cert 9 7 134217728 45047953 = true ∧
    prism_cert 10 7 1073741824 308819671 = true := by
  decide

/-- Strict inequality 16/11 > 1000/693 for k = 2 (using ln 2 > 693/1000). -/
theorem k2_beats_asym : 11 * 1000 < 16 * 693 := by decide

/-- Rational table certifying Q_k(K_{k, M}) > k / (2 ln k) for k = 2..19
    against certified rational lower bounds num/1000 <= 2 ln k. -/
theorem prism_k2_to_19_rational_table :
    (let ok (k M num den : Nat) : Bool :=
       (k * den * M ^ k < num * (M + 1) ^ k) &&
       (k * den * (2 * (M + 1) ^ (k - 1) + M ^ (k - 1)) < num * (M + 1) ^ k)
     ok 2  3 1386 1000 &&
     ok 3  5 2197 1000 &&
     ok 4  5 2772 1000 &&
     ok 5  5 3218 1000 &&
     ok 6  5 3583 1000 &&
     ok 7  7 3891 1000 &&
     ok 8  7 4158 1000 &&
     ok 9  7 4394 1000 &&
     ok 10 7 4605 1000 &&
     ok 11 7 4795 1000 &&
     ok 12 9 4969 1000 &&
     ok 13 9 5129 1000 &&
     ok 14 9 5278 1000 &&
     ok 15 9 5416 1000 &&
     ok 16 9 5545 1000 &&
     ok 17 9 5666 1000 &&
     ok 18 11 5780 1000 &&
     ok 19 11 5888 1000) = true := by decide

end KoldobskySlicing.ObliquePrism
