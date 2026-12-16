/-
  ProjectionWidth.lean
  Formal algebraic core of Theorem 4 (Projection-Width Lemma):
  (1) Abstract triangle-inequality + half-rounding deduction: lam1 <= 2 * n_opt.
  (2) Exact integer half-rounding lemma.
  (3) Exact integer sharpness witness in EVERY dimension n >= 2.
  (4) Small-n large-width covering factor check ((2n-1)/(2n-3))^(n-1) <= 3.
  Pure Init Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide, zero grind).
-/

namespace KoldobskySlicing.ProjectionWidth

/-- Abstract algebraic core of the Projection-Width Lemma (Theorem 4(a)). -/
theorem projection_width_algebraic_core
    (lam1 n_opt nw r : Int)
    (hmin : lam1 ≤ nw)
    (htri : nw ≤ n_opt + r)
    (hround : 2 * r ≤ lam1) :
    lam1 ≤ 2 * n_opt := by
  omega

/-- Exact integer rounding existence: for any integers num and den > 0,
    there exists m in Z such that 2 * |num - m * den| <= den. -/
theorem integer_half_rounding (num den : Int) (hden : 0 < den) :
    ∃ m : Int, 2 * (num - m * den) ≤ den ∧ 2 * (m * den - num) ≤ den := by
  let q := num / den
  let rem := num % den
  have hdiv : den * q + rem = num := Int.mul_ediv_add_emod num den
  have hrem0 : 0 ≤ rem := Int.emod_nonneg num (by omega)
  have hrem1 : rem < den := Int.emod_lt_of_pos num hden
  if hle : 2 * rem ≤ den then
    refine ⟨q, ?_, ?_⟩
    · have : num - q * den = rem := by
        have hcomm : q * den = den * q := Int.mul_comm q den
        omega
      omega
    · have : q * den - num = -rem := by
        have hcomm : q * den = den * q := Int.mul_comm q den
        omega
      omega
  else
    refine ⟨q + 1, ?_, ?_⟩
    · have : num - (q + 1) * den = rem - den := by
        have hcomm : (q + 1) * den = den * q + den := by
          rw [Int.add_mul, Int.one_mul, Int.mul_comm]
        omega
      omega
    · have : (q + 1) * den - num = den - rem := by
        have hcomm : (q + 1) * den = den * q + den := by
          rw [Int.add_mul, Int.one_mul, Int.mul_comm]
        omega
      omega

/-- Exact sharpness witness in EVERY dimension n >= 2 (Theorem 4(a)):
    For K = {x in R^n : |x_n| <= 1, |2*x_1 + x_n| <= 1, |x_i| <= 1 (2 <= i <= n-1)},
    the scaled dual norm 2 * ||y||_{K^*} = |y_1| + |2*y_n - y_1| + 2 * rest >= 2
    for every nonzero (y_1, y_n, rest) in Z x Z x N. -/
theorem sharpness_witness_dual_norm (y1 yn : Int) (rest : Nat)
    (hnz : y1 ≠ 0 ∨ yn ≠ 0 ∨ rest ≠ 0) :
    2 ≤ y1.natAbs + (2 * yn - y1).natAbs + 2 * rest := by
  omega

/-- Exact attainment at y_0 = e_n and section width 1 on H_0 = e_n^perp. -/
theorem sharpness_witness_equality :
    ((0 : Int).natAbs + (2 * (1 : Int) - 0).natAbs + 2 * 0 = 2) ∧
    (2 * 1 = 2) := by
  decide

/-- Large-width covering factor bound ((2n-1)/(2n-3))^(n-1) <= 3 for n = 2..12. -/
theorem large_width_factor_small_n :
    (let chk (n : Nat) : Bool := (2 * n - 1) ^ (n - 1) ≤ 3 * (2 * n - 3) ^ (n - 1)
     chk 2 && chk 3 && chk 4 && chk 5 && chk 6 &&
     chk 7 && chk 8 && chk 9 && chk 10 && chk 11 && chk 12) = true := by
  decide

end KoldobskySlicing.ProjectionWidth
