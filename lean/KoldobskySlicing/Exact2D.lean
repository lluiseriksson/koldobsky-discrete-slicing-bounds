/-
  Exact2D.lean
  Algebraic and arithmetic inequalities underlying Theorem 1 (exact 2D discrete
  slicing constant d_2 = 3/2 and GL_2(Z)-uniqueness of [-1, 1]^2).
  Pure Init Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide, zero grind).
-/

namespace KoldobskySlicing.Exact2D

private theorem mul_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hm
    exact hm

private theorem pos_of_mul_pos_left {a b : Int} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  if h : 0 < b then
    exact h
  else
    have hnp : a * b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega

private theorem nonneg_of_mul_nonneg_left {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  if h : 0 ≤ b then
    exact h
  else
    have hneg : a * b < 0 := Int.mul_neg_of_pos_of_neg ha (by omega)
    omega

private theorem lt_of_sq_lt {a b : Int} (hb : 0 ≤ b) (hsq : a * a < b * b) : a < b := by
  if h : a < b then
    exact h
  else
    have hm : b * b ≤ a * a := Int.mul_le_mul (by omega) (by omega) hb (by omega)
    omega

/-- Helper: expand (a*u + b)*(c*u + d) in canonical form (a*c)*(u*u) + (a*d + b*c)*u + b*d. -/
private theorem lin_mul_lin (a b c d u : Int) :
    (a * u + b) * (c * u + d) = (a * c) * (u * u) + (a * d + b * c) * u + b * d := by
  have h1 : (a * u) * (c * u) = (a * c) * (u * u) := by
    rw [Int.mul_assoc a u (c * u), Int.mul_left_comm u c u, ← Int.mul_assoc a c (u * u)]
  have h2 : (a * u) * d = (a * d) * u := by
    rw [Int.mul_assoc a u d, Int.mul_comm u d, ← Int.mul_assoc a d u]
  have h3 : b * (c * u) = (b * c) * u := by
    rw [← Int.mul_assoc b c u]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, h1, h2, h3]
  rw [Int.add_mul]
  omega

/-- Helper: expand (A*(u*u) + B*u + C)*(c*u + d) in canonical cubic form. -/
private theorem quad_mul_lin (A B C c d u : Int) :
    (A * (u * u) + B * u + C) * (c * u + d) =
    (A * c) * (u * u * u) + (A * d + B * c) * (u * u) + (B * d + C * c) * u + C * d := by
  have h1 : (A * (u * u)) * (c * u) = (A * c) * (u * u * u) := by
    rw [Int.mul_assoc A (u * u) (c * u), Int.mul_left_comm (u * u) c u, ← Int.mul_assoc A c (u * u * u)]
  have h2 : (A * (u * u)) * d = (A * d) * (u * u) := by
    rw [Int.mul_assoc A (u * u) d, Int.mul_comm (u * u) d, ← Int.mul_assoc A d (u * u)]
  have h3 : (B * u) * (c * u) = (B * c) * (u * u) := by
    rw [Int.mul_assoc B u (c * u), Int.mul_left_comm u c u, ← Int.mul_assoc B c (u * u)]
  have h4 : (B * u) * d = (B * d) * u := by
    rw [Int.mul_assoc B u d, Int.mul_comm u d, ← Int.mul_assoc B d u]
  have h5 : C * (c * u) = (C * c) * u := by
    rw [← Int.mul_assoc C c u]
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, h1, h2, h3, h4, h5]
  rw [Int.add_mul (A * d) (B * c), Int.add_mul (B * d) (C * c)]
  omega

/-- Case k = 1, L_0 = 2j (even), L_1 = 0: strict positivity for all j >= 1. -/
theorem k1_even_left (j : Int) (hj : 1 ≤ j) :
    4 * (2 * j + 3) * (2 * j + 3) < 9 * (2 * j + 1) * (2 * j + 1) * (2 * j) := by
  let u := j - 1
  have hu : j = u + 1 := by omega
  have hu0 : 0 ≤ u := by omega
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu0 hu0
  have hu3 : 0 ≤ u * u * u := Int.mul_nonneg hu2 hu0
  rw [hu]
  have s1 : 2 * (u + 1) + 1 = 2 * u + 3 := by omega
  have s2 : 2 * (u + 1) + 3 = 2 * u + 5 := by omega
  have s3 : 2 * (u + 1) = 2 * u + 2 := by omega
  rw [s1, s2, s3]
  have p1 : (2 * u + 3) * (2 * u + 3) = 4 * (u * u) + 12 * u + 9 := by
    have := lin_mul_lin 2 3 2 3 u; omega
  have p2 : (4 * (u * u) + 12 * u + 9) * (2 * u + 2) =
      8 * (u * u * u) + 32 * (u * u) + 42 * u + 18 := by
    have := quad_mul_lin 4 12 9 2 2 u; omega
  have p3 : (2 * u + 5) * (2 * u + 5) = 4 * (u * u) + 20 * u + 25 := by
    have := lin_mul_lin 2 5 2 5 u; omega
  have rhs_id : 9 * (2 * u + 3) * (2 * u + 3) * (2 * u + 2) =
      9 * ((4 * (u * u) + 12 * u + 9) * (2 * u + 2)) := by
    rw [Int.mul_assoc 9 (2 * u + 3) (2 * u + 3), p1, Int.mul_assoc]
  have lhs_id : 4 * (2 * u + 5) * (2 * u + 5) = 4 * (4 * (u * u) + 20 * u + 25) := by
    rw [Int.mul_assoc 4 (2 * u + 5) (2 * u + 5), p3]
  rw [rhs_id, lhs_id, p2]
  omega

/-- Case k = 1, L_0 = 2j (even), L_1 = 2j: exact identity showing equality iff j = 1. -/
theorem k1_even_right_identity (j : Int) :
    9 * (2 * j + 1) * (2 * j + 1) * (4 * j) - 4 * (6 * j + 3) * (6 * j + 3) =
      36 * (j - 1) * ((2 * j + 1) * (2 * j + 1)) := by
  have h1 : 6 * j + 3 = 3 * (2 * j + 1) := by omega
  rw [h1]
  let P := (2 * j + 1) * (2 * j + 1)
  have e1 : 9 * (2 * j + 1) * (2 * j + 1) * (4 * j) = (36 * j) * P := by
    change 9 * (2 * j + 1) * (2 * j + 1) * (4 * j) = (36 * j) * ((2 * j + 1) * (2 * j + 1))
    rw [Int.mul_assoc 9 (2 * j + 1) (2 * j + 1), Int.mul_comm (9 * ((2 * j + 1) * (2 * j + 1))) (4 * j),
        ← Int.mul_assoc (4 * j) 9 ((2 * j + 1) * (2 * j + 1))]
    have c : (4 * j) * 9 = 36 * j := by omega
    rw [c]
  have e2 : 4 * (3 * (2 * j + 1)) * (3 * (2 * j + 1)) = 36 * P := by
    change 4 * (3 * (2 * j + 1)) * (3 * (2 * j + 1)) = 36 * ((2 * j + 1) * (2 * j + 1))
    have c1 : (3 * (2 * j + 1)) * (3 * (2 * j + 1)) = 9 * ((2 * j + 1) * (2 * j + 1)) := by
      rw [Int.mul_assoc 3 (2 * j + 1) (3 * (2 * j + 1)),
          Int.mul_left_comm (2 * j + 1) 3 (2 * j + 1), ← Int.mul_assoc 3 3]
      rfl
    rw [Int.mul_assoc 4 (3 * (2 * j + 1)) (3 * (2 * j + 1)), c1, ← Int.mul_assoc 4 9]
    rfl
  change 9 * (2 * j + 1) * (2 * j + 1) * (4 * j) - 4 * (3 * (2 * j + 1)) * (3 * (2 * j + 1)) =
    36 * (j - 1) * P
  rw [e1, e2, Int.mul_sub, Int.sub_mul]
  have c2 : (36 * 1) * P = 36 * P := by omega
  rw [c2]

theorem k1_even_right (j : Int) (hj : 1 ≤ j) :
    4 * (6 * j + 3) * (6 * j + 3) ≤ 9 * (2 * j + 1) * (2 * j + 1) * (4 * j) := by
  have hid := k1_even_right_identity j
  have h1 : 0 ≤ 36 * (j - 1) := by omega
  have h2 : 0 ≤ (2 * j + 1) * (2 * j + 1) := mul_sq_nonneg (2 * j + 1)
  have h3 : 0 ≤ 36 * (j - 1) * ((2 * j + 1) * (2 * j + 1)) := Int.mul_nonneg h1 h2
  omega

theorem k1_even_right_strict (j : Int) (hj : 2 ≤ j) :
    4 * (6 * j + 3) * (6 * j + 3) < 9 * (2 * j + 1) * (2 * j + 1) * (4 * j) := by
  have hid := k1_even_right_identity j
  have h1 : 0 < 36 * (j - 1) := by omega
  have h2 : 0 < (2 * j + 1) * (2 * j + 1) := Int.mul_pos (by omega) (by omega)
  have h3 : 0 < 36 * (j - 1) * ((2 * j + 1) * (2 * j + 1)) := Int.mul_pos h1 h2
  omega

/-- Case k = 1, L_0 = 2j + 1 (odd), L_1 = 0: strict positivity for all j >= 1. -/
theorem k1_odd_left (j : Int) (hj : 1 ≤ j) :
    4 * (2 * j + 3) * (2 * j + 3) < 9 * (2 * j + 1) * (2 * j + 1) * (2 * j + 1) := by
  let u := j - 1
  have hu : j = u + 1 := by omega
  have hu0 : 0 ≤ u := by omega
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu0 hu0
  have hu3 : 0 ≤ u * u * u := Int.mul_nonneg hu2 hu0
  rw [hu]
  have s1 : 2 * (u + 1) + 1 = 2 * u + 3 := by omega
  have s2 : 2 * (u + 1) + 3 = 2 * u + 5 := by omega
  rw [s1, s2]
  have p1 : (2 * u + 3) * (2 * u + 3) = 4 * (u * u) + 12 * u + 9 := by
    have := lin_mul_lin 2 3 2 3 u; omega
  have p2 : (4 * (u * u) + 12 * u + 9) * (2 * u + 3) =
      8 * (u * u * u) + 36 * (u * u) + 54 * u + 27 := by
    have := quad_mul_lin 4 12 9 2 3 u; omega
  have p3 : (2 * u + 5) * (2 * u + 5) = 4 * (u * u) + 20 * u + 25 := by
    have := lin_mul_lin 2 5 2 5 u; omega
  have rhs_id : 9 * (2 * u + 3) * (2 * u + 3) * (2 * u + 3) =
      9 * ((4 * (u * u) + 12 * u + 9) * (2 * u + 3)) := by
    rw [Int.mul_assoc 9 (2 * u + 3) (2 * u + 3), p1, Int.mul_assoc]
  have lhs_id : 4 * (2 * u + 5) * (2 * u + 5) = 4 * (4 * (u * u) + 20 * u + 25) := by
    rw [Int.mul_assoc 4 (2 * u + 5) (2 * u + 5), p3]
  rw [rhs_id, lhs_id, p2]
  omega

/-- Case k = 1, L_0 = 2j + 1 (odd), L_1 = 2j + 1: strict positivity for all j >= 1. -/
theorem k1_odd_right (j : Int) (hj : 1 ≤ j) :
    4 * (6 * j + 5) * (6 * j + 5) < 9 * (2 * j + 1) * (2 * j + 1) * (4 * j + 2) := by
  let u := j - 1
  have hu : j = u + 1 := by omega
  have hu0 : 0 ≤ u := by omega
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu0 hu0
  have hu3 : 0 ≤ u * u * u := Int.mul_nonneg hu2 hu0
  rw [hu]
  have s1 : 2 * (u + 1) + 1 = 2 * u + 3 := by omega
  have s2 : 6 * (u + 1) + 5 = 6 * u + 11 := by omega
  have s3 : 4 * (u + 1) + 2 = 4 * u + 6 := by omega
  rw [s1, s2, s3]
  have p1 : (2 * u + 3) * (2 * u + 3) = 4 * (u * u) + 12 * u + 9 := by
    have := lin_mul_lin 2 3 2 3 u; omega
  have p2 : (4 * (u * u) + 12 * u + 9) * (4 * u + 6) =
      16 * (u * u * u) + 72 * (u * u) + 108 * u + 54 := by
    have := quad_mul_lin 4 12 9 4 6 u; omega
  have p3 : (6 * u + 11) * (6 * u + 11) = 36 * (u * u) + 132 * u + 121 := by
    have := lin_mul_lin 6 11 6 11 u; omega
  have rhs_id : 9 * (2 * u + 3) * (2 * u + 3) * (4 * u + 6) =
      9 * ((4 * (u * u) + 12 * u + 9) * (4 * u + 6)) := by
    rw [Int.mul_assoc 9 (2 * u + 3) (2 * u + 3), p1, Int.mul_assoc]
  have lhs_id : 4 * (6 * u + 11) * (6 * u + 11) = 4 * (36 * (u * u) + 132 * u + 121) := by
    rw [Int.mul_assoc 4 (6 * u + 11) (6 * u + 11), p3]
  rw [rhs_id, lhs_id, p2]
  omega

private theorem poly_convex_id (a b L0 L1 : Int) :
    L0 * (b * (L0 + L1) - 4 * ((a + 2 * L1) * (a + 2 * L1))) =
    (L0 - L1) * (b * L0 - 4 * (a * a)) +
    L1 * (b * (2 * L0) - 4 * ((a + 2 * L0) * (a + 2 * L0))) +
    16 * L0 * L1 * (L0 - L1) := by
  have sq1 : (a + 2 * L1) * (a + 2 * L1) = a * a + 4 * (a * L1) + 4 * (L1 * L1) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : a * (2 * L1) = 2 * (a * L1) := by rw [Int.mul_left_comm]
    have t2 : (2 * L1) * a = 2 * (a * L1) := by rw [Int.mul_assoc, Int.mul_comm L1 a]
    have t3 : (2 * L1) * (2 * L1) = 4 * (L1 * L1) := by
      rw [Int.mul_assoc 2 L1 (2 * L1), Int.mul_left_comm L1 2 L1, ← Int.mul_assoc 2 2]; rfl
    omega
  have sq0 : (a + 2 * L0) * (a + 2 * L0) = a * a + 4 * (a * L0) + 4 * (L0 * L0) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : a * (2 * L0) = 2 * (a * L0) := by rw [Int.mul_left_comm]
    have t2 : (2 * L0) * a = 2 * (a * L0) := by rw [Int.mul_assoc, Int.mul_comm L0 a]
    have t3 : (2 * L0) * (2 * L0) = 4 * (L0 * L0) := by
      rw [Int.mul_assoc 2 L0 (2 * L0), Int.mul_left_comm L0 2 L0, ← Int.mul_assoc 2 2]; rfl
    omega
  rw [sq1, sq0]
  have eL : L0 * (b * (L0 + L1) - 4 * (a * a + 4 * (a * L1) + 4 * (L1 * L1))) =
      L0 * (b * L0) + L0 * (b * L1) - 4 * (L0 * (a * a)) - 16 * (L0 * (a * L1)) - 16 * (L0 * (L1 * L1)) := by
    simp only [Int.mul_add, Int.mul_sub]
    have c1 : L0 * (4 * (a * a)) = 4 * (L0 * (a * a)) := by rw [Int.mul_left_comm]
    have c2 : L0 * (4 * (4 * (a * L1))) = 16 * (L0 * (a * L1)) := by
      rw [← Int.mul_assoc 4 4 (a * L1), Int.mul_left_comm]; rfl
    have c3 : L0 * (4 * (4 * (L1 * L1))) = 16 * (L0 * (L1 * L1)) := by
      rw [← Int.mul_assoc 4 4 (L1 * L1), Int.mul_left_comm]; rfl
    rw [c1, c2, c3]
    omega
  have eR1 : (L0 - L1) * (b * L0 - 4 * (a * a)) =
      L0 * (b * L0) - 4 * (L0 * (a * a)) - L1 * (b * L0) + 4 * (L1 * (a * a)) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have c1 : L0 * (4 * (a * a)) = 4 * (L0 * (a * a)) := by rw [Int.mul_left_comm]
    have c2 : L1 * (4 * (a * a)) = 4 * (L1 * (a * a)) := by rw [Int.mul_left_comm]
    omega
  have eR2 : L1 * (b * (2 * L0) - 4 * (a * a + 4 * (a * L0) + 4 * (L0 * L0))) =
      2 * (L1 * (b * L0)) - 4 * (L1 * (a * a)) - 16 * (L1 * (a * L0)) - 16 * (L1 * (L0 * L0)) := by
    simp only [Int.mul_add, Int.mul_sub]
    have c0 : L1 * (b * (2 * L0)) = 2 * (L1 * (b * L0)) := by
      rw [Int.mul_left_comm b 2 L0, Int.mul_left_comm L1 2 (b * L0)]
    have c1 : L1 * (4 * (a * a)) = 4 * (L1 * (a * a)) := by rw [Int.mul_left_comm]
    have c2 : L1 * (4 * (4 * (a * L0))) = 16 * (L1 * (a * L0)) := by
      rw [← Int.mul_assoc 4 4 (a * L0), Int.mul_left_comm]; rfl
    have c3 : L1 * (4 * (4 * (L0 * L0))) = 16 * (L1 * (L0 * L0)) := by
      rw [← Int.mul_assoc 4 4 (L0 * L0), Int.mul_left_comm]; rfl
    rw [c0, c1, c2, c3]
    omega
  have eR3 : 16 * L0 * L1 * (L0 - L1) = 16 * (L1 * (L0 * L0)) - 16 * (L0 * (L1 * L1)) := by
    rw [Int.mul_sub]
    have c1 : 16 * L0 * L1 * L0 = 16 * (L1 * (L0 * L0)) := by
      rw [Int.mul_assoc 16 L0 L1, Int.mul_assoc 16 (L0 * L1) L0, Int.mul_comm L0 L1, Int.mul_assoc L1 L0 L0]
    have c2 : 16 * L0 * L1 * L1 = 16 * (L0 * (L1 * L1)) := by
      rw [Int.mul_assoc 16 L0 L1, Int.mul_assoc 16 (L0 * L1) L1, Int.mul_assoc L0 L1 L1]
    rw [c1, c2]
  have sym1 : L0 * (b * L1) = L1 * (b * L0) := by
    rw [← Int.mul_assoc L0 b L1, Int.mul_comm L0 b, Int.mul_assoc b L0 L1, Int.mul_comm L0 L1,
        ← Int.mul_assoc b L1 L0, Int.mul_comm b L1, Int.mul_assoc L1 b L0]
  have sym2 : L0 * (a * L1) = L1 * (a * L0) := by
    rw [← Int.mul_assoc L0 a L1, Int.mul_comm L0 a, Int.mul_assoc a L0 L1, Int.mul_comm L0 L1,
        ← Int.mul_assoc a L1 L0, Int.mul_comm a L1, Int.mul_assoc L1 a L0]
  rw [eL, eR1, eR2, eR3, sym1, sym2]
  omega

/-- Convexity of the k = 1 quadratic difference in L_1. -/
theorem k1_quadratic_convex_le (a b L0 L1 : Int) (h0 : 0 ≤ L1) (h1 : L1 ≤ L0)
    (hL0 : 0 < L0)
    (he0 : 4 * (a * a) ≤ b * L0)
    (he1 : 4 * ((a + 2 * L0) * (a + 2 * L0)) ≤ b * (2 * L0)) :
    4 * ((a + 2 * L1) * (a + 2 * L1)) ≤ b * (L0 + L1) := by
  have hid := poly_convex_id a b L0 L1
  have t1 : 0 ≤ (L0 - L1) * (b * L0 - 4 * (a * a)) := Int.mul_nonneg (by omega) (by omega)
  have t2 : 0 ≤ L1 * (b * (2 * L0) - 4 * ((a + 2 * L0) * (a + 2 * L0))) := Int.mul_nonneg h0 (by omega)
  have t3 : 0 ≤ 16 * L0 * L1 * (L0 - L1) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) h0) (by omega)
  have hprod : 0 ≤ L0 * (b * (L0 + L1) - 4 * ((a + 2 * L1) * (a + 2 * L1))) := by omega
  have hnn := nonneg_of_mul_nonneg_left hL0 hprod
  omega

/-- Strict version of k1_quadratic_convex_le when L_1 < L_0 and the left endpoint is strict. -/
theorem k1_quadratic_convex_lt_of_left (a b L0 L1 : Int) (h0 : 0 ≤ L1) (h1 : L1 < L0)
    (he0 : 4 * (a * a) < b * L0)
    (he1 : 4 * ((a + 2 * L0) * (a + 2 * L0)) ≤ b * (2 * L0)) :
    4 * ((a + 2 * L1) * (a + 2 * L1)) < b * (L0 + L1) := by
  have hL0 : 0 < L0 := by omega
  have hid := poly_convex_id a b L0 L1
  have t1 : 0 < (L0 - L1) * (b * L0 - 4 * (a * a)) := Int.mul_pos (by omega) (by omega)
  have t2 : 0 ≤ L1 * (b * (2 * L0) - 4 * ((a + 2 * L0) * (a + 2 * L0))) := Int.mul_nonneg h0 (by omega)
  have t3 : 0 ≤ 16 * L0 * L1 * (L0 - L1) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) h0) (by omega)
  have hprod : 0 < L0 * (b * (L0 + L1) - 4 * ((a + 2 * L1) * (a + 2 * L1))) := by omega
  have hpos := pos_of_mul_pos_left hL0 hprod
  omega

/-- Complete k = 1 theorem for all j >= 1, L_0 = 2j, 0 <= L_1 <= 2j. -/
theorem k1_even_all (j L1 : Int) (hj : 1 ≤ j) (h0 : 0 ≤ L1) (h1 : L1 ≤ 2 * j) :
    4 * ((2 * j + 3 + 2 * L1) * (2 * j + 3 + 2 * L1)) ≤
      9 * (2 * j + 1) * (2 * j + 1) * (2 * j + L1) := by
  have hl := Int.le_of_lt (k1_even_left j hj)
  have hr := k1_even_right j hj
  have h1r : 2 * j + 3 + 2 * (2 * j) = 6 * j + 3 := by omega
  have h2r : 2 * (2 * j) = 4 * j := by omega
  exact k1_quadratic_convex_le (2 * j + 3) (9 * (2 * j + 1) * (2 * j + 1)) (2 * j) L1 h0 h1
    (by omega)
    (by rw [← Int.mul_assoc]; exact hl)
    (by rw [h1r, h2r, ← Int.mul_assoc]; exact hr)

/-- Strict inequality for k = 1, L_0 = 2j whenever (j, L_1) != (1, 2). -/
theorem k1_even_strict_unless_eq (j L1 : Int) (hj : 1 ≤ j) (h0 : 0 ≤ L1) (h1 : L1 ≤ 2 * j)
    (hne : j ≠ 1 ∨ L1 ≠ 2) :
    4 * ((2 * j + 3 + 2 * L1) * (2 * j + 3 + 2 * L1)) <
      9 * (2 * j + 1) * (2 * j + 1) * (2 * j + L1) := by
  if hlt : L1 < 2 * j then
    have hl := k1_even_left j hj
    have hr := k1_even_right j hj
    have h1r : 2 * j + 3 + 2 * (2 * j) = 6 * j + 3 := by omega
    have h2r : 2 * (2 * j) = 4 * j := by omega
    exact k1_quadratic_convex_lt_of_left (2 * j + 3) (9 * (2 * j + 1) * (2 * j + 1)) (2 * j) L1
      h0 hlt
      (by rw [← Int.mul_assoc]; exact hl)
      (by rw [h1r, h2r, ← Int.mul_assoc]; exact hr)
  else
    have hL1 : L1 = 2 * j := by omega
    have hj2 : 2 ≤ j := by omega
    rw [hL1]
    have h1r : 2 * j + 3 + 2 * (2 * j) = 6 * j + 3 := by omega
    have h2r : 2 * j + 2 * j = 4 * j := by omega
    rw [h1r, h2r, ← Int.mul_assoc]
    exact k1_even_right_strict j hj2

/-- Complete k = 1 theorem for all j >= 1, L_0 = 2j + 1, 0 <= L_1 <= 2j + 1 (always strict). -/
theorem k1_odd_all (j L1 : Int) (hj : 1 ≤ j) (h0 : 0 ≤ L1) (h1 : L1 ≤ 2 * j + 1) :
    4 * ((2 * j + 3 + 2 * L1) * (2 * j + 3 + 2 * L1)) <
      9 * (2 * j + 1) * (2 * j + 1) * (2 * j + 1 + L1) := by
  if hlt : L1 < 2 * j + 1 then
    have hl := k1_odd_left j hj
    have hr := Int.le_of_lt (k1_odd_right j hj)
    have h1r : 2 * j + 3 + 2 * (2 * j + 1) = 6 * j + 5 := by omega
    have h2r : 2 * (2 * j + 1) = 4 * j + 2 := by omega
    exact k1_quadratic_convex_lt_of_left (2 * j + 3) (9 * (2 * j + 1) * (2 * j + 1)) (2 * j + 1) L1
      h0 hlt
      (by rw [← Int.mul_assoc]; exact hl)
      (by rw [h1r, h2r, ← Int.mul_assoc]; exact hr)
  else
    have hL1 : L1 = 2 * j + 1 := by omega
    rw [hL1]
    have h1r : 2 * j + 3 + 2 * (2 * j + 1) = 6 * j + 5 := by omega
    have h2r : 2 * j + 1 + (2 * j + 1) = 4 * j + 2 := by omega
    rw [h1r, h2r, ← Int.mul_assoc]
    exact k1_odd_right j hj

/-- Case k = 1, L_0 = 1, L_1 = 1 (A = 2, G = 5, M >= 3). -/
theorem k1_L0_eq_1 : 4 * (5 : Nat) ^ 2 < 9 * 3 ^ 2 * 2 := by decide

/-- Case k = 2, right endpoint A < 8*(m+1): polynomial positivity for all m >= 2. -/
theorem k2_right_endpoint (m : Int) (hm : 2 ≤ m) :
    (40 * m + 60) * (40 * m + 60) < 288 * (2 * m + 1) * (2 * m + 1) * (m + 1) := by
  let u := m - 2
  have hu : m = u + 2 := by omega
  have hu0 : 0 ≤ u := by omega
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu0 hu0
  have hu3 : 0 ≤ u * u * u := Int.mul_nonneg hu2 hu0
  rw [hu]
  have s1 : 2 * (u + 2) + 1 = 2 * u + 5 := by omega
  have s2 : u + 2 + 1 = 1 * u + 3 := by omega
  have s3 : 40 * (u + 2) + 60 = 40 * u + 140 := by omega
  rw [s1, s2, s3]
  have p1 : (2 * u + 5) * (2 * u + 5) = 4 * (u * u) + 20 * u + 25 := by
    have := lin_mul_lin 2 5 2 5 u; omega
  have p2 : (4 * (u * u) + 20 * u + 25) * (1 * u + 3) =
      4 * (u * u * u) + 32 * (u * u) + 85 * u + 75 := by
    have := quad_mul_lin 4 20 25 1 3 u; omega
  have p3 : (40 * u + 140) * (40 * u + 140) = 1600 * (u * u) + 11200 * u + 19600 := by
    have := lin_mul_lin 40 140 40 140 u; omega
  have rhs_id : 288 * (2 * u + 5) * (2 * u + 5) * (1 * u + 3) =
      288 * ((4 * (u * u) + 20 * u + 25) * (1 * u + 3)) := by
    rw [Int.mul_assoc 288 (2 * u + 5) (2 * u + 5), p1, Int.mul_assoc]
  rw [rhs_id, p2, p3]
  omega

/-- Case k >= 2, left endpoint A = 2*k^2, for all m >= 3 (using 2*k^2 < 4*(m+1)^2). -/
theorem kge2_left_endpoint (m k : Int) (hm : 3 ≤ m) (hk : 2 ≤ k)
    (hbound : 2 * (k * k) < 4 * ((m + 1) * (m + 1))) :
    2 * ((2 * k + 1) * (k + 1)) * ((2 * k + 1) * (k + 1)) <
      9 * (k * k) * ((2 * m + 1) * (2 * m + 1)) := by
  have h1 : 2 * ((2 * k + 1) * (k + 1)) ≤ k * (4 * k + 7) := by
    have p1 : (2 * k + 1) * (1 * k + 1) = 2 * (k * k) + 3 * k + 1 := by
      have := lin_mul_lin 2 1 1 1 k; omega
    have p2 : k * (4 * k + 7) = 4 * (k * k) + 7 * k := by
      rw [Int.mul_add, Int.mul_left_comm k 4 k]; omega
    have s : k + 1 = 1 * k + 1 := by omega
    rw [s, p1, p2]
    omega
  have h50 : (49 : Int) ≤ 2 * ((2 * m - 1) * (2 * m - 1)) := by
    have h5 : 5 ≤ 2 * m - 1 := by omega
    have hsq : 25 ≤ (2 * m - 1) * (2 * m - 1) := Int.mul_le_mul h5 h5 (by omega) (by omega)
    omega
  have hA2 : (4 * k) * (4 * k) < 2 * ((4 * (m + 1)) * (4 * (m + 1))) := by
    have p1 : (4 * k) * (4 * k) = 16 * (k * k) := by
      rw [Int.mul_assoc 4 k (4 * k), Int.mul_left_comm k 4 k, ← Int.mul_assoc 4 4]; rfl
    have p2 : (4 * (m + 1)) * (4 * (m + 1)) = 16 * ((m + 1) * (m + 1)) := by
      rw [Int.mul_assoc 4 (m + 1) (4 * (m + 1)), Int.mul_left_comm (m + 1) 4 (m + 1), ← Int.mul_assoc 4 4]; rfl
    rw [p1, p2]
    omega
  have hAB2 : (4 * k * 7) * (4 * k * 7) <
      (2 * (4 * (m + 1)) * (2 * m - 1)) * (2 * (4 * (m + 1)) * (2 * m - 1)) := by
    have hnnX : 0 ≤ 2 * ((4 * (m + 1)) * (4 * (m + 1))) :=
      Int.mul_nonneg (by omega) (mul_sq_nonneg (4 * (m + 1)))
    have hmul : ((4 * k) * (4 * k)) * 49 <
        (2 * ((4 * (m + 1)) * (4 * (m + 1)))) * (2 * ((2 * m - 1) * (2 * m - 1))) :=
      Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right hA2 (by omega))
        (Int.mul_le_mul_of_nonneg_left h50 hnnX)
    have lhs_id : (4 * k * 7) * (4 * k * 7) = ((4 * k) * (4 * k)) * 49 := by
      let A := 4 * k
      change (A * 7) * (A * 7) = (A * A) * 49
      rw [Int.mul_assoc A 7 (A * 7), Int.mul_left_comm 7 A 7, ← Int.mul_assoc A A (7 * 7)]
      rfl
    have rhs_id : (2 * (4 * (m + 1)) * (2 * m - 1)) * (2 * (4 * (m + 1)) * (2 * m - 1)) =
        (2 * ((4 * (m + 1)) * (4 * (m + 1)))) * (2 * ((2 * m - 1) * (2 * m - 1))) := by
      let X := 4 * (m + 1)
      let Y := 2 * m - 1
      change (2 * X * Y) * (2 * X * Y) = (2 * (X * X)) * (2 * (Y * Y))
      have r1 : (2 * X * Y) * (2 * X * Y) = (4 * (X * X)) * (Y * Y) := by
        rw [Int.mul_assoc (2 * X) Y (2 * X * Y), Int.mul_left_comm Y (2 * X) Y, ← Int.mul_assoc (2 * X) (2 * X) (Y * Y)]
        have c : (2 * X) * (2 * X) = 4 * (X * X) := by
          rw [Int.mul_assoc 2 X (2 * X), Int.mul_left_comm X 2 X, ← Int.mul_assoc 2 2]; rfl
        rw [c]
      have r2 : (2 * (X * X)) * (2 * (Y * Y)) = (4 * (X * X)) * (Y * Y) := by
        rw [Int.mul_assoc 2 (X * X) (2 * (Y * Y)), Int.mul_left_comm (X * X) 2 (Y * Y),
            ← Int.mul_assoc 2 2 ((X * X) * (Y * Y)), ← Int.mul_assoc (2 * 2) (X * X) (Y * Y)]
        rfl
      rw [r1, r2]
    rw [lhs_id, rhs_id]
    exact hmul
  have hAB : 4 * k * 7 < 2 * (4 * (m + 1)) * (2 * m - 1) :=
    lt_of_sq_lt (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) hAB2
  have hsum : (4 * k + 7) * (4 * k + 7) < 2 * ((6 * m + 3) * (6 * m + 3)) := by
    have pL : (4 * k + 7) * (4 * k + 7) = (4 * k) * (4 * k) + 2 * (4 * k * 7) + 49 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have c : 7 * (4 * k) = 4 * k * 7 := Int.mul_comm 7 (4 * k)
      omega
    have pR : 2 * ((6 * m + 3) * (6 * m + 3)) =
        2 * ((4 * (m + 1)) * (4 * (m + 1))) + 2 * (2 * (4 * (m + 1)) * (2 * m - 1)) +
        2 * ((2 * m - 1) * (2 * m - 1)) := by
      have s : 6 * m + 3 = 4 * (m + 1) + (2 * m - 1) := by omega
      let X := 4 * (m + 1)
      let Y := 2 * m - 1
      rw [s]
      change 2 * ((X + Y) * (X + Y)) = 2 * (X * X) + 2 * (2 * X * Y) + 2 * (Y * Y)
      simp only [Int.add_mul, Int.mul_add]
      have c1 : Y * X = X * Y := Int.mul_comm Y X
      have c2 : 2 * X * Y = 2 * (X * Y) := Int.mul_assoc 2 X Y
      omega
    omega
  have hsq1 : (2 * ((2 * k + 1) * (k + 1))) * (2 * ((2 * k + 1) * (k + 1))) ≤
      (k * (4 * k + 7)) * (k * (4 * k + 7)) :=
    Int.mul_le_mul h1 h1 (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
      (Int.mul_nonneg (by omega) (by omega))
  have hk2pos : 0 < k * k := Int.mul_pos (by omega) (by omega)
  have hstep2 : (k * k) * ((4 * k + 7) * (4 * k + 7)) <
      (k * k) * (2 * ((6 * m + 3) * (6 * m + 3))) :=
    Int.mul_lt_mul_of_pos_left hsum hk2pos
  have eL : (2 * ((2 * k + 1) * (k + 1))) * (2 * ((2 * k + 1) * (k + 1))) =
      4 * (((2 * k + 1) * (k + 1)) * ((2 * k + 1) * (k + 1))) := by
    let P := (2 * k + 1) * (k + 1)
    change (2 * P) * (2 * P) = 4 * (P * P)
    rw [Int.mul_assoc 2 P (2 * P), Int.mul_left_comm P 2 P, ← Int.mul_assoc 2 2]; rfl
  have eM : (k * (4 * k + 7)) * (k * (4 * k + 7)) = (k * k) * ((4 * k + 7) * (4 * k + 7)) := by
    let Q := 4 * k + 7
    change (k * Q) * (k * Q) = (k * k) * (Q * Q)
    rw [Int.mul_assoc k Q (k * Q), Int.mul_left_comm Q k Q, ← Int.mul_assoc k k (Q * Q)]
  have eR : (k * k) * (2 * ((6 * m + 3) * (6 * m + 3))) =
      18 * ((k * k) * ((2 * m + 1) * (2 * m + 1))) := by
    have s : 6 * m + 3 = 3 * (2 * m + 1) := by omega
    rw [s]
    have t1 : (3 * (2 * m + 1)) * (3 * (2 * m + 1)) = 9 * ((2 * m + 1) * (2 * m + 1)) := by
      rw [Int.mul_assoc 3 (2 * m + 1) (3 * (2 * m + 1)), Int.mul_left_comm (2 * m + 1) 3 (2 * m + 1),
          ← Int.mul_assoc 3 3]; rfl
    rw [t1, ← Int.mul_assoc 2 9, Int.mul_left_comm (k * k) (2 * 9)]
    rfl
  have eL2 : 2 * ((2 * k + 1) * (k + 1)) * ((2 * k + 1) * (k + 1)) =
      2 * (((2 * k + 1) * (k + 1)) * ((2 * k + 1) * (k + 1))) := Int.mul_assoc 2 _ _
  have eR2 : 9 * (k * k) * ((2 * m + 1) * (2 * m + 1)) =
      9 * ((k * k) * ((2 * m + 1) * (2 * m + 1))) := Int.mul_assoc 9 _ _
  rw [eL2, eR2]
  omega

/-- Case k >= 3, right endpoint A <= 4*(m+1)^2, for all m >= 4. -/
theorem kge3_right_endpoint (m k : Int) (hm : 4 ≤ m) (hk : 3 ≤ k)
    (hbound : 2 * (k * k) < 4 * ((m + 1) * (m + 1))) :
    (2 * k + 1) * (4 * ((m + 1) * (m + 1)) + 2 * k) < 6 * k * (2 * m + 1) * (m + 1) := by
  have h2k_sq : (2 * k) * (2 * k) < (3 * (m + 1)) * (3 * (m + 1)) := by
    have p1 : (2 * k) * (2 * k) = 4 * (k * k) := by
      rw [Int.mul_assoc 2 k (2 * k), Int.mul_left_comm k 2 k, ← Int.mul_assoc 2 2]; rfl
    have p2 : (3 * (m + 1)) * (3 * (m + 1)) = 9 * ((m + 1) * (m + 1)) := by
      rw [Int.mul_assoc 3 (m + 1) (3 * (m + 1)), Int.mul_left_comm (m + 1) 3 (m + 1), ← Int.mul_assoc 3 3]; rfl
    have hpos : 0 < (m + 1) * (m + 1) := Int.mul_pos (by omega) (by omega)
    omega
  have h2k : 2 * k < 3 * (m + 1) := lt_of_sq_lt (by omega) h2k_sq
  have h4k : 4 * k + 2 ≤ 6 * (m + 1) := by omega
  have hbr : (m + 1) * (4 * m - 8) ≤
      6 * (2 * m + 1) * (m + 1) - 8 * ((m + 1) * (m + 1)) - (4 * k + 2) := by
    have hd : 6 * (2 * m + 1) * (m + 1) - 8 * ((m + 1) * (m + 1)) - (m + 1) * (4 * m - 8) =
        6 * (m + 1) := by
      have c1 : 6 * (2 * m + 1) * (m + 1) = (12 * m + 6) * (m + 1) := by
        have t : 6 * (2 * m + 1) = 12 * m + 6 := by omega
        rw [t]
      have c2 : 8 * ((m + 1) * (m + 1)) = (8 * m + 8) * (m + 1) := by
        rw [← Int.mul_assoc 8 (m + 1) (m + 1)]
        have t : 8 * (m + 1) = 8 * m + 8 := by omega
        rw [t]
      have c3 : (m + 1) * (4 * m - 8) = (4 * m - 8) * (m + 1) := Int.mul_comm (m + 1) (4 * m - 8)
      rw [c1, c2, c3, ← Int.sub_mul, ← Int.sub_mul]
      have t : (12 * m + 6) - (8 * m + 8) - (4 * m - 8) = 6 := by omega
      rw [t]
    omega
  have hkbr : 3 * ((m + 1) * (4 * m - 8)) ≤
      k * (6 * (2 * m + 1) * (m + 1) - 8 * ((m + 1) * (m + 1)) - (4 * k + 2)) :=
    Int.mul_le_mul hk hbr (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hfin : 4 * ((m + 1) * (m + 1)) < 3 * ((m + 1) * (4 * m - 8)) := by
    have hd : 3 * ((m + 1) * (4 * m - 8)) - 4 * ((m + 1) * (m + 1)) = (m + 1) * (8 * m - 28) := by
      have c1 : 3 * ((m + 1) * (4 * m - 8)) = (m + 1) * (12 * m - 24) := by
        rw [Int.mul_left_comm 3 (m + 1) (4 * m - 8)]
        have t : 3 * (4 * m - 8) = 12 * m - 24 := by omega
        rw [t]
      have c2 : 4 * ((m + 1) * (m + 1)) = (m + 1) * (4 * m + 4) := by
        rw [Int.mul_left_comm 4 (m + 1) (m + 1)]
        have t : 4 * (m + 1) = 4 * m + 4 := by omega
        rw [t]
      rw [c1, c2, ← Int.mul_sub]
      have t : (12 * m - 24) - (4 * m + 4) = 8 * m - 28 := by omega
      rw [t]
    have hpos : 0 < (m + 1) * (8 * m - 28) := Int.mul_pos (by omega) (by omega)
    omega
  have hid :
      6 * k * (2 * m + 1) * (m + 1) - (2 * k + 1) * (4 * ((m + 1) * (m + 1)) + 2 * k) =
      k * (6 * (2 * m + 1) * (m + 1) - 8 * ((m + 1) * (m + 1)) - (4 * k + 2)) -
      4 * ((m + 1) * (m + 1)) := by
    let P := (m + 1) * (m + 1)
    let Q := 6 * (2 * m + 1) * (m + 1)
    have e1 : 6 * k * (2 * m + 1) * (m + 1) = k * Q := by
      change 6 * k * (2 * m + 1) * (m + 1) = k * (6 * (2 * m + 1) * (m + 1))
      rw [Int.mul_comm 6 k, Int.mul_assoc k 6 (2 * m + 1), Int.mul_assoc k (6 * (2 * m + 1)) (m + 1)]
    have e2 : (2 * k + 1) * (4 * P + 2 * k) = k * (8 * P + (4 * k + 2)) + 4 * P := by
      have c1 : (2 * k) * (4 * P) = k * (8 * P) := by
        rw [Int.mul_assoc 2 k (4 * P), Int.mul_left_comm 2 k (4 * P), ← Int.mul_assoc 2 4 P]; rfl
      have c2 : (2 * k) * (2 * k) = k * (4 * k) := by
        rw [Int.mul_assoc 2 k (2 * k), Int.mul_left_comm 2 k (2 * k), ← Int.mul_assoc 2 2 k]; rfl
      have c3 : 1 * (4 * P) = 4 * P := Int.one_mul (4 * P)
      have c4 : 1 * (2 * k) = k * 2 := by omega
      rw [Int.add_mul (2 * k) 1 (4 * P + 2 * k), Int.mul_add (2 * k) (4 * P) (2 * k),
          Int.mul_add 1 (4 * P) (2 * k), c1, c2, c3, c4,
          Int.mul_add k (8 * P) (4 * k + 2), Int.mul_add k (4 * k) 2]
      omega
    have e3 : k * (Q - 8 * P - (4 * k + 2)) = k * Q - k * (8 * P + (4 * k + 2)) := by
      rw [Int.mul_sub k (Q - 8 * P) (4 * k + 2), Int.mul_sub k Q (8 * P),
          Int.mul_add k (8 * P) (4 * k + 2)]
      omega
    change 6 * k * (2 * m + 1) * (m + 1) - (2 * k + 1) * (4 * P + 2 * k) =
      k * (Q - 8 * P - (4 * k + 2)) - 4 * P
    rw [e1, e2, e3]
    omega
  omega

/-- Finite table verification for m in {2, 3} where (m, k) is not in {(1,2), (2,3), (2,4)}. -/
theorem finite_mk_endpoints :
    (let chk (m k A : Nat) : Bool := (2*k+1)^2 * (A + 2*k)^2 < 9 * k^2 * (2*m+1)^2 * A
     chk 2 2 8 && chk 2 2 23 &&
     chk 3 2 8 && chk 3 2 31 &&
     chk 3 3 18 && chk 3 3 47 &&
     chk 3 4 32 && chk 3 4 63 &&
     chk 3 5 50 && chk 3 5 63) = true := by decide

/-- The 3 divisibility-reduced cases (m, k) in {(1, 2), (2, 3), (2, 4)}: exact integer checks. -/
theorem divisibility_cases_exact :
    (4 * 11^2 < 9 * 3^2 * 8) ∧
    (4 * 13^2 < 9 * 3^2 * 9) ∧
    (4 * (18 + 8)^2 < 9 * 5^2 * 18) ∧
    (4 * (35 + 8)^2 < 9 * 5^2 * 35) ∧
    (4 * 39^2 < 9 * 5^2 * 32) := by
  decide

end KoldobskySlicing.Exact2D
