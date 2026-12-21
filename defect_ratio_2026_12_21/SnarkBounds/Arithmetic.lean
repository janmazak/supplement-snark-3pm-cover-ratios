module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section


namespace SnarkBounds

lemma nat_sub_cast_le (n k : ℕ) : ((n - k : ℕ) : ℚ) ≥ (n : ℚ) - (k : ℚ) := by
  by_cases h : k ≤ n
  · have : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub h
    linarith
  · have : n - k = 0 := Nat.sub_eq_zero_of_le (by omega)
    have h_zero : ((n - k : ℕ) : ℚ) = 0 := by rw [this, Nat.cast_zero]
    have h_lt : (n : ℚ) < (k : ℚ) := by exact_mod_cast (show n < k by omega)
    linarith

lemma eight_two_pow_le_thirtyfive_three_pow (t : ℕ) : 8 * 2^t ≤ 35 * 3^t := by
  have : 2^t ≤ 3^t := Nat.pow_le_pow_left (by omega) t
  have h1 : 8 * 2^t ≤ 8 * 3^t := Nat.mul_le_mul_left 8 this
  have h2 : 8 * 3^t ≤ 35 * 3^t := Nat.mul_le_mul_right (3^t) (by omega)
  exact h1.trans h2

/-- Target G: Optimality of the four-class coefficient alpha <= 4/9. -/
theorem four_class_alpha_optimal (alpha beta : ℚ)
    (h_beta : beta ≥ alpha / 2)
    (h_five : 4 * alpha + beta ≤ 2) :
    alpha ≤ 4 / 9 := by
  linarith

/-- Target C arithmetic: combination of 3/5 union bound and 4/9 extension gives 7/9. -/
theorem common_seven_arithmetic (U m C : ℕ)
    (hU : 5 * U ≥ 3 * m)
    (hC : 9 * C ≥ 5 * U + 4 * m) :
    9 * C ≥ 7 * m := by
  omega

/-- Target D arithmetic: order <= 68 implies common intersection <= 6. -/
theorem order_68_arithmetic (n m U q : ℕ)
    (h_edge : 2 * m = 3 * n)
    (h_union : U + q = n)
    (h_KKN : 5 * U ≥ 3 * m)
    (hn : n ≤ 68) :
    q ≤ 6 := by
  omega

/-- Target E arithmetic: 13/21 union bound combined with 4/9 extension gives 149/189. -/
theorem no_cyclic_five_arithmetic (U m C : ℕ)
    (hU : 21 * U ≥ 13 * m)
    (hC : 9 * C ≥ 5 * U + 4 * m) :
    189 * C ≥ 149 * m := by
  omega

/-- Target F arithmetic: 13/21 union bound implies symmetric difference support >= 6/7. -/
theorem even_cycle_packing_arithmetic (n m U q S : ℕ)
    (h_edge : 2 * m = 3 * n)
    (h_union : U + q = n)
    (h_KKN : 21 * U ≥ 13 * m)
    (hS : S = n - 2 * q) :
    7 * S ≥ 6 * n := by
  omega

/-- Priority 2 KKN 27/35 arithmetic: 3/5 union bound combined with 3/7 extension gives 27/35. -/
theorem kkn_three_arithmetic (U m C : ℕ)
    (hU : 5 * U ≥ 3 * m)
    (hC : 7 * C ≥ 4 * U + 3 * m) :
    35 * C ≥ 27 * m := by
  omega

/-- `prop:overlaptwelve` arithmetic: union bound plus overlap at most n/12
gives the 7/9 three-matching bound. -/
theorem two_matching_gateway_arithmetic (n m U q C : ℕ)
    (h_edge : 2 * m = 3 * n)
    (h_sum : U + q = n)
    (h_overlap : 12 * q ≤ n)
    (h_seven : 7 * C ≥ 4 * U + 3 * m) :
    9 * C ≥ 7 * m := by
  omega

/-- Priority 5 arithmetic: order <= 124 implies common intersection <= 8. -/
theorem order_124_arithmetic (n m U q : ℕ)
    (h_edge : 2 * m = 3 * n)
    (h_union : U + q = n)
    (h_KKN : 21 * U ≥ 13 * m)
    (hn : n ≤ 124) :
    q ≤ 8 := by
  omega

/-- Priority 5 arithmetic: 13/21 union bound combined with 5/11 extension gives 61/77. -/
theorem order_124_covering_arithmetic (U m C : ℕ)
    (hU : 21 * U ≥ 13 * m)
    (hC : 11 * C ≥ 6 * U + 5 * m) :
    77 * C ≥ 61 * m := by
  omega

/-- Priority 4 hierarchy arithmetic: 2-matching union bound implies near-spanning support bound. -/
theorem hierarchy_two_matching_arithmetic (r n m U q S : ℕ)
    (h_edge : 2 * m = 3 * n)
    (h_union : U + q = n)
    (h_KKN : 3 * (2 * r + 1) * U ≥ (4 * r + 1) * m)
    (hS : S = n - 2 * q) :
    (2 * r + 1) * S ≥ 2 * r * n := by
  have h_union_q : (U : ℚ) + (q : ℚ) = (n : ℚ) := by exact_mod_cast h_union
  have h_edge_q : 2 * (m : ℚ) = 3 * (n : ℚ) := by exact_mod_cast h_edge
  have h_kkn_q : 3 * (2 * (r : ℚ) + 1) * (U : ℚ) ≥ (4 * (r : ℚ) + 1) * (m : ℚ) := by exact_mod_cast h_KKN
  have hS_q : (S : ℚ) ≥ (n : ℚ) - 2 * (q : ℚ) := by
    have h_sub := nat_sub_cast_le n (2 * q)
    push_cast at h_sub
    rw [hS]
    exact h_sub
  have h_alg : 3 * (2 * (r : ℚ) + 1) * ((n : ℚ) - 2 * (q : ℚ)) =
      2 * (3 * (2 * (r : ℚ) + 1) * (U : ℚ)) - 3 * (2 * (r : ℚ) + 1) * (n : ℚ) -
      6 * (2 * (r : ℚ) + 1) * ((U : ℚ) + (q : ℚ) - (n : ℚ)) := by ring
  have h_diff : (4 * (r : ℚ) + 1) * (3 * (n : ℚ)) - 3 * (2 * (r : ℚ) + 1) * (n : ℚ) = 6 * (r : ℚ) * (n : ℚ) := by ring
  have h_main : 3 * (2 * (r : ℚ) + 1) * (S : ℚ) ≥ 6 * (r : ℚ) * (n : ℚ) := by
    calc 3 * (2 * (r : ℚ) + 1) * (S : ℚ)
      _ ≥ 3 * (2 * (r : ℚ) + 1) * ((n : ℚ) - 2 * (q : ℚ)) := by
        have : 3 * (2 * (r : ℚ) + 1) ≥ 0 := by positivity
        nlinarith [hS_q]
      _ = 2 * (3 * (2 * (r : ℚ) + 1) * (U : ℚ)) - 3 * (2 * (r : ℚ) + 1) * (n : ℚ) -
          6 * (2 * (r : ℚ) + 1) * ((U : ℚ) + (q : ℚ) - (n : ℚ)) := h_alg
      _ ≥ 2 * ((4 * (r : ℚ) + 1) * (m : ℚ)) - 3 * (2 * (r : ℚ) + 1) * (n : ℚ) -
          6 * (2 * (r : ℚ) + 1) * ((U : ℚ) + (q : ℚ) - (n : ℚ)) := by linarith [h_kkn_q]
      _ = (4 * (r : ℚ) + 1) * (2 * (m : ℚ)) - 3 * (2 * (r : ℚ) + 1) * (n : ℚ) -
          6 * (2 * (r : ℚ) + 1) * ((U : ℚ) + (q : ℚ) - (n : ℚ)) := by ring
      _ = (4 * (r : ℚ) + 1) * (3 * (n : ℚ)) - 3 * (2 * (r : ℚ) + 1) * (n : ℚ) - 0 := by
        rw [h_edge_q, h_union_q]; ring
      _ = 6 * (r : ℚ) * (n : ℚ) := by rw [sub_zero, h_diff]
  have h_div : (2 * (r : ℚ) + 1) * (S : ℚ) ≥ 2 * (r : ℚ) * (n : ℚ) := by linarith [h_main]
  exact_mod_cast h_div

/-- The two-matching hierarchy bounds the intersection of the selected
matchings.  This is the arithmetic form used by the actual `gammaTwo`
invariant, rather than by a supplied numerical proxy. -/
theorem hierarchy_intersection_arithmetic (r n m U q : ℕ)
    (h_edge : 2 * m = 3 * n)
    (h_union : U + q = n)
    (h_KKN : 3 * (2 * r + 1) * U ≥ (4 * r + 1) * m) :
    2 * (2 * r + 1) * q ≤ n := by
  have h_union_q : (U : ℚ) + (q : ℚ) = (n : ℚ) := by
    exact_mod_cast h_union
  have h_edge_q : 2 * (m : ℚ) = 3 * (n : ℚ) := by
    exact_mod_cast h_edge
  have h_kkn_q :
      3 * (2 * (r : ℚ) + 1) * (U : ℚ) ≥
        (4 * (r : ℚ) + 1) * (m : ℚ) := by
    exact_mod_cast h_KKN
  have h_result :
      2 * (2 * (r : ℚ) + 1) * (q : ℚ) ≤ (n : ℚ) := by
    nlinarith
  exact_mod_cast h_result

/-- Priority 4 hierarchy arithmetic: specializations for r = 2 and r = 3. -/
theorem hierarchy_r2_spec (n m U q S : ℕ)
    (h_edge : 2 * m = 3 * n) (h_union : U + q = n)
    (h_KKN : 15 * U ≥ 9 * m) (hS : S = n - 2 * q) :
    5 * S ≥ 4 * n := by
  have := hierarchy_two_matching_arithmetic 2 n m U q S h_edge h_union (by linarith [h_KKN]) hS
  linarith

theorem hierarchy_r3_spec (n m U q S : ℕ)
    (h_edge : 2 * m = 3 * n) (h_union : U + q = n)
    (h_KKN : 21 * U ≥ 13 * m) (hS : S = n - 2 * q) :
    7 * S ≥ 6 * n := by
  have := hierarchy_two_matching_arithmetic 3 n m U q S h_edge h_union (by linarith [h_KKN]) hS
  linarith

/-- Priority 4 hierarchy arithmetic: 3-matching coverage bound from level-r fractional matchings. -/
theorem hierarchy_three_matching_covering_arithmetic (r U m C : ℕ)
    (h_KKN : 3 * (2 * r + 1) * U ≥ (4 * r + 1) * m)
    (h_cov : (2 * r + 3) * C ≥ (r + 2) * U + (r + 1) * m) :
    (12 * r ^ 2 + 24 * r + 9) * C ≥ (10 * r ^ 2 + 18 * r + 5) * m := by
  have h_kkn_q : 3 * (2 * (r : ℚ) + 1) * (U : ℚ) ≥ (4 * (r : ℚ) + 1) * (m : ℚ) := by exact_mod_cast h_KKN
  have h_cov_q : (2 * (r : ℚ) + 3) * (C : ℚ) ≥ ((r : ℚ) + 2) * (U : ℚ) + ((r : ℚ) + 1) * (m : ℚ) := by exact_mod_cast h_cov
  have h_pos : 3 * (2 * (r : ℚ) + 1) ≥ 0 := by positivity
  have h_scaled : 3 * (2 * (r : ℚ) + 1) * ((2 * (r : ℚ) + 3) * (C : ℚ)) ≥
      3 * (2 * (r : ℚ) + 1) * (((r : ℚ) + 2) * (U : ℚ) + ((r : ℚ) + 1) * (m : ℚ)) := by
    nlinarith [h_cov_q]
  have h_lhs : 3 * (2 * (r : ℚ) + 1) * ((2 * (r : ℚ) + 3) * (C : ℚ)) =
      (12 * (r : ℚ) ^ 2 + 24 * (r : ℚ) + 9) * (C : ℚ) := by ring
  have h_rhs_split : 3 * (2 * (r : ℚ) + 1) * (((r : ℚ) + 2) * (U : ℚ) + ((r : ℚ) + 1) * (m : ℚ)) =
      ((r : ℚ) + 2) * (3 * (2 * (r : ℚ) + 1) * (U : ℚ)) + 3 * (2 * (r : ℚ) + 1) * ((r : ℚ) + 1) * (m : ℚ) := by ring
  have h_rhs_bound : ((r : ℚ) + 2) * (3 * (2 * (r : ℚ) + 1) * (U : ℚ)) + 3 * (2 * (r : ℚ) + 1) * ((r : ℚ) + 1) * (m : ℚ) ≥
      ((r : ℚ) + 2) * ((4 * (r : ℚ) + 1) * (m : ℚ)) + 3 * (2 * (r : ℚ) + 1) * ((r : ℚ) + 1) * (m : ℚ) := by
    have : (r : ℚ) + 2 ≥ 0 := by positivity
    nlinarith [h_kkn_q]
  have h_rhs_simp : ((r : ℚ) + 2) * ((4 * (r : ℚ) + 1) * (m : ℚ)) + 3 * (2 * (r : ℚ) + 1) * ((r : ℚ) + 1) * (m : ℚ) =
      (10 * (r : ℚ) ^ 2 + 18 * (r : ℚ) + 5) * (m : ℚ) := by ring
  have h_main : (12 * (r : ℚ) ^ 2 + 24 * (r : ℚ) + 9) * (C : ℚ) ≥ (10 * (r : ℚ) ^ 2 + 18 * (r : ℚ) + 5) * (m : ℚ) := by
    linarith [h_scaled, h_lhs, h_rhs_split, h_rhs_bound, h_rhs_simp]
  exact_mod_cast h_main

/-- Work Package 2A arithmetic: recurrence step for iterated KKN extension. -/
theorem kkn_iterated_arithmetic (t A B E : ℕ)
    (h_rec : 3 * A ≥ E + 2 * B)
    (h_ih : 35 * 3^t * B ≥ (35 * 3^t - 8 * 2^t) * E) :
    35 * 3^(t + 1) * A ≥ (35 * 3^(t + 1) - 8 * 2^(t + 1)) * E := by
  have h_le_t := eight_two_pow_le_thirtyfive_three_pow t
  have h_le_t1 := eight_two_pow_le_thirtyfive_three_pow (t + 1)
  have h_cast_t : ((35 * 3^t - 8 * 2^t : ℕ) : ℚ) = 35 * (3 : ℚ)^t - 8 * (2 : ℚ)^t := by
    push_cast [Nat.cast_sub h_le_t]; ring
  have h_cast_t1 : ((35 * 3^(t + 1) - 8 * 2^(t + 1) : ℕ) : ℚ) = 35 * (3 : ℚ)^(t + 1) - 8 * (2 : ℚ)^(t + 1) := by
    push_cast [Nat.cast_sub h_le_t1]; ring
  have h_rec_q : 3 * (A : ℚ) ≥ (E : ℚ) + 2 * (B : ℚ) := by exact_mod_cast h_rec
  have h_ih_q : 35 * (3 : ℚ)^t * (B : ℚ) ≥ (35 * (3 : ℚ)^t - 8 * (2 : ℚ)^t) * (E : ℚ) := by
    have h_ih_cast : (35 * 3^t * B : ℚ) ≥ (((35 * 3^t - 8 * 2^t) * E : ℕ) : ℚ) := by exact_mod_cast h_ih
    push_cast at h_ih_cast
    rw [h_cast_t] at h_ih_cast
    exact h_ih_cast
  have h_step : 35 * (3 : ℚ)^(t + 1) * (A : ℚ) = 35 * (3 : ℚ)^t * (3 * (A : ℚ)) := by ring
  have h_alg : 35 * (3 : ℚ)^t * ((E : ℚ) + 2 * (B : ℚ)) =
      35 * (3 : ℚ)^t * (E : ℚ) + 2 * (35 * (3 : ℚ)^t * (B : ℚ)) := by ring
  have h_comb : 35 * (3 : ℚ)^t * (E : ℚ) + 2 * ((35 * (3 : ℚ)^t - 8 * (2 : ℚ)^t) * (E : ℚ)) =
      (35 * (3 : ℚ)^(t + 1) - 8 * (2 : ℚ)^(t + 1)) * (E : ℚ) := by ring
  have h_main : 35 * (3 : ℚ)^(t + 1) * (A : ℚ) ≥ (35 * (3 : ℚ)^(t + 1) - 8 * (2 : ℚ)^(t + 1)) * (E : ℚ) := by
    calc 35 * (3 : ℚ)^(t + 1) * (A : ℚ)
      _ = 35 * (3 : ℚ)^t * (3 * (A : ℚ)) := h_step
      _ ≥ 35 * (3 : ℚ)^t * ((E : ℚ) + 2 * (B : ℚ)) := by
        have : 35 * (3 : ℚ)^t ≥ 0 := by positivity
        nlinarith [h_rec_q]
      _ = 35 * (3 : ℚ)^t * (E : ℚ) + 2 * (35 * (3 : ℚ)^t * (B : ℚ)) := h_alg
      _ ≥ 35 * (3 : ℚ)^t * (E : ℚ) + 2 * ((35 * (3 : ℚ)^t - 8 * (2 : ℚ)^t) * (E : ℚ)) := by linarith [h_ih_q]
      _ = (35 * (3 : ℚ)^(t + 1) - 8 * (2 : ℚ)^(t + 1)) * (E : ℚ) := h_comb
  have h_final_q : (35 * 3^(t + 1) * A : ℚ) ≥ (((35 * 3^(t + 1) - 8 * 2^(t + 1)) * E : ℕ) : ℚ) := by
    push_cast
    rw [h_cast_t1]
    exact h_main
  exact_mod_cast h_final_q

/-- Work Package 2A arithmetic: four-cover triple averaging bound. -/
theorem four_cover_triple_coverage_arithmetic (C E maxC : ℕ)
    (h_sum : 3 * C = 10 * E) (h_avg : 4 * maxC ≥ C) :
    6 * maxC ≥ 5 * E := by
  have : 12 * maxC ≥ 3 * C := by omega
  rw [h_sum] at this
  omega

/-- Work Package 2B arithmetic: five-cover depth formula bound. -/
theorem five_cover_depth_arithmetic (n R m3 E : ℕ)
    (h_E : 2 * E = 3 * n)
    (h_sum : 10 * m3 ≥ 12 * n - R) :
    15 * n * m3 ≥ (12 * n - R) * E := by
  have h_lhs : 15 * n * m3 = 3 * n * (5 * m3) := by ring
  have h_rhs : (12 * n - R) * E * 2 = (12 * n - R) * (2 * E) := by ring
  rw [h_E] at h_rhs
  nlinarith [h_sum]

/-- Work Package 2B arithmetic: strict improvement over 27/35 when 7*R < 3*n. -/
theorem five_cover_strict_improvement_arithmetic (n R : ℕ)
    (_hn : n > 0) (h_R : 7 * R < 3 * n) :
    35 * (12 * n - R) > 27 * (15 * n) := by
  have : 35 * (12 * n - R) = 420 * n - 35 * R := by omega
  have : 27 * (15 * n) = 405 * n := by ring
  omega

/-- Work Package 2B arithmetic: six-cover uniform depth two bound for 3 matchings: 5 * m3 >= 4 * |E|. -/
theorem six_cover_uniform_depth_two_three_matchings_arithmetic (m3 E : ℕ)
    (h_avg : 20 * m3 ≥ 16 * E) :
    5 * m3 ≥ 4 * E := by
  omega

/-- Work Package 2B arithmetic: six-cover uniform depth two bound for 4 matchings: 15 * m4 >= 14 * |E|. -/
theorem six_cover_uniform_depth_two_four_matchings_arithmetic (m4 E : ℕ)
    (h_avg : 15 * m4 ≥ 14 * E) :
    15 * m4 ≥ 14 * E := h_avg

/-- Work Package 3B arithmetic: few full 7-cuts linear deduction. -/
theorem few_seven_linear_arithmetic (n E U q C b : ℕ)
    (hE : 2 * E = 3 * n)
    (hU : U + q = n)
    (h9 : 9 * C ≥ 5 * U + 4 * E)
    (hq : (15 - b) * q ≤ E)
    (hb : b ≤ 14) :
    27 * (15 - b) * C ≥ (315 - 22 * b) * E := by
  have h27 : 27 * C + 15 * q ≥ 22 * E := by omega
  have h_step : (15 - b) * (27 * C + 15 * q) ≥ (15 - b) * (22 * E) := Nat.mul_le_mul_left (15 - b) h27
  have h_lhs : (15 - b) * (27 * C + 15 * q) = 27 * (15 - b) * C + 15 * ((15 - b) * q) := by ring
  have h_rhs : (15 - b) * (22 * E) = 22 * (15 - b) * E := by ring
  rw [h_lhs, h_rhs] at h_step
  have h_q_term : 15 * ((15 - b) * q) ≤ 15 * E := Nat.mul_le_mul_left 15 hq
  have : 22 * (15 - b) * E = (315 - 22 * b) * E + 15 * E := by
    have : 22 * (15 - b) = (315 - 22 * b) + 15 := by omega
    rw [this, add_mul]
  omega

/-- Work Package 3B arithmetic: few full 7-cuts coverage bound. -/
theorem few_seven_arithmetic (b C E : ℕ)
    (_hb : b ≤ 14)
    (h_cov : 27 * (15 - b) * C ≥ (315 - 22 * b) * E) :
    27 * (15 - b) * C ≥ (315 - 22 * b) * E := h_cov

/-- Work Package 3B arithmetic: strict improvement over 27/35 for b <= 2. -/
theorem few_seven_strict_improvement_arithmetic (b : ℕ)
    (_hb : b ≤ 2) :
    35 * (315 - 22 * b) > 27 * (27 * (15 - b)) := by
  omega

/-- Work Package 3C arithmetic: nine-cut count linear deduction. -/
theorem nine_cut_linear_arithmetic (n E U q C b : ℕ)
    (hE : 2 * E = 3 * n)
    (hU : U + q = n)
    (h11 : 11 * C ≥ 6 * U + 5 * E)
    (hq : (28 - b) * q ≤ 2 * n)
    (hb : b ≤ 27) :
    (308 - 11 * b) * C ≥ (244 - 9 * b) * E := by
  have h11_comb : 11 * C + 6 * q ≥ 9 * E := by omega
  have h_step : (28 - b) * (11 * C + 6 * q) ≥ (28 - b) * (9 * E) := Nat.mul_le_mul_left (28 - b) h11_comb
  have h_lhs : (28 - b) * (11 * C + 6 * q) = (308 - 11 * b) * C + 6 * ((28 - b) * q) := by
    have : (28 - b) * 11 = 308 - 11 * b := by omega
    nlinarith
  have h_rhs : (28 - b) * (9 * E) = (252 - 9 * b) * E := by
    have : (28 - b) * 9 = 252 - 9 * b := by omega
    nlinarith
  rw [h_lhs, h_rhs] at h_step
  have h_q_term : 6 * ((28 - b) * q) ≤ 12 * n := by nlinarith [hq]
  have h_12n : 12 * n = 8 * E := by omega
  have h_8E : (252 - 9 * b) * E = (244 - 9 * b) * E + 8 * E := by
    have : 252 - 9 * b = (244 - 9 * b) + 8 := by omega
    rw [this, add_mul]
  omega

/-- Work Package 3C arithmetic: nine-cut count refinement coverage bound. -/
theorem nine_cut_count_arithmetic (b C E : ℕ)
    (_hb : b ≤ 27)
    (h_cov : (308 - 11 * b) * C ≥ (244 - 9 * b) * E) :
    (308 - 11 * b) * C ≥ (244 - 9 * b) * E := h_cov

/-- Work Package 3C arithmetic: b = 0 specialization simplifies to 77 * C >= 61 * E. -/
theorem nine_cut_count_b0_arithmetic (C E : ℕ)
    (h_cov : 308 * C ≥ 244 * E) :
    77 * C ≥ 61 * E := by
  omega

/-- Work Package 3C arithmetic: strict improvement over 149/189 for b <= 3. -/
theorem nine_cut_count_strict_improvement_arithmetic (b : ℕ)
    (hb : b ≤ 3) :
    189 * (244 - 9 * b) > 149 * (308 - 11 * b) := by
  omega

/-- Section 9 (thm:cc5fourperiodic) arithmetic: 22*n defect in 300*n edges gives covered 278*n and ratio 139/150. -/
theorem cc5_four_periodic_coverage_arithmetic (n : ℕ) :
    300 * n - 22 * n = 278 * n ∧
    150 * (278 * n) = 139 * (300 * n) := by
  constructor <;> omega

/-- Section 4 (thm:k3_base) single-replacement ratio arithmetic: (9+b) * (21+3*b) = (7+b) * (27+3*b). -/
theorem petersen_vertex_expansion_single_replacement_ratio_arithmetic (b : ℕ) :
    (9 + b) * (21 + 3 * b) = (7 + b) * (27 + 3 * b) := by
  ring

/-- Section 10 Flower snark defect arithmetic: df = 3 on 6*n edges achieves (2*n - 1) / (2*n). -/
theorem flower_snark_defect_ratio_arithmetic (n : ℕ) (hn : 1 ≤ n) :
    (2 * n) * (6 * n - 3) = (2 * n - 1) * (6 * n) := by
  have hsub : 6 * n - 3 = 3 * (2 * n - 1) := by omega
  calc (2 * n) * (6 * n - 3)
    _ = (2 * n) * (3 * (2 * n - 1)) := by rw [hsub]
    _ = (2 * n - 1) * (6 * n) := by ring

/-- Section 10 (the legacy grouped-order CC6 candidate) defect lower bound from resistance: for even a = 2*k, 3*a/2 = 3*k. -/
theorem resistance_oddness_defect_arithmetic (k : ℕ) :
    3 * (2 * k) / 2 = 3 * k := by
  omega

end SnarkBounds
