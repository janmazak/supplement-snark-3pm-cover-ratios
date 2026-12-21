module

public import SnarkBounds.CC4Marginals
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph

private lemma cc4_sum_miss_indicator {V : Type*} [DecidableEq V]
    (K F : Finset (Sym2 V)) :
    (∑ e ∈ K, (if e ∉ F then (1 : ℝ) else 0)) = ((K \ F).card : ℝ) := by
  rw [Finset.sum_boole, Finset.sdiff_eq_filter]

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma cc4X2_cut_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (F K : Finset (Sym2 V)) (h : Sym2 V → ℝ)
    (hK : K ⊆ G.edgeFinset) :
    (∑ e ∈ K, cc4X2 G F h e) =
      ((K.card : ℝ) + ((K \ F).card : ℝ)) / 5 +
        (2 / 35 : ℝ) * ∑ e ∈ K, h e := by
  classical
  calc
    (∑ e ∈ K, cc4X2 G F h e)
        = ∑ e ∈ K, (((1 : ℝ) + (if e ∉ F then 1 else 0)) / 5 +
            (2 / 35 : ℝ) * h e) := by
          apply Finset.sum_congr rfl
          intro e he
          simp [cc4X2, hK he]
    _ = ((K.card : ℝ) + ((K \ F).card : ℝ)) / 5 +
          (2 / 35 : ℝ) * ∑ e ∈ K, h e := by
          simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum,
            cc4_sum_miss_indicator, sum_const, nsmul_eq_mul, mul_one]

lemma cc4X3_cut_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (F M K : Finset (Sym2 V)) (h : Sym2 V → ℝ)
    (hK : K ⊆ G.edgeFinset) :
    (∑ e ∈ K, cc4X3 G F M h e) =
      ((K.card : ℝ) + (3 / 2 : ℝ) * ((K \ F).card : ℝ) +
        (1 / 2 : ℝ) * ((K \ M).card : ℝ)) / 7 -
        (1 / 35 : ℝ) * ∑ e ∈ K, h e := by
  classical
  calc
    (∑ e ∈ K, cc4X3 G F M h e)
        = ∑ e ∈ K, (((1 : ℝ) + (3 / 2 : ℝ) * (if e ∉ F then 1 else 0) +
            (1 / 2 : ℝ) * (if e ∉ M then 1 else 0)) / 7 -
            (1 / 35 : ℝ) * h e) := by
          apply Finset.sum_congr rfl
          intro e he
          simp [cc4X3, hK he]
    _ = ((K.card : ℝ) + (3 / 2 : ℝ) * ((K \ F).card : ℝ) +
          (1 / 2 : ℝ) * ((K \ M).card : ℝ)) / 7 -
          (1 / 35 : ℝ) * ∑ e ∈ K, h e := by
          simp only [sum_add_distrib, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum,
            cc4_sum_miss_indicator, sum_const, nsmul_eq_mul, mul_one]

lemma cc4_admissible_cut_sum_abs_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (h : Sym2 V → ℝ)
    (hadm : cc4Admissible G F h) (K : Finset (Sym2 V))
    (hK : K ⊆ G.edgeFinset) :
    |∑ e ∈ K, h e| ≤ (K.card : ℝ) := by
  calc
    |∑ e ∈ K, h e| ≤ ∑ e ∈ K, |h e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ K, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e he
      exact hadm.2.1 e (hK he)
    _ = (K.card : ℝ) := by simp

end SnarkBounds
