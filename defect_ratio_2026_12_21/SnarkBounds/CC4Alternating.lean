module

public import SnarkBounds.CC4Squares

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cc4_admissible_from_weight_conditions (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (h : Sym2 V → ℝ)
    (hzero : ∀ v, ∑ e ∈ SimpleGraph.incident G v, h e = 0)
    (hbound : ∀ e ∈ G.edgeFinset, |h e| ≤ 1)
    (hF : ∀ e ∈ F, h e ≤ 0)
    (h5 : ∀ X, (SimpleGraph.edgeBoundary G X).card = 5 →
      SimpleGraph.edgeBoundary G X ⊆ F →
      ∀ e ∈ SimpleGraph.edgeBoundary G X, h e = 0) :
    cc4Admissible G F h := by
  refine ⟨hzero, hbound, ?_, ?_, ?_⟩
  · exact Finset.sum_nonpos hF
  · intro X hsub
    exact Finset.sum_nonpos fun e he => hF e (hsub he)
  · intro X hcard hsub
    exact Finset.sum_eq_zero fun e he => h5 X hcard hsub e he

theorem cc4_alternating_square_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (F A B : Finset (Sym2 V)) (h : Sym2 V → ℝ)
    (hA : A ⊆ G.edgeFinset \ F) (hB : B ⊆ G.edgeFinset \ F)
    (hAB : Disjoint A B)
    (hunit : ∀ e ∈ A, |h e| = 1)
    (hhalf : ∀ e ∈ B, |h e| = 1 / 2) :
    (A.card : ℝ) + (B.card : ℝ) / 4 ≤
      ∑ e ∈ G.edgeFinset \ F, h e ^ 2 := by
  have ha : ∀ e ∈ A, h e ^ 2 = 1 := by
    intro e he
    rw [← sq_abs, hunit e he, one_pow]
  have hb : ∀ e ∈ B, h e ^ 2 = 1 / 4 := by
    intro e he
    rw [← sq_abs, hhalf e he]
    norm_num
  calc
    _ = ∑ e ∈ A ∪ B, h e ^ 2 := by
      rw [sum_union hAB, sum_congr rfl ha, sum_congr rfl hb]
      simp
      ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (union_subset hA hB) fun e _ _ => sq_nonneg (h e)

end SnarkBounds
