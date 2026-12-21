module

public import SnarkBounds.CC4Expectation
public import SnarkBounds.CC4VertexSums
public import SnarkBounds.CC4CutChecks

@[expose] public section

/-! Theorem 2 conditional on the large perturbation lemma. The explicit distribution
premise is discharged by the same cited Edmonds input as the real averaging lemma. -/

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cc4X2_fractional (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (F : PerfectMatchingEdges G) (h : Sym2 V → ℝ) (ha : cc4Admissible G F.val h) :
    IsRealFractionalPerfectMatching G (cc4X2 G F.val h) := by
  refine ⟨fun e he => ⟨cc4X2_nonneg_on_edges G _ h ha.2.1 e he,
    cc4X2_le_one_on_edges G _ h ha.2.1 e he⟩, ?_, cc4X2_vertex_sum G hC F h ha, ?_⟩
  · intro e he
    simp [cc4X2, he]
  · intro X ho
    rcases cc4_odd_cut_cases G hC hc X ho with ⟨v, hv⟩ | hk
    · rw [hv, cc4X2_vertex_sum G hC F h ha v]
    · exact cc4X2_large_odd_cut G hC F h ha X ho hk

theorem cc4X3_fractional (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (F : PerfectMatchingEdges G) (h : Sym2 V → ℝ) (ha : cc4Admissible G F.val h)
    (D : RealPMDistribution G (cc4X2 G F.val h))
    (M : PerfectMatchingEdges G) (hp : 0 < D.mass M) :
    IsRealFractionalPerfectMatching G (cc4X3 G F.val M.val h) := by
  refine ⟨fun e he => ⟨(cc4X3_pos_on_edges G _ _ h ha.2.1 e he).le,
    cc4X3_le_one_on_edges G _ _ h ha.2.1 e he⟩, ?_, cc4X3_vertex_sum G hC F M h ha, ?_⟩
  · intro e he
    simp [cc4X3, he]
  · intro X ho
    rcases cc4_odd_cut_cases G hC hc X ho with ⟨v, hv⟩ | hk
    · rw [hv, cc4X3_vertex_sum G hC F M h ha v]
    · apply cc4X3_large_odd_cut G hC F M h ha X ho hk
      intro h5 hsub
      refine random_pm_odd_cut_once_real G _ D X ho ?_ M hp
      rw [cc4X2_cut_sum G _ _ h (hsub.trans F.property.1), h5, ha.2.2.2.2 X h5 hsub,
        Finset.sdiff_eq_empty_iff_subset.mpr hsub]
      norm_num

/-- All the matching choices and the final bound, given the witness of the structural
lemma and the real decomposition premise, without invoking any additional axiom. -/
theorem cc4_coverage_of_perturbation (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (F : PerfectMatchingEdges G) (h : Sym2 V → ℝ) (ha : cc4Admissible G F.val h)
    (hs : (Fintype.card V : ℝ) / 164 ≤ ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2)
    (decomp : ∀ x, IsRealFractionalPerfectMatching G x → Nonempty (RealPMDistribution G x)) :
    (27 / 35 + 1 / 150675 : ℚ) * (G.edgeFinset.card : ℚ) ≤ (maxCovered G 3 : ℚ) := by
  obtain ⟨D⟩ := decomp _ (cc4X2_fractional G hC hc F h ha)
  obtain ⟨M, N, hm⟩ := cc4_uncovered_of_distributions G hC F h ha D
    (fun M hp => decomp _ (cc4X3_fractional G hC hc F h ha D M hp))
  have hsub : F.val ∪ M.val ∪ N.val ⊆ G.edgeFinset :=
    union_subset (union_subset F.property.1 M.property.1) N.property.1
  have he : (2 : ℝ) * G.edgeFinset.card = 3 * Fintype.card V := by
    have := cubic_edge_count G hC
    exact_mod_cast (show 2 * G.edgeFinset.card = 3 * Fintype.card V by omega)
  have heq : ((G.edgeFinset \ (F.val ∪ M.val ∪ N.val)).card : ℝ) +
      ((F.val ∪ M.val ∪ N.val).card : ℝ) = G.edgeFinset.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  have hmax : ((F.val ∪ M.val ∪ N.val).card : ℝ) ≤ maxCovered G 3 := by
    exact_mod_cast maxCovered_three_ge_of_witness G _ F M N le_rfl
  have target : (27 / 35 + 1 / 150675 : ℝ) * G.edgeFinset.card ≤ maxCovered G 3 := by
    linarith [ha.2.2.1, Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact target

/-- With the cited real Edmonds decomposition, it remains to construct the perturbation. -/
theorem cc4_uniform_gain_of_large_perturbation
    (hw : IsCubic G → CyclicallyAtLeast G 4 →
      ∃ (F : PerfectMatchingEdges G) (h : Sym2 V → ℝ), cc4Admissible G F.val h ∧
        (Fintype.card V : ℝ) / 164 ≤ ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2) :
    CC4UniformGainStatement G := by
  intro hC _ hc
  obtain ⟨F, h, ha, hs⟩ := hw hC hc
  exact ⟨F, cc4_coverage_of_perturbation G hC hc F h ha hs (random_pm_exists_real G)⟩

end SnarkBounds
