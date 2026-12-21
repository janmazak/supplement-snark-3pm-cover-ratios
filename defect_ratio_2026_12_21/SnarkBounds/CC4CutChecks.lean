module

public import SnarkBounds.CC4CutWeights
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma cc4_odd_cut_cases (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (X : Finset V) (ho : Odd X.card) :
    (∃ v, edgeBoundary G X = incident G v) ∨ 5 ≤ (edgeBoundary G X).card := by
  have hk := Nat.odd_iff.mp (odd_boundary_of_odd G hC X ho)
  by_cases hh : 5 ≤ (edgeBoundary G X).card
  · exact Or.inr hh
  have hx : X.Nonempty := by
    by_contra! h
    simp [h, edgeBoundary] at hk
  have hy : (univ \ X).Nonempty := by
    by_contra! h
    rw [← boundary_compl G X, h] at hk
    simp [edgeBoundary] at hk
  obtain ⟨v, hv⟩ := cc4_cut_singleton_side G hC hc X hx hy (by omega)
  left
  refine ⟨v, ?_⟩
  rcases hv with hf | hf
  · rw [hf, edgeBoundary_singleton_eq_incident]
  · rw [← boundary_compl G X, hf, edgeBoundary_singleton_eq_incident]

private lemma cc4_at_least_two_missed (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : Cubic.Matching.PerfectMatchingEdges G)
    (X : Finset V) (hX : Odd X.card) (hSub : ¬ edgeBoundary G X ⊆ F.val) :
    2 ≤ (edgeBoundary G X \ F.val).card := by
  let K := edgeBoundary G X
  have hOdd := Nat.odd_iff.mp (odd_boundary_of_odd G hC X hX)
  have hCrossOdd : Odd (K ∩ F.val).card := by
    simpa [K, crossingCard, inter_comm] using odd_crossingCard_of_odd G F X hX
  rcases not_subset.mp hSub with ⟨e, heK, heF⟩
  have hpos : 0 < (K \ F.val).card := card_pos.mpr ⟨e, mem_sdiff.mpr ⟨heK, heF⟩⟩
  have ht := card_sdiff_add_card_inter K F.val
  rw [Nat.odd_iff] at hCrossOdd
  change K.card % 2 = 1 at hOdd
  change 2 ≤ (K \ F.val).card
  omega

/-- The second perturbed marginal obeys the odd-cut inequality when its
matching crosses the cut an odd number of times. -/
lemma cc4X2_large_odd_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : Cubic.Matching.PerfectMatchingEdges G) (h : Sym2 V → ℝ)
    (hadm : cc4Admissible G F.val h) (X : Finset V)
    (hX : Odd X.card) (hLarge : 5 ≤ (SimpleGraph.edgeBoundary G X).card) :
    1 ≤ ∑ e ∈ SimpleGraph.edgeBoundary G X, cc4X2 G F.val h e := by
  let K := SimpleGraph.edgeBoundary G X
  change 5 ≤ K.card at hLarge
  have hK : K ⊆ G.edgeFinset := by simp [K, SimpleGraph.edgeBoundary]
  have hOdd : Odd K.card := odd_boundary_of_odd G hC X hX
  by_cases hSub : K ⊆ F.val
  · rw [cc4X2_cut_sum G F.val K h hK]
    rw [sdiff_eq_empty_iff_subset.mpr hSub, card_empty, Nat.cast_zero]
    by_cases hk5 : K.card = 5
    · have hsum : ∑ e ∈ K, h e = 0 := hadm.2.2.2.2 _ hk5 hSub
      rw [hsum]
      have hk5R : (K.card : ℝ) = 5 := by exact_mod_cast hk5
      norm_num [hk5R]
    · have hk7 : 7 ≤ K.card := by
        rcases hOdd with ⟨a, ha⟩
        omega
      have hsumAbs := cc4_admissible_cut_sum_abs_le G F.val h hadm K hK
      have hlow : -(K.card : ℝ) ≤ ∑ e ∈ K, h e := (abs_le.mp hsumAbs).1
      have hreal : (7 : ℝ) ≤ K.card := by exact_mod_cast hk7
      linarith
  · have hdiffGe2 := cc4_at_least_two_missed G hC F X hX hSub
    rw [cc4X2_cut_sum G F.val K h hK]
    have hsumAbs := cc4_admissible_cut_sum_abs_le G F.val h hadm K hK
    have hlow : -(K.card : ℝ) ≤ ∑ e ∈ K, h e := (abs_le.mp hsumAbs).1
    have hreal : (2 : ℝ) ≤ (K \ F.val).card := by exact_mod_cast hdiffGe2
    have hkreal : (5 : ℝ) ≤ K.card := by exact_mod_cast hLarge
    nlinarith

/-- The third perturbed marginal obeys the odd-cut inequality. A
matching crossing a tight five-cut once supplies the only exceptional
case when the cut is contained in the first matching. -/
lemma cc4X3_large_odd_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F M : Cubic.Matching.PerfectMatchingEdges G) (h : Sym2 V → ℝ)
    (hadm : cc4Admissible G F.val h) (X : Finset V) (hX : Odd X.card)
    (hLarge : 5 ≤ (SimpleGraph.edgeBoundary G X).card)
    (hTight5 : (SimpleGraph.edgeBoundary G X).card = 5 →
      SimpleGraph.edgeBoundary G X ⊆ F.val →
      (M.val ∩ SimpleGraph.edgeBoundary G X).card = 1) :
    1 ≤ ∑ e ∈ SimpleGraph.edgeBoundary G X, cc4X3 G F.val M.val h e := by
  let K := SimpleGraph.edgeBoundary G X
  change 5 ≤ K.card at hLarge
  have hK : K ⊆ G.edgeFinset := by simp [K, SimpleGraph.edgeBoundary]
  have hOdd : Odd K.card := odd_boundary_of_odd G hC X hX
  by_cases hSub : K ⊆ F.val
  · rw [cc4X3_cut_sum G F.val M.val K h hK]
    rw [sdiff_eq_empty_iff_subset.mpr hSub, card_empty, Nat.cast_zero]
    by_cases hk5 : K.card = 5
    · have hM1 := hTight5 hk5 hSub
      have hMdiff : (K \ M.val).card = 4 := by
        have hcard : K.card = (K ∩ M.val).card + (K \ M.val).card := by
          have ht := Finset.card_sdiff_add_card_inter K M.val
          omega
        have hM : (K ∩ M.val).card = 1 := by simpa [inter_comm] using hM1
        omega
      have hsum : ∑ e ∈ K, h e = 0 := hadm.2.2.2.2 X hk5 hSub
      rw [hMdiff, hsum, hk5]
      norm_num
    · have hk7 : 7 ≤ K.card := by
        rcases hOdd with ⟨a, ha⟩
        omega
      have hsum : ∑ e ∈ K, h e ≤ 0 := hadm.2.2.2.1 X hSub
      have hreal : (7 : ℝ) ≤ K.card := by exact_mod_cast hk7
      linarith [Nat.cast_nonneg (α := ℝ) (K \ M.val).card]
  · have hdiffGe2 := cc4_at_least_two_missed G hC F X hX hSub
    rw [cc4X3_cut_sum G F.val M.val K h hK]
    have hsumAbs := cc4_admissible_cut_sum_abs_le G F.val h hadm K hK
    have hhigh := (abs_le.mp hsumAbs).2
    have hreal : (2 : ℝ) ≤ (K \ F.val).card := by exact_mod_cast hdiffGe2
    have hkreal : (5 : ℝ) ≤ K.card := by exact_mod_cast hLarge
    have hMnonneg : (0 : ℝ) ≤ (K \ M.val).card := Nat.cast_nonneg _
    nlinarith

end SnarkBounds
