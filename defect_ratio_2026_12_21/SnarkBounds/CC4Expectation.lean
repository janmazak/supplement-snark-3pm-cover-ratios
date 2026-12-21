module

public import SnarkBounds.CC4Marginals
public import SnarkBounds.CC4Squares

@[expose] public section

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Real, nonconstant version of the remainder estimate used in WeightedOddCutBound. -/
private theorem cc4_choose_remainder (x : Sym2 V → ℝ) (D : RealPMDistribution G x)
    (w : Sym2 V → ℝ) (U : Finset (Sym2 V)) (hU : U ⊆ G.edgeFinset) :
    ∃ M : PerfectMatchingEdges G, 0 < D.mass M ∧
      (∑ e ∈ U \ M.val, w e) ≤ ∑ e ∈ U, (1 - x e) * w e := by
  let c : Sym2 V → ℝ := fun e => if e ∈ U then w e else 0
  obtain ⟨M, hp, hav⟩ := random_pm_value_ge_average_real G x D c
  have hc : (∑ e ∈ M.val, c e) = ∑ e ∈ U ∩ M.val, w e := by
    dsimp [c]
    rw [← sum_filter, filter_mem_eq_inter, inter_comm]
  have hx : (∑ e ∈ G.edgeFinset, c e * x e) = ∑ e ∈ U, x e * w e := by
    calc
      _ = ∑ e ∈ G.edgeFinset, (if e ∈ U then x e * w e else 0) := by
        apply sum_congr rfl
        intro e _
        by_cases he : e ∈ U <;> simp [c, he, mul_comm]
      _ = _ := by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hU]
  rw [hc, hx] at hav
  have split := sum_sdiff (f := w) (inter_subset_left : U ∩ M.val ⊆ U)
  have diff : U \ (U ∩ M.val) = U \ M.val := by
    ext e
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [diff] at split
  refine ⟨M, hp, ?_⟩
  simp only [sub_mul, one_mul, sum_sub_distrib]
  linarith

/-- Equation for the paired perturbation, summed over the edges outside F. -/
theorem cc4_uncovered_probability_sum (hC : IsCubic G) (F : PerfectMatchingEdges G)
    (h : Sym2 V → ℝ) (ha : cc4Admissible G F.val h) :
    (∑ e ∈ G.edgeFinset \ F.val,
      (1 - cc4X2 G F.val h e) * (4 / 7 + (1 / 35) * h e)) =
      12 * Fintype.card V / 35 + (19 / 1225) * (∑ e ∈ F.val, h e) -
        (2 / 35) * (1 / 35) * ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2 := by
  have hc := card_sdiff_add_card_eq_card F.property.1
  have hEdges := cubic_edge_count G hC
  have hMatch := matching_card_eq G F
  have hn : (G.edgeFinset \ F.val).card = Fintype.card V := by omega
  have hs := cc4_zero_sum_matching_complement G F.val h F.property.1
    (cc4_zero_vertex_sums_total G h ha.1)
  calc
    _ = ∑ e ∈ G.edgeFinset \ F.val,
        (12 / 35 - (19 / 1225) * h e - (2 / 35) * (1 / 35) * h e ^ 2) := by
      refine sum_congr rfl fun e he => ?_
      obtain ⟨heG, heF⟩ := mem_sdiff.mp he
      simp only [cc4X2, ite_eq_left heG, ite_eq_left heF]
      exact cc4_uncovered_product (h e)
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hs, sum_const, hn,
        nsmul_eq_mul]
      ring

/-- Choose the second matching by averaging the conditional miss probabilities,
then the third by averaging the number of edges still missed. -/
theorem cc4_uncovered_of_distributions (hC : IsCubic G) (F : PerfectMatchingEdges G)
    (h : Sym2 V → ℝ) (ha : cc4Admissible G F.val h)
    (D : RealPMDistribution G (cc4X2 G F.val h))
    (hD : ∀ M : PerfectMatchingEdges G, 0 < D.mass M →
      Nonempty (RealPMDistribution G (cc4X3 G F.val M.val h))) :
    ∃ M N : PerfectMatchingEdges G,
      ((G.edgeFinset \ (F.val ∪ M.val ∪ N.val)).card : ℝ) ≤
      12 * Fintype.card V / 35 + (19 / 1225) * (∑ e ∈ F.val, h e) -
        (2 / 35) * (1 / 35) * ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2 := by
  let A := G.edgeFinset \ F.val
  let q : Sym2 V → ℝ := fun e => 4 / 7 + (1 / 35) * h e
  obtain ⟨M, hp, hM⟩ := cc4_choose_remainder G _ D q A sdiff_subset
  obtain ⟨D'⟩ := hD M hp
  obtain ⟨N, _, hN⟩ := cc4_choose_remainder G _ D' (fun _ => 1)
    (A \ M.val) (sdiff_subset.trans sdiff_subset)
  refine ⟨M, N, ?_⟩
  have hd : G.edgeFinset \ (F.val ∪ M.val ∪ N.val) = (A \ M.val) \ N.val := by
    ext e
    simp only [A, mem_sdiff, mem_union]
    tauto
  rw [hd, ← cc4_uncovered_probability_sum G hC F h ha]
  simp only [sum_const, nsmul_eq_mul, mul_one] at hN
  refine hN.trans (le_trans (le_of_eq ?_) hM)
  refine sum_congr rfl fun e he => ?_
  obtain ⟨ha', hm⟩ := mem_sdiff.mp he
  obtain ⟨hg, hf⟩ := mem_sdiff.mp ha'
  simp only [q, cc4X3, ite_eq_left hg, ite_eq_left hf, ite_eq_left hm]
  ring

end SnarkBounds
