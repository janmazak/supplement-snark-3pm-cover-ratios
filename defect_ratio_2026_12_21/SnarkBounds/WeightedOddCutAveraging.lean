module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import SnarkBounds.EdmondsAxiom

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds

/-- Finite matching averages preserve the edge marginals for every real edge objective. -/
lemma indexed_matching_average {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ι → Cubic.Matching.PerfectMatchingEdges G) (mass : ι → ℝ)
    (x : Sym2 V → ℝ)
    (hx : ∀ e ∈ G.edgeFinset, x e = ∑ i, (if e ∈ (M i).val then mass i else 0))
    (w : Sym2 V → ℝ) :
    ∑ i, mass i * (∑ e ∈ (M i).val, w e) =
      ∑ e ∈ G.edgeFinset, w e * x e := by
  classical
  have h_swap :
      (∑ i, mass i * (∑ e ∈ (M i).val, w e)) =
        ∑ i, ∑ e ∈ G.edgeFinset,
          (if e ∈ (M i).val then mass i * w e else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    have h_sub : (M i).val ⊆ G.edgeFinset := (M i).property.1
    have h_filt : (∑ e ∈ (M i).val, w e) =
        ∑ e ∈ G.edgeFinset, (if e ∈ (M i).val then w e else 0) := by
      have h_eq :
          (∑ e ∈ G.edgeFinset, (if e ∈ (M i).val then w e else 0)) =
            ∑ e ∈ G.edgeFinset.filter (fun e => e ∈ (M i).val), w e := by
        rw [Finset.sum_filter]
      have h_f : G.edgeFinset.filter (fun e => e ∈ (M i).val) = (M i).val := by
        ext e
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨h_sub h, h⟩⟩
      rw [h_eq, h_f]
    rw [h_filt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  rw [h_swap, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have he_marginal := hx e he
  calc
    (∑ i, if e ∈ (M i).val then mass i * w e else 0) =
        ∑ i, (if e ∈ (M i).val then mass i else 0) * w e := by
          apply Finset.sum_congr rfl
          intro i _
          split_ifs <;> ring
    _ = w e * x e := by
      rw [← Finset.sum_mul]
      have he_marginal' :
          x e = ∑ i ∈ Finset.univ, (if e ∈ (M i).val then mass i else 0) := by
        simpa using he_marginal
      rw [he_marginal']
      ring

/-- The average real edge weight of a matching under a rational PM distribution is the
edge-weight sum given by its marginals. -/
lemma real_matching_average {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℚ) (D : Cubic.Matching.RationalPMDistribution G x)
    (c : Sym2 V → ℝ) :
    ∑ M : Cubic.Matching.PerfectMatchingEdges G,
        (D.mass M : ℝ) * (∑ e ∈ M.val, c e) =
      ∑ e ∈ G.edgeFinset, c e * (x e : ℝ) := by
  classical
  refine indexed_matching_average G
    (fun M : Cubic.Matching.PerfectMatchingEdges G => M)
    (fun M => (D.mass M : ℝ)) (fun e => (x e : ℝ)) ?_ c
  intro e he
  have h_marginal := D.edge_marginal e he
  have h_marginal_real :
      ∑ M : Cubic.Matching.PerfectMatchingEdges G,
          (if e ∈ M.val then (D.mass M : ℝ) else 0) = (x e : ℝ) := by
    have h_cast := congrArg (fun q : ℚ => (q : ℝ)) h_marginal
    rw [Rat.cast_sum] at h_cast
    calc
      _ = ∑ M : Cubic.Matching.PerfectMatchingEdges G,
          ((if e ∈ M.val then D.mass M else 0 : ℚ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro M _
            by_cases h : e ∈ M.val <;> simp [h]
      _ = (x e : ℝ) := h_cast
  exact h_marginal_real.symm

/-- For a finite convex combination of perfect matchings, every real edge objective
has the stated average. If an odd cut has average crossing number 1, every matching
in the combination crosses it exactly once. -/
theorem matching_averaging {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ι → Cubic.Matching.PerfectMatchingEdges G) (mass : ι → ℝ)
    (hmass_pos : ∀ i, 0 < mass i) (hmass_total : ∑ i, mass i = 1)
    (w : Sym2 V → ℝ) :
    let x : Sym2 V → ℝ := fun e =>
      ∑ i, (if e ∈ (M i).val then mass i else 0)
    (∑ i, mass i * (∑ e ∈ (M i).val, w e) =
        ∑ e ∈ G.edgeFinset, w e * x e) ∧
    (∀ X : Finset V, Odd X.card →
      (∑ e ∈ SimpleGraph.edgeBoundary G X, x e) = 1 →
        ∀ i, SnarkBounds.crossingCard G (M i).val X = 1) := by
  classical
  let x : Sym2 V → ℝ := fun e =>
    ∑ i, (if e ∈ (M i).val then mass i else 0)
  have hx : ∀ e ∈ G.edgeFinset,
      x e = ∑ i, (if e ∈ (M i).val then mass i else 0) := by
    intro e he
    rfl
  have h_objective := indexed_matching_average G M mass x hx w
  have h_crossing_average : ∀ X : Finset V,
      ∑ i, mass i * (SnarkBounds.crossingCard G (M i).val X : ℝ) =
        ∑ e ∈ SimpleGraph.edgeBoundary G X, x e := by
    intro X
    have h_boundary_subset : SimpleGraph.edgeBoundary G X ⊆ G.edgeFinset := by
      unfold SimpleGraph.edgeBoundary
      exact Finset.filter_subset _ _
    let c : Sym2 V → ℝ := fun e =>
      if e ∈ SimpleGraph.edgeBoundary G X then 1 else 0
    have h_average := indexed_matching_average G M mass x hx c
    have h_count : ∀ i,
        (SnarkBounds.crossingCard G (M i).val X : ℝ) =
          ∑ e ∈ (M i).val, c e := by
      intro i
      dsimp [c, SnarkBounds.crossingCard]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
      simp
    calc
      _ = ∑ i, mass i * (∑ e ∈ (M i).val, c e) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← h_count i]
      _ = ∑ e ∈ G.edgeFinset, c e * x e := h_average
      _ = ∑ e ∈ G.edgeFinset, (if e ∈ SimpleGraph.edgeBoundary G X then x e else 0) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e ∈ SimpleGraph.edgeBoundary G X <;> simp [c, he]
      _ = ∑ e ∈ SimpleGraph.edgeBoundary G X, x e := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr h_boundary_subset]
  refine ⟨h_objective, ?_⟩
  intro X hX h_tight i
  have h_cross := h_crossing_average X
  have h_cross_ge : ∀ j,
      (SnarkBounds.crossingCard G (M j).val X : ℝ) ≥ 1 := by
    intro j
    exact_mod_cast SnarkBounds.odd_crossing_ge_one G (M j) X hX
  have h_terms_nonneg : ∀ j,
      0 ≤ mass j * ((SnarkBounds.crossingCard G (M j).val X : ℝ) - 1) := by
    intro j
    exact mul_nonneg (le_of_lt (hmass_pos j)) (by linarith [h_cross_ge j])
  have h_sum_zero :
      (∑ j, mass j * ((SnarkBounds.crossingCard G (M j).val X : ℝ) - 1)) = 0 := by
    calc
      _ = (∑ j, mass j * (SnarkBounds.crossingCard G (M j).val X : ℝ)) -
            ∑ j, mass j := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = 0 := by rw [h_cross, hmass_total, h_tight]; ring
  have h_term_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h_terms_nonneg j)).mp
      h_sum_zero i (mem_univ i)
  rcases mul_eq_zero.mp h_term_zero with h_zero_weight | h_zero_gap
  · exact False.elim (ne_of_gt (hmass_pos i) h_zero_weight)
  · have h_cross_eq : (SnarkBounds.crossingCard G (M i).val X : ℝ) = 1 := by
      linarith
    exact_mod_cast h_cross_eq

/-- A real edge objective has a support matching at least as good as its average.
Every odd cut tight for `x` is crossed exactly once by this matching. The distribution is
an explicit hypothesis, so this result uses no decomposition axiom. -/
theorem real_matching_rounding {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℚ) (D : Cubic.Matching.RationalPMDistribution G x)
    (c : Sym2 V → ℝ) :
    ∃ M : Cubic.Matching.PerfectMatchingEdges G,
      (∑ e ∈ M.val, c e) ≥ ∑ e ∈ G.edgeFinset, c e * (x e : ℝ) ∧
      (∀ X : Finset V, Odd X.card →
        (∑ e ∈ SimpleGraph.edgeBoundary G X, x e) = 1 →
          SnarkBounds.crossingCard G M.val X = 1) := by
  classical
  let S := (Finset.univ : Finset (Cubic.Matching.PerfectMatchingEdges G)).filter
    (fun M => D.mass M > 0)
  have hS_nonempty : S.Nonempty := by
    by_contra h_empty
    rw [Finset.nonempty_iff_ne_empty, not_not] at h_empty
    have h_all_zero : ∀ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M = 0 := by
      intro M
      have h_not : M ∉ S := by rw [h_empty]; exact notMem_empty M
      simp only [S, mem_filter, mem_univ, true_and, not_lt] at h_not
      have h_ge := D.mass_nonneg M
      linarith
    have h_tot :
        (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M) = 0 := by
      calc
        _ = ∑ M : Cubic.Matching.PerfectMatchingEdges G, (0 : ℚ) :=
          Finset.sum_congr rfl (fun M _ => h_all_zero M)
        _ = 0 := Finset.sum_const_zero
    rw [D.total_mass] at h_tot
    norm_num at h_tot
  obtain ⟨M₀, hM₀_in, hM₀_max⟩ :=
    Finset.exists_max_image S (fun M => ∑ e ∈ M.val, c e) hS_nonempty
  have hM₀_pos : D.mass M₀ > 0 := (mem_filter.mp hM₀_in).2
  have h_total_real :
      (∑ M : Cubic.Matching.PerfectMatchingEdges G, (D.mass M : ℝ)) = 1 := by
    calc
      _ = ((∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M : ℚ) : ℝ) := by
        rw [← Rat.cast_sum]
      _ = 1 := by exact_mod_cast D.total_mass
  have h_avg_le :
      (∑ e ∈ G.edgeFinset, c e * (x e : ℝ)) ≤ ∑ e ∈ M₀.val, c e := by
    rw [← real_matching_average G x D c]
    have h_sum_S :
        (∑ M : Cubic.Matching.PerfectMatchingEdges G,
            (D.mass M : ℝ) * (∑ e ∈ M.val, c e)) =
          ∑ M ∈ S, (D.mass M : ℝ) * (∑ e ∈ M.val, c e) := by
      refine (Finset.sum_subset (subset_univ S) ?_).symm
      intro M _ hM_not
      have h_not_pos : ¬ D.mass M > 0 := by
        intro h_pos
        exact hM_not (mem_filter.mpr ⟨mem_univ M, h_pos⟩)
      have h_zero : D.mass M = 0 := by
        have h_nonneg := D.mass_nonneg M
        linarith
      rw [h_zero, Rat.cast_zero, zero_mul]
    rw [h_sum_S]
    have h_le_each : ∀ M ∈ S,
        (D.mass M : ℝ) * (∑ e ∈ M.val, c e) ≤
          (D.mass M : ℝ) * (∑ e ∈ M₀.val, c e) := by
      intro M hM
      have h_obj_le := hM₀_max M hM
      have h_mass_nonneg : 0 ≤ (D.mass M : ℝ) := by
        exact_mod_cast D.mass_nonneg M
      exact mul_le_mul_of_nonneg_left h_obj_le h_mass_nonneg
    have h_sum_le := Finset.sum_le_sum h_le_each
    have h_sum_factor :
        (∑ M ∈ S, (D.mass M : ℝ) * (∑ e ∈ M₀.val, c e)) =
          (∑ M ∈ S, (D.mass M : ℝ)) * (∑ e ∈ M₀.val, c e) := by
      rw [← Finset.sum_mul]
    have h_tot_S : (∑ M ∈ S, (D.mass M : ℝ)) = 1 := by
      have h_all :
          (∑ M : Cubic.Matching.PerfectMatchingEdges G, (D.mass M : ℝ)) =
            ∑ M ∈ S, (D.mass M : ℝ) := by
        refine (Finset.sum_subset (subset_univ S) ?_).symm
        intro M _ hM_not
        have h_not_pos : ¬ D.mass M > 0 := by
          intro h_pos
          exact hM_not (mem_filter.mpr ⟨mem_univ M, h_pos⟩)
        have h_zero : D.mass M = 0 := by
          have h_nonneg := D.mass_nonneg M
          linarith
        rw [h_zero, Rat.cast_zero]
      rw [← h_all]
      exact h_total_real
    rw [h_sum_factor, h_tot_S, one_mul] at h_sum_le
    exact h_sum_le
  refine ⟨M₀, h_avg_le, ?_⟩
  intro X hX h_tight
  exact SnarkBounds.tight_cut_support_crossing_one G x D X hX h_tight M₀ hM₀_pos

end SnarkBounds
