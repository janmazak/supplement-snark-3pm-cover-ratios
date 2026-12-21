module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

/-- Expected objective of a rational PM distribution equals the fractional objective. -/
lemma expected_objective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (D : Cubic.Matching.RationalPMDistribution G w) (c : Sym2 V → ℚ) :
    ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * objective c G M = ∑ e ∈ G.edgeFinset, c e * w e := by
  dsimp [objective]
  have h_swap : (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * (∑ e ∈ M.val, c e)) =
      ∑ M : Cubic.Matching.PerfectMatchingEdges G, ∑ e ∈ G.edgeFinset, (if e ∈ M.val then D.mass M * c e else 0) := by
    apply Finset.sum_congr rfl
    intro M _
    have h_sub : M.val ⊆ G.edgeFinset := M.property.1
    have h_filt : (∑ e ∈ M.val, c e) = ∑ e ∈ G.edgeFinset, (if e ∈ M.val then c e else 0) := by
      have h_eq : (∑ e ∈ G.edgeFinset, (if e ∈ M.val then c e else 0)) = (∑ e ∈ G.edgeFinset.filter (fun e => e ∈ M.val), c e) := by
        rw [Finset.sum_filter]
      have h_f : (G.edgeFinset.filter (fun e => e ∈ M.val)) = M.val := by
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
  have h_marginal := D.edge_marginal e he
  calc (∑ M : Cubic.Matching.PerfectMatchingEdges G, (if e ∈ M.val then D.mass M * c e else 0))
      = (∑ M : Cubic.Matching.PerfectMatchingEdges G, (if e ∈ M.val then D.mass M else 0) * c e) := by
        apply Finset.sum_congr rfl; intro M _; split_ifs <;> ring
    _ = (∑ M : Cubic.Matching.PerfectMatchingEdges G, (if e ∈ M.val then D.mass M else 0)) * c e := by
        rw [← Finset.sum_mul]
    _ = w e * c e := by rw [h_marginal]
    _ = c e * w e := by ring

/-- Expected crossing number of a boundary equals its fractional weight. -/
lemma expected_crossing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (D : Cubic.Matching.RationalPMDistribution G w) (X : Finset V) :
    ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * (crossingCard G M.val X : ℚ) = (∑ e ∈ (SimpleGraph.edgeBoundary G X), w e) := by
  dsimp [crossingCard]
  have h_swap : (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * ((M.val ∩ SimpleGraph.edgeBoundary G X).card : ℚ)) =
      ∑ M : Cubic.Matching.PerfectMatchingEdges G, ∑ e ∈ SimpleGraph.edgeBoundary G X, (if e ∈ M.val then D.mass M else 0) := by
    apply Finset.sum_congr rfl
    intro M _
    have h_filt : ((M.val ∩ SimpleGraph.edgeBoundary G X).card : ℚ) = ∑ e ∈ SimpleGraph.edgeBoundary G X, (if e ∈ M.val then (1 : ℚ) else 0) := by
      rw [inter_comm]
      have : (SimpleGraph.edgeBoundary G X ∩ M.val).card = ∑ e ∈ SimpleGraph.edgeBoundary G X ∩ M.val, (1:ℚ) := by
        simp only [sum_const, nsmul_eq_mul, mul_one]
      rw [this, ← Finset.sum_filter, filter_mem_eq_inter]
    rw [h_filt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  rw [h_swap, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have heG : e ∈ G.edgeFinset := (mem_filter.mp he).1
  exact D.edge_marginal e heG

lemma odd_crossing_ge_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Cubic.Matching.PerfectMatchingEdges G) (X : Finset V) (hX : Odd X.card) :
    crossingCard G M.val X ≥ 1 := by
  have h_par := matching_crossing_parity G M X
  have h_odd : X.card % 2 = 1 := Nat.odd_iff.mp hX
  rw [h_odd] at h_par
  omega

lemma tight_cut_support_crossing_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (D : Cubic.Matching.RationalPMDistribution G w) (X : Finset V) (hX : Odd X.card)
    (h_tight : (∑ e ∈ (SimpleGraph.edgeBoundary G X), w e) = 1) (M : Cubic.Matching.PerfectMatchingEdges G) (hM_pos : D.mass M > 0) :
    crossingCard G M.val X = 1 := by
  have h_exp := expected_crossing G w D X
  have h_ge1 : ∀ M' : Cubic.Matching.PerfectMatchingEdges G, (crossingCard G M'.val X : ℚ) ≥ 1 := by
    intro M'; have := odd_crossing_ge_one G M' X hX; exact_mod_cast this
  have h_term_nonneg : ∀ M' : Cubic.Matching.PerfectMatchingEdges G, 0 ≤ D.mass M' * ((crossingCard G M'.val X : ℚ) - 1) := by
    intro M'; exact mul_nonneg (D.mass_nonneg M') (by linarith [h_ge1 M'])
  have h_sum_zero : ∑ M' : Cubic.Matching.PerfectMatchingEdges G, D.mass M' * ((crossingCard G M'.val X : ℚ) - 1) = 0 := by
    calc ∑ M' : Cubic.Matching.PerfectMatchingEdges G, D.mass M' * ((crossingCard G M'.val X : ℚ) - 1)
        = (∑ M' : Cubic.Matching.PerfectMatchingEdges G, D.mass M' * (crossingCard G M'.val X : ℚ)) - ∑ M' : Cubic.Matching.PerfectMatchingEdges G, D.mass M' := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro M' _; ring
      _ = (∑ e ∈ (SimpleGraph.edgeBoundary G X), w e) - 1 := by rw [h_exp, D.total_mass]
      _ = 0 := by rw [h_tight, sub_self]
  have h_each_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun M' _ => h_term_nonneg M')).mp h_sum_zero M (mem_univ M)
  have h_diff_zero : (crossingCard G M.val X : ℚ) - 1 = 0 := by
    cases mul_eq_zero.mp h_each_zero with
    | inl h => linarith
    | inr h => exact h
  exact_mod_cast (by linarith : (crossingCard G M.val X : ℚ) = 1)

/-- Edmonds' weighted rounding with tight boundaries (derived from edmonds_rational_decomposition). -/
theorem edmonds_weighted_rounding {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (hw : Cubic.Matching.IsFractionalPerfectMatching G w)
    (c : Sym2 V → ℚ) :
    ∃ M : Cubic.Matching.PerfectMatchingEdges G,
      (objective c G M ≥ ∑ e ∈ G.edgeFinset, c e * w e) ∧
      (∀ X : Finset V, Odd X.card → (∑ e ∈ (SimpleGraph.edgeBoundary G X), w e) = 1 → crossingCard G M.val X = 1) := by
  classical
  set D := Cubic.Matching.External.edmonds_rational_decomposition G w hw
  have h_exp := expected_objective G w D c
  -- Support of D is nonempty
  set S := (Finset.univ : Finset (Cubic.Matching.PerfectMatchingEdges G)).filter (fun M => D.mass M > 0) with hS_def
  have hS_nonempty : S.Nonempty := by
    by_contra h_empty
    rw [Finset.nonempty_iff_ne_empty, not_not] at h_empty
    have h_all_zero : ∀ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M = 0 := by
      intro M
      have h_not : M ∉ S := by rw [h_empty]; exact notMem_empty M
      simp only [hS_def, mem_filter, mem_univ, true_and, not_lt] at h_not
      have h_ge := D.mass_nonneg M
      linarith
    have h_tot : ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M = 0 := by
      calc ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M = ∑ M : Cubic.Matching.PerfectMatchingEdges G, (0 : ℚ) := Finset.sum_congr rfl (fun M _ => h_all_zero M)
        _ = 0 := Finset.sum_const_zero
    rw [D.total_mass] at h_tot
    norm_num at h_tot
  -- Let M0 be the matching in S maximizing objective c G
  obtain ⟨M0, hM0_in, hM0_max⟩ := Finset.exists_max_image S (fun M => objective c G M) hS_nonempty
  have hM0_pos : D.mass M0 > 0 := (mem_filter.mp hM0_in).2
  have h_avg_le : ∑ e ∈ G.edgeFinset, c e * w e ≤ objective c G M0 := by
    rw [← h_exp]
    have h_sum_S : (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * objective c G M) =
        ∑ M ∈ S, D.mass M * objective c G M := by
      refine (Finset.sum_subset (subset_univ S) ?_).symm
      intro M _ hM_not
      simp only [hS_def, mem_filter, mem_univ, true_and, not_lt] at hM_not
      have h_nn := D.mass_nonneg M
      have : D.mass M = 0 := by linarith
      rw [this, zero_mul]
    rw [h_sum_S]
    have h_le_each : ∀ M ∈ S, D.mass M * objective c G M ≤ D.mass M * objective c G M0 := by
      intro M hM
      have h_obj_le := hM0_max M hM
      have h_m_pos : D.mass M ≥ 0 := le_of_lt (mem_filter.mp hM).2
      exact mul_le_mul_of_nonneg_left h_obj_le h_m_pos
    have h_sum_le := Finset.sum_le_sum h_le_each
    have h_sum_factor : (∑ M ∈ S, D.mass M * objective c G M0) = (∑ M ∈ S, D.mass M) * objective c G M0 := by
      rw [← Finset.sum_mul]
    have h_tot_S : (∑ M ∈ S, D.mass M) = 1 := by
      have h1 : (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M) = ∑ M ∈ S, D.mass M := by
        refine (Finset.sum_subset (subset_univ S) ?_).symm
        intro M _ hM_not
        simp only [hS_def, mem_filter, mem_univ, true_and, not_lt] at hM_not
        have := D.mass_nonneg M
        linarith
      rw [← h1, D.total_mass]
    rw [h_sum_factor, h_tot_S, one_mul] at h_sum_le
    exact h_sum_le
  refine ⟨M0, h_avg_le, ?_⟩
  intro X hX h_tight
  exact tight_cut_support_crossing_one G w D X hX h_tight M0 hM0_pos

end SnarkBounds
