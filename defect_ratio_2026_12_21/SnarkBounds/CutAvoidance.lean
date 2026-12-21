module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching
public import SnarkBounds.Optimization
public import Cubic.Matching.External.Edmonds

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Work Package 3A: Rational PM Distribution and near-tight cut avoidance (lem:neartightavoidance).

/-- Expected crossing number of any edge set K under a PM distribution. -/
lemma expected_crossing_finset (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (D : Cubic.Matching.RationalPMDistribution G w) (K : Finset (Sym2 V))
    (hK : K ⊆ G.edgeFinset) :
    ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * ((M.val ∩ K).card : ℚ) = (∑ e ∈ K, w e) := by
  have h_swap : (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * ((M.val ∩ K).card : ℚ)) =
      ∑ M : Cubic.Matching.PerfectMatchingEdges G, ∑ e ∈ K, (if e ∈ M.val then D.mass M else 0) := by
    apply Finset.sum_congr rfl
    intro M _
    have h_filt : ((M.val ∩ K).card : ℚ) = ∑ e ∈ K, (if e ∈ M.val then (1 : ℚ) else 0) := by
      rw [inter_comm]
      have : (K ∩ M.val).card = ∑ e ∈ K ∩ M.val, (1:ℚ) := by
        simp only [sum_const, nsmul_eq_mul, mul_one]
      rw [this, ← Finset.sum_filter, filter_mem_eq_inter]
    rw [h_filt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  rw [h_swap, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  exact D.edge_marginal e (hK he)

/-- Expected cost of a matching under a PM distribution. -/
lemma expected_cost (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (D : Cubic.Matching.RationalPMDistribution G w) (c : Sym2 V → ℚ) :
    ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * (∑ e ∈ M.val, c e) = ∑ e ∈ G.edgeFinset, c e * w e := by
  have h_swap : (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * (∑ e ∈ M.val, c e)) =
      ∑ M : Cubic.Matching.PerfectMatchingEdges G, ∑ e ∈ G.edgeFinset, (if e ∈ M.val then D.mass M * c e else 0) := by
    apply Finset.sum_congr rfl
    intro M _
    have h_sub : M.val ⊆ G.edgeFinset := M.property.1
    have h_filt : (∑ e ∈ M.val, c e) = ∑ e ∈ G.edgeFinset, (if e ∈ M.val then c e else 0) := by
      have h_eq : (∑ e ∈ G.edgeFinset, (if e ∈ M.val then c e else 0)) = (∑ e ∈ G.edgeFinset.filter (fun e => e ∈ M.val), c e) := by
        rw [Finset.sum_filter]
      have h_f : (G.edgeFinset.filter (fun e => e ∈ M.val)) = M.val := by
        ext e; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h_sub h, h⟩⟩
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

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℚ) (hf : ∀ a, 0 ≤ f a) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h_add : (∑ x ∈ s ∪ t, f x) + (∑ x ∈ s ∩ t, f x) = (∑ x ∈ s, f x) + (∑ x ∈ t, f x) :=
    Finset.sum_union_inter
  have h_inter_nn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

/-- Union bound for nonnegative sums over biUnion. -/
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℚ) (hf : ∀ b, 0 ≤ f b) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h_union : (∑ x ∈ t a ∪ s.biUnion t, f x) ≤ (∑ x ∈ t a, f x) + (∑ x ∈ s.biUnion t, f x) := by
      exact sum_union_le_of_nonneg (t a) (s.biUnion t) f hf
    linarith

/-- Lemma 3.1 (lem:neartightavoidance, near-tight cut avoidance):
    For a rational PM distribution on a bridgeless cubic graph G, any collection of cuts
    K_i with thresholds s_i > 1 and total failure bound Theta < 1, and any nonnegative cost c,
    there exists a support matching M avoiding all forbidden cut sizes and satisfying the
    conditioned cost bound. -/
theorem near_tight_cut_avoidance
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (D : Cubic.Matching.RationalPMDistribution G w)
    (cuts : Finset (Finset (Sym2 V))) (h_cuts_sub : ∀ K ∈ cuts, K ⊆ G.edgeFinset)
    (s : Finset (Sym2 V) → ℚ) (hs : ∀ K ∈ cuts, s K > 1)
    (h_cuts_ge1 : ∀ K ∈ cuts, ∀ M : Cubic.Matching.PerfectMatchingEdges G, ((M.val ∩ K).card : ℚ) ≥ 1)
    (Theta : ℚ) (hTheta : Theta = ∑ K ∈ cuts, ((∑ e ∈ K, w e) - 1) / (s K - 1))
    (hTheta_lt : Theta < 1)
    (c : Sym2 V → ℚ) (hc_nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ c e) :
    ∃ M : Cubic.Matching.PerfectMatchingEdges G,
      D.mass M > 0 ∧
      (∀ K ∈ cuts, ((M.val ∩ K).card : ℚ) < s K) ∧
      (1 - Theta) * (∑ e ∈ M.val, c e) ≤ ∑ e ∈ G.edgeFinset, c e * w e := by
  classical
  -- Define bad matchings for each cut K
  let badSet (K : Finset (Sym2 V)) : Finset (Cubic.Matching.PerfectMatchingEdges G) :=
    (Finset.univ : Finset (Cubic.Matching.PerfectMatchingEdges G)).filter (fun M => ((M.val ∩ K).card : ℚ) ≥ s K)
  -- Markov inequality on (X_K - 1) for each cut K
  have h_markov : ∀ K ∈ cuts, (∑ M ∈ badSet K, D.mass M) ≤ ((∑ e ∈ K, w e) - 1) / (s K - 1) := by
    intro K hK
    have hsK_pos : s K - 1 > 0 := by linarith [hs K hK]
    have h_le_step : ∀ M ∈ badSet K, D.mass M ≤ D.mass M * (((M.val ∩ K).card : ℚ) - 1) / (s K - 1) := by
      intro M hM
      simp only [badSet, mem_filter, mem_univ, true_and] at hM
      have h_diff_ge : ((M.val ∩ K).card : ℚ) - 1 ≥ s K - 1 := by linarith
      have h_ratio_ge : (((M.val ∩ K).card : ℚ) - 1) / (s K - 1) ≥ 1 := by
        exact (one_le_div hsK_pos).mpr h_diff_ge
      have h_mass_nn : D.mass M ≥ 0 := D.mass_nonneg M
      calc D.mass M = D.mass M * 1 := (mul_one (D.mass M)).symm
        _ ≤ D.mass M * ((((M.val ∩ K).card : ℚ) - 1) / (s K - 1)) := mul_le_mul_of_nonneg_left h_ratio_ge h_mass_nn
        _ = D.mass M * (((M.val ∩ K).card : ℚ) - 1) / (s K - 1) := by ring
    have h_sum_bad_le : (∑ M ∈ badSet K, D.mass M) ≤
        ∑ M ∈ badSet K, (D.mass M * (((M.val ∩ K).card : ℚ) - 1) / (s K - 1)) :=
      Finset.sum_le_sum h_le_step
    have h_all_term_nn : ∀ M : Cubic.Matching.PerfectMatchingEdges G, 0 ≤ D.mass M * (((M.val ∩ K).card : ℚ) - 1) / (s K - 1) := by
      intro M
      have h1 : ((M.val ∩ K).card : ℚ) - 1 ≥ 0 := by linarith [h_cuts_ge1 K hK M]
      have h2 : 0 ≤ D.mass M * (((M.val ∩ K).card : ℚ) - 1) := mul_nonneg (D.mass_nonneg M) h1
      exact div_nonneg h2 (le_of_lt hsK_pos)
    have h_bad_le_univ : (∑ M ∈ badSet K, (D.mass M * (((M.val ∩ K).card : ℚ) - 1) / (s K - 1))) ≤
        ∑ M : Cubic.Matching.PerfectMatchingEdges G, (D.mass M * (((M.val ∩ K).card : ℚ) - 1) / (s K - 1)) := by
      refine Finset.sum_le_univ_sum_of_nonneg (fun M => h_all_term_nn M)
    have h_exp_K := expected_crossing_finset G w D K (h_cuts_sub K hK)
    have h_univ_val : (∑ M : Cubic.Matching.PerfectMatchingEdges G, (D.mass M * (((M.val ∩ K).card : ℚ) - 1) / (s K - 1))) =
        ((∑ e ∈ K, w e) - 1) / (s K - 1) := by
      calc (∑ M : Cubic.Matching.PerfectMatchingEdges G, (D.mass M * (((M.val ∩ K).card : ℚ) - 1) / (s K - 1)))
          = (∑ M : Cubic.Matching.PerfectMatchingEdges G, (D.mass M * (((M.val ∩ K).card : ℚ) - 1))) / (s K - 1) := by
            rw [← Finset.sum_div]
        _ = ((∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * ((M.val ∩ K).card : ℚ)) - ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M) / (s K - 1) := by
            congr 1; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro M _; ring
        _ = ((∑ e ∈ K, w e) - 1) / (s K - 1) := by rw [h_exp_K, D.total_mass]
    linarith
  -- Union of bad matchings
  let allBad : Finset (Cubic.Matching.PerfectMatchingEdges G) := cuts.biUnion badSet
  have h_union_bound : (∑ M ∈ allBad, D.mass M) ≤ Theta := by
    rw [hTheta]
    calc (∑ M ∈ allBad, D.mass M)
        ≤ ∑ K ∈ cuts, (∑ M ∈ badSet K, D.mass M) := by
          exact sum_biUnion_le_of_nonneg cuts badSet D.mass (fun M => D.mass_nonneg M)
      _ ≤ ∑ K ∈ cuts, (((∑ e ∈ K, w e) - 1) / (s K - 1)) := Finset.sum_le_sum h_markov
  -- Good matchings in support
  let goodSet : Finset (Cubic.Matching.PerfectMatchingEdges G) :=
    (Finset.univ : Finset (Cubic.Matching.PerfectMatchingEdges G)).filter (fun M => D.mass M > 0 ∧ M ∉ allBad)
  have h_tot_split : (∑ M ∈ goodSet, D.mass M) + (∑ M ∈ allBad, D.mass M) = 1 := by
    have h_disj : Disjoint goodSet allBad := by
      rw [Finset.disjoint_left]
      intro M hM_good hM_bad
      simp only [goodSet, mem_filter] at hM_good
      exact hM_good.2.2 hM_bad
    calc (∑ M ∈ goodSet, D.mass M) + (∑ M ∈ allBad, D.mass M)
        = ∑ M ∈ goodSet ∪ allBad, D.mass M := (Finset.sum_union h_disj).symm
      _ = ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M := by
          refine Finset.sum_subset (subset_univ _) ?_
          intro M _ hM_not
          have hM_not_good : M ∉ goodSet := fun h => hM_not (mem_union_left _ h)
          have hM_not_bad : M ∉ allBad := fun h => hM_not (mem_union_right _ h)
          simp only [goodSet, mem_filter, mem_univ, true_and] at hM_not_good
          have h_not_pos : ¬(D.mass M > 0) := fun h_pos => hM_not_good ⟨h_pos, hM_not_bad⟩
          have h_ge0 := D.mass_nonneg M
          linarith
      _ = 1 := D.total_mass
  have h_good_mass : 1 - Theta ≤ ∑ M ∈ goodSet, D.mass M := by
    linarith [h_tot_split, h_union_bound]
  have h_good_nonempty : goodSet.Nonempty := by
    by_contra h_not_nonempty
    have h_eq_empty : goodSet = ∅ := Finset.not_nonempty_iff_eq_empty.mp h_not_nonempty
    have h_sum_zero : (∑ M ∈ goodSet, D.mass M) = 0 := by rw [h_eq_empty, sum_empty]
    linarith [h_good_mass, hTheta_lt, h_sum_zero]
  -- Cost function on M
  let cost (M : Cubic.Matching.PerfectMatchingEdges G) : ℚ := ∑ e ∈ M.val, c e
  have h_cost_nonneg : ∀ M : Cubic.Matching.PerfectMatchingEdges G, cost M ≥ 0 := by
    intro M
    dsimp [cost]
    refine Finset.sum_nonneg (fun e he => hc_nonneg e (M.property.1 he))
  -- Pick matching in goodSet minimizing cost
  obtain ⟨M0, hM0_in, hM0_min⟩ := Finset.exists_min_image goodSet cost h_good_nonempty
  simp only [goodSet, mem_filter, mem_univ, true_and] at hM0_in
  have hM0_pos : D.mass M0 > 0 := hM0_in.1
  have hM0_not_bad : M0 ∉ allBad := hM0_in.2
  have hM0_avoid : ∀ K ∈ cuts, ((M0.val ∩ K).card : ℚ) < s K := by
    intro K hK
    by_contra h_not_lt
    have h_ge : ((M0.val ∩ K).card : ℚ) ≥ s K := not_lt.mp h_not_lt
    have h_in_badK : M0 ∈ badSet K := by
      simp only [badSet, mem_filter, mem_univ, true_and]; exact h_ge
    have h_in_allBad : M0 ∈ allBad := by
      simp only [allBad, mem_biUnion]; exact ⟨K, hK, h_in_badK⟩
    exact hM0_not_bad h_in_allBad
  have h_cost_bound : (1 - Theta) * (∑ e ∈ M0.val, c e) ≤ ∑ e ∈ G.edgeFinset, c e * w e := by
    have h_exp_c := expected_cost G w D c
    have h_sum_good_le : (∑ M ∈ goodSet, D.mass M * cost M0) ≤ ∑ M ∈ goodSet, D.mass M * cost M := by
      apply Finset.sum_le_sum
      intro M hM
      have h_m_pos : D.mass M ≥ 0 := le_of_lt (mem_filter.mp hM).2.1
      exact mul_le_mul_of_nonneg_left (hM0_min M hM) h_m_pos
    have h_factor : (∑ M ∈ goodSet, D.mass M * cost M0) = (∑ M ∈ goodSet, D.mass M) * cost M0 := by
      rw [← Finset.sum_mul]
    have h_good_le_univ : (∑ M ∈ goodSet, D.mass M * cost M) ≤ ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * cost M := by
      refine Finset.sum_le_univ_sum_of_nonneg (fun M => mul_nonneg (D.mass_nonneg M) (h_cost_nonneg M))
    dsimp [cost] at h_factor h_sum_good_le h_good_le_univ
    calc (1 - Theta) * (∑ e ∈ M0.val, c e)
        ≤ (∑ M ∈ goodSet, D.mass M) * (∑ e ∈ M0.val, c e) := by
          refine mul_le_mul_of_nonneg_right h_good_mass (h_cost_nonneg M0)
      _ = ∑ M ∈ goodSet, D.mass M * (∑ e ∈ M0.val, c e) := h_factor.symm
      _ ≤ ∑ M ∈ goodSet, D.mass M * (∑ e ∈ M.val, c e) := h_sum_good_le
      _ ≤ ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * (∑ e ∈ M.val, c e) := h_good_le_univ
      _ = ∑ e ∈ G.edgeFinset, c e * w e := h_exp_c
  exact ⟨M0, hM0_pos, hM0_avoid, h_cost_bound⟩

lemma expected_overlap_kkn_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 : Cubic.Matching.PerfectMatchingEdges G) :
    (∑ _ ∈ M1.val, (1 : ℚ) / 5) = (Fintype.card V : ℚ) / 10 := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have hM1 := matching_card_eq G M1
  have h_q : (2 : ℚ) * (M1.val.card : ℚ) = (Fintype.card V : ℚ) := by exact_mod_cast hM1
  linarith

/-- Tight cuts are crossed exactly once by every matching in the support of a rational PM distribution. -/
lemma support_matching_tight_cut_eq_one
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (D : Cubic.Matching.RationalPMDistribution G w)
    (S : Finset (Sym2 V)) (hS_sub : S ⊆ G.edgeFinset)
    (hwS : (∑ e ∈ S, w e) = 1)
    (h_ge1 : ∀ M : Cubic.Matching.PerfectMatchingEdges G, ((M.val ∩ S).card : ℚ) ≥ 1)
    (M0 : Cubic.Matching.PerfectMatchingEdges G) (hM0_pos : D.mass M0 > 0) :
    ((M0.val ∩ S).card : ℚ) = 1 := by
  classical
  have h_exp := expected_crossing_finset G w D S hS_sub
  rw [hwS] at h_exp
  by_contra h_ne
  have h_gt : ((M0.val ∩ S).card : ℚ) > 1 := by
    have h_ge := h_ge1 M0
    exact lt_of_le_of_ne h_ge (Ne.symm h_ne)
  have h_add := Finset.sum_erase_add (a := M0) (s := Finset.univ) (f := fun M => D.mass M * ((M.val ∩ S).card : ℚ)) (Finset.mem_univ M0)
  have h_split : (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * ((M.val ∩ S).card : ℚ)) =
      (D.mass M0 * ((M0.val ∩ S).card : ℚ)) +
        ∑ M ∈ (Finset.univ : Finset (Cubic.Matching.PerfectMatchingEdges G)).erase M0, D.mass M * ((M.val ∩ S).card : ℚ) := by
    rw [← h_add, add_comm]
  have h_rest_ge : (∑ M ∈ (Finset.univ : Finset (Cubic.Matching.PerfectMatchingEdges G)).erase M0, D.mass M * ((M.val ∩ S).card : ℚ)) ≥
      ∑ M ∈ (Finset.univ : Finset (Cubic.Matching.PerfectMatchingEdges G)).erase M0, D.mass M := by
    apply Finset.sum_le_sum
    intro M _
    have h_ge := h_ge1 M
    have h_nn := D.mass_nonneg M
    calc D.mass M = D.mass M * 1 := (mul_one (D.mass M)).symm
      _ ≤ D.mass M * ((M.val ∩ S).card : ℚ) := mul_le_mul_of_nonneg_left h_ge h_nn
  have h_tot : (∑ M ∈ (Finset.univ : Finset (Cubic.Matching.PerfectMatchingEdges G)).erase M0, D.mass M) = 1 - D.mass M0 := by
    have h_add2 := Finset.sum_erase_add (a := M0) (s := Finset.univ) (f := D.mass) (Finset.mem_univ M0)
    have h_tm := D.total_mass
    linarith
  have h_gt_one : (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * ((M.val ∩ S).card : ℚ)) > 1 := by
    rw [h_split]
    have h_term1 : D.mass M0 * ((M0.val ∩ S).card : ℚ) > D.mass M0 * 1 :=
      mul_lt_mul_of_pos_left h_gt hM0_pos
    rw [mul_one] at h_term1
    linarith
  linarith

end SnarkBounds
