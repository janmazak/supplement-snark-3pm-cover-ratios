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

@[expose] public section


namespace SnarkBounds

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An edge finset F and a perfect matching M form a quelling pair when
    deleting their union leaves a bipartite graph. This is expressed directly
    by a bipartition of all vertices; isolated vertices may lie in either part. -/
def IsQuellingPair
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (M : Cubic.Matching.PerfectMatchingEdges G) : Prop :=
  ∃ A B : Finset V,
    (∀ v : V, v ∈ A ∨ v ∈ B) ∧
    Disjoint A B ∧
    (∀ e ∈ G.edgeFinset, e ∉ F → e ∉ M.val →
      ∃ u ∈ A, ∃ v ∈ B, e = s(u, v))

/-- Specialization of a quelling pair to two perfect matchings. -/
def IsQuellingPartner
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) : Prop :=
  IsQuellingPair G M1.val M2

/-- A rational probability distribution on perfect matchings supported only
    on quelling partners of a prescribed matching F. -/
structure QuellingDistribution
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Cubic.Matching.PerfectMatchingEdges G) where
  mass : Cubic.Matching.PerfectMatchingEdges G → ℚ
  mass_nonneg : ∀ M, 0 ≤ mass M
  total_mass : (∑ M : Cubic.Matching.PerfectMatchingEdges G, mass M) = 1
  support_quelling : ∀ M, 0 < mass M → IsQuellingPartner G F M

/-- A vector z is in the quelling polytope of F if it is the marginal of a
    rational quelling distribution for F. -/
def InQuellingPolytope
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Cubic.Matching.PerfectMatchingEdges G) (z : Sym2 V → ℚ) : Prop :=
  ∃ D : QuellingDistribution G F,
    ∀ e ∈ G.edgeFinset,
      (∑ M : Cubic.Matching.PerfectMatchingEdges G, (if e ∈ M.val then D.mass M else 0)) = z e

/-- Expected value of a linear objective over a quelling distribution equals the
    inner product with the marginal vector. -/
theorem quelling_distribution_expected_objective
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Cubic.Matching.PerfectMatchingEdges G) (D : QuellingDistribution G F)
    (c : Sym2 V → ℚ) :
    (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * objective c G M) =
      ∑ e ∈ G.edgeFinset, c e * (∑ M : Cubic.Matching.PerfectMatchingEdges G, (if e ∈ M.val then D.mass M else 0)) := by
  dsimp [objective]
  have h_swap : (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * (∑ e ∈ M.val, c e)) =
      ∑ M : Cubic.Matching.PerfectMatchingEdges G, ∑ e ∈ G.edgeFinset, (if e ∈ M.val then D.mass M * c e else 0) := by
    apply Finset.sum_congr rfl
    intro M _
    have h_sub : M.val ⊆ G.edgeFinset := M.property.1
    have h_filt : (∑ e ∈ M.val, c e) = ∑ e ∈ G.edgeFinset, (if e ∈ M.val then c e else 0) := by
      have : (∑ e ∈ G.edgeFinset, (if e ∈ M.val then c e else 0)) = (∑ e ∈ G.edgeFinset.filter (fun e => e ∈ M.val), c e) := by
        rw [Finset.sum_filter]
      have h_f : (G.edgeFinset.filter (fun e => e ∈ M.val)) = M.val := by
        ext e
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨h_sub h, h⟩⟩
      rw [this, h_f]
    rw [h_filt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  rw [h_swap, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc (∑ M : Cubic.Matching.PerfectMatchingEdges G, (if e ∈ M.val then D.mass M * c e else 0))
      = (∑ M : Cubic.Matching.PerfectMatchingEdges G, (if e ∈ M.val then D.mass M else 0) * c e) := by
        apply Finset.sum_congr rfl; intro M _; split_ifs <;> ring
    _ = (∑ M : Cubic.Matching.PerfectMatchingEdges G, (if e ∈ M.val then D.mass M else 0)) * c e := by
        rw [← Finset.sum_mul]
    _ = c e * (∑ M : Cubic.Matching.PerfectMatchingEdges G, (if e ∈ M.val then D.mass M else 0)) := by ring

/-- Membership in the quelling polytope implies existence of a quelling partner
    attaining at least the weighted objective. -/
theorem inQuellingPolytope_exists_quelling_partner_ge
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Cubic.Matching.PerfectMatchingEdges G) (z : Sym2 V → ℚ)
    (hz : InQuellingPolytope G F z) (c : Sym2 V → ℚ) :
    ∃ M : Cubic.Matching.PerfectMatchingEdges G,
      IsQuellingPartner G F M ∧
      objective c G M ≥ ∑ e ∈ G.edgeFinset, c e * z e := by
  obtain ⟨D, hD_marg⟩ := hz
  have h_exp := quelling_distribution_expected_objective G F D c
  have h_rhs : (∑ e ∈ G.edgeFinset, c e * (∑ M : Cubic.Matching.PerfectMatchingEdges G, (if e ∈ M.val then D.mass M else 0))) =
      ∑ e ∈ G.edgeFinset, c e * z e := by
    apply Finset.sum_congr rfl
    intro e he
    rw [hD_marg e he]
  rw [h_rhs] at h_exp
  let S : Finset (Cubic.Matching.PerfectMatchingEdges G) := (Finset.univ : Finset (Cubic.Matching.PerfectMatchingEdges G)).filter (fun M => 0 < D.mass M)
  have hS_nonempty : S.Nonempty := by
    by_contra h_empty
    rw [Finset.nonempty_iff_ne_empty, not_not] at h_empty
    have h_all_zero : ∀ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M = 0 := by
      intro M
      have h_not : M ∉ S := by rw [h_empty]; exact notMem_empty M
      simp only [S, mem_filter, mem_univ, true_and, not_lt] at h_not
      have h_ge0 := D.mass_nonneg M
      linarith
    have h_tot : (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M) = 0 := by
      calc (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M) = ∑ M : Cubic.Matching.PerfectMatchingEdges G, (0 : ℚ) := Finset.sum_congr rfl (fun M _ => h_all_zero M)
        _ = 0 := Finset.sum_const_zero
    have h_one := D.total_mass
    rw [h_tot] at h_one
    norm_num at h_one
  obtain ⟨M0, hM0_in, hM0_max⟩ := Finset.exists_max_image S (fun M => objective c G M) hS_nonempty
  have h_avg_le : (∑ e ∈ G.edgeFinset, c e * z e) ≤ objective c G M0 := by
    rw [← h_exp]
    have h_sum_S : (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * objective c G M) =
        ∑ M ∈ S, D.mass M * objective c G M := by
      refine (Finset.sum_subset (subset_univ S) ?_).symm
      intro M _ hM_not
      simp only [S, mem_filter, mem_univ, true_and, not_lt] at hM_not
      have h_zero : D.mass M = 0 := by
        have := D.mass_nonneg M
        linarith
      rw [h_zero, zero_mul]
    rw [h_sum_S]
    have h_le_each : ∀ M ∈ S, D.mass M * objective c G M ≤ D.mass M * objective c G M0 := by
      intro M hM
      have h_max := hM0_max M hM
      have h_m_pos : D.mass M ≥ 0 := le_of_lt (mem_filter.mp hM).2
      nlinarith
    have h_sum_factor : (∑ M ∈ S, D.mass M * objective c G M0) = (∑ M ∈ S, D.mass M) * objective c G M0 := by
      rw [← Finset.sum_mul]
    have h_tot_S : (∑ M ∈ S, D.mass M) = 1 := by
      have h1 : (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M) = ∑ M ∈ S, D.mass M := by
        refine (Finset.sum_subset (subset_univ S) ?_).symm
        intro M _ hM_not
        simp only [S, mem_filter, mem_univ, true_and, not_lt] at hM_not
        have h_zero : D.mass M = 0 := by
          have := D.mass_nonneg M; linarith
        exact h_zero
      rw [← h1, D.total_mass]
    calc (∑ M ∈ S, D.mass M * objective c G M)
      _ ≤ ∑ M ∈ S, D.mass M * objective c G M0 := Finset.sum_le_sum h_le_each
      _ = (∑ M ∈ S, D.mass M) * objective c G M0 := h_sum_factor
      _ = objective c G M0 := by rw [h_tot_S, one_mul]
  have hM0_pos : 0 < D.mass M0 := (mem_filter.mp hM0_in).2
  have h_quell := D.support_quelling M0 hM0_pos
  refine ⟨M0, h_quell, h_avg_le⟩

end SnarkBounds
