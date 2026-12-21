module

public import SnarkBounds.CC4RegionEstimates
public import SnarkBounds.CC4BranchPartition

@[expose] public section

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (F : PerfectMatchingEdges G)
variable (T : SimpleGraph ↥(cc4Regions G F)) (R : ↥(cc4Regions G F))

/-- A matching edge contributes once at the boundary of R, twice between
different branches and zero times within any one part. -/
private theorem branch_occurrences (side : V → ↥(cc4Regions G F))
    (hr : ∀ x, x ∈ R.val ↔ side x = R)
    (hn : ∀ x, T.Adj R (side x) ↔ x ∉ R.val)
    (hb : ∀ i, T.Adj R i → ∀ x, x ∈ cc4Branch T R i ↔ side x = i)
    (e : Sym2 V) (he : e ∈ F.val) :
    (∑ i ∈ T.neighborFinset R, if e ∈ edgeBoundary G (cc4Branch T R i) then 1 else 0) =
      (if e ∈ edgeBoundary G R.val then 1 else 0) +
      (if e ∈ cc4Through G F T R then 2 else 0) := by
  obtain ⟨x, y, rfl⟩ := sym2_exists e
  have ha : G.Adj x y := mem_edgeFinset.mp (F.property.1 he)
  have ht : s(x,y) ∈ cc4Through G F T R ↔
      x ∉ R.val ∧ y ∉ R.val ∧ side x ≠ side y := by
    constructor
    · intro h
      obtain ⟨i, j, hi, hj, hij, a, ax, b, by', ai, bj⟩ := (mem_filter.mp h).2
      have ea := (hb i hi a).mp ai
      have eb := (hb j hj b).mp bj
      have na := (hn a).mp (ea.symm ▸ hi)
      have nb := (hn b).mp (eb.symm ▸ hj)
      have ne : side a ≠ side b := by rw [ea, eb]; exact hij
      rcases Sym2.mem_iff.mp ax with rfl | rfl <;>
        rcases Sym2.mem_iff.mp by' with rfl | rfl <;>
        first | exact (ne rfl).elim | exact ⟨na, nb, ne⟩ | exact ⟨nb, na, ne.symm⟩
    · rintro ⟨nx, ny, ne⟩
      have hi := (hn x).mpr nx
      have hj := (hn y).mpr ny
      exact mem_filter.mpr ⟨he, side x, side y, hi, hj, ne, x, by simp, y, by simp,
        (hb _ hi x).mpr rfl, (hb _ hj y).mpr rfl⟩
  simp only [ht, mem_edgeBoundary_mk_iff G R.val, ha, true_and]
  by_cases eq : side x = side y
  · have same : x ∈ R.val ↔ y ∈ R.val := by rw [hr, hr, eq]
    rw [sum_eq_zero]
    · simp [eq, same]
    · intro i hi
      have ha' := (T.mem_neighborFinset R i).mp hi
      simp [mem_edgeBoundary_mk_iff, hb i ha', eq]
  have hsum : (∑ i ∈ T.neighborFinset R,
        if s(x,y) ∈ edgeBoundary G (cc4Branch T R i) then 1 else 0) =
      ∑ i ∈ T.neighborFinset R, ((if side x = i then 1 else 0) +
        (if side y = i then 1 else 0)) := by
    apply sum_congr rfl
    intro i hi
    have ha' := (T.mem_neighborFinset R i).mp hi
    simp only [mem_edgeBoundary_mk_iff, hb i ha']
    by_cases ex : side x = i
    · subst i
      simp [Ne.symm eq, ha]
    · simp [ex, ha]
  rw [hsum, sum_add_distrib, sum_ite_eq, sum_ite_eq]
  simp only [mem_neighborFinset, hn]
  by_cases hx : x ∈ R.val <;> by_cases hy : y ∈ R.val <;> simp [hx, hy, eq]

/-- Count the matching endpoints in R, then count the appearances of
the same edges in the five-cuts at R. -/
private theorem count_branches (ht : CC4Displays G F T)
    (side : V → ↥(cc4Regions G F))
    (hr : ∀ x, x ∈ R.val ↔ side x = R)
    (hn : ∀ x, T.Adj R (side x) ↔ x ∉ R.val)
    (hb : ∀ i, T.Adj R i → ∀ x, x ∈ cc4Branch T R i ↔ side x = i) :
    5 * T.degree R + 2 * (cc4LocalEdges G F R).card =
      R.val.card + 2 * (cc4Through G F T R).card := by
  have count (A : Finset (Sym2 V)) (ha : A ⊆ F.val) (k : ℕ) :
      k * A.card = ∑ e ∈ F.val, if e ∈ A then k else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ha, sum_const, smul_eq_mul, mul_comm]
  have deg : 5 * T.degree R =
      ∑ e ∈ F.val, ∑ i ∈ T.neighborFinset R,
        if e ∈ edgeBoundary G (cc4Branch T R i) then 1 else 0 := by
    rw [sum_comm]
    have eq (i) (hi : i ∈ T.neighborFinset R) :
        (∑ e ∈ F.val, if e ∈ edgeBoundary G (cc4Branch T R i) then 1 else 0) = 5 := by
      obtain ⟨hc, hs⟩ := (mem_filter.mp (ht.2 R i ((T.mem_neighborFinset R i).mp hi))).2
      rw [← count _ hs, hc, one_mul]
    rw [sum_congr rfl eq, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, mul_comm]
  have verts : R.val.card = ∑ e ∈ F.val,
      if e ∈ internalEdges G R.val then 2 else if e ∈ edgeBoundary G R.val then 1 else 0 := by
    have eq (v : V) : (∑ e ∈ F.val, if v ∈ e then 1 else 0) = 1 := by
      rw [← filter_card_eq_sum_ite]
      exact F.property.2 v
    rw [← sum_congr (s₁ := F.val) rfl
      (fun e he => edge_endpoints_in_set G e (F.property.1 he) R.val), sum_comm]
    simp only [eq, sum_const, smul_eq_mul, mul_one]
  rw [deg, verts, count _ (show cc4LocalEdges G F R ⊆ F.val from inter_subset_left),
    count _ (show cc4Through G F T R ⊆ F.val from filter_subset _ _),
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  rw [branch_occurrences G F T R side hr hn hb e he]
  by_cases hi : e ∈ internalEdges G R.val
  · have hnot := disjoint_left.mp (disjoint_internal_boundary G R.val) hi
    simp [cc4LocalEdges, hi, he, hnot, add_comm]
  · simp [cc4LocalEdges, hi]

private theorem incidence_of_partition (ht : CC4Displays G F T)
    (hout : ∀ i, T.Adj R i → Disjoint R.val (cc4Branch T R i))
    (hdis : ∀ i j, T.Adj R i → T.Adj R j → i ≠ j →
      Disjoint (cc4Branch T R i) (cc4Branch T R j))
    (hcov : ∀ x ∉ R.val, ∃ i, T.Adj R i ∧ x ∈ cc4Branch T R i) :
    5 * T.degree R + 2 * (cc4LocalEdges G F R).card =
      R.val.card + 2 * (cc4Through G F T R).card := by
  have assign (x : V) : ∃ i, (x ∈ R.val ↔ i = R) ∧ (T.Adj R i ↔ x ∉ R.val) ∧
      (∀ j, T.Adj R j → (x ∈ cc4Branch T R j ↔ i = j)) := by
    by_cases hx : x ∈ R.val
    · refine ⟨R, iff_of_true hx rfl, iff_of_false (fun h => h.ne rfl) (not_not.mpr hx), ?_⟩
      exact fun j hj => iff_of_false (disjoint_left.mp (hout j hj) hx) hj.ne
    obtain ⟨i, hi, hxi⟩ := hcov x hx
    refine ⟨i, iff_of_false hx hi.ne.symm, iff_of_true hi hx, fun j hj => ?_⟩
    exact ⟨fun hxj => by_contra fun ne => disjoint_left.mp (hdis i j hi hj ne) hxi hxj,
      fun he => he ▸ hxi⟩
  choose side h using assign
  exact count_branches G F T R ht side (fun x => (h x).1) (fun x => (h x).2.1)
    (fun i hi x => (h x).2.2 i hi)

/-- The incidence identity used in both region lemmas, for every tree displaying five-cuts. -/
theorem cc4_region_incidence : CC4RegionSteps G F := by
  constructor
  intro T ht R
  exact incidence_of_partition G F T R ht (cc4_node_outside_branch T ht.1 R)
    (cc4_branches_disjoint T ht.1 R) (cc4_branch_cover T ht.1 R)

/-- Lemma 10. For every tree of regions with at least two nodes,
move |Q| and the constant two across the inequality to avoid truncated subtraction. -/
theorem cc4_region_count (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    [Nontrivial ↥(cc4Regions G F)] (ht : CC4Displays G F T) :
    Fintype.card ↥(cc4Regions G F) + 2 ≤ (cc4EvenTwoRegions G F T).card +
      2 * ((cc4Internal G F).card + (cc4Pentagons G F).card) :=
  cc4_region_count_of_steps G F hC hc T ht (cc4_region_incidence G F)

/-- Lemma 11, using a tree of regions as supplied by Lemma 9. -/
theorem cc4_region_bound_of_tree (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (tree : Nonempty V → ∃ T : SimpleGraph ↥(cc4Regions G F), CC4Displays G F T) :
    Fintype.card V ≤ 4 * (5 * (cc4Pentagons G F).card) +
      22 * (cc4Internal G F).card + (cc4EvenVertices G F).card :=
  cc4_region_bound_of_steps G F hC hc tree (cc4_region_incidence G F)

end SnarkBounds
