module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Tauto
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching
public import SnarkBounds.EdmondsAxiom
public import SnarkBounds.Arithmetic
public import SnarkBounds.KKNPair
public import SnarkBounds.NoCyclicFive
public import SnarkBounds.CyclePacking
public import SnarkBounds.StructuralBoundary
public import SnarkBounds.ForestShore
public import Cubic.Matching.External.Edmonds

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A certified even-cycle packing on a subgraph of G:
    a 2-regular edge set whose connected components alternate between two matchings,
    forming a vertex-disjoint collection of even cycles. -/
structure EvenCyclePacking (G : SimpleGraph V) [DecidableRel G.Adj] where
  edges : Finset (Sym2 V)
  support : Finset V
  edges_sub : edges ⊆ G.edgeFinset
  support_eq : support = Finset.univ.filter (fun v => ∃ e ∈ edges, v ∈ e)
  degree_two : ∀ v ∈ support, (edges.filter (fun e => v ∈ e)).card = 2
  degree_zero : ∀ v ∉ support, (edges.filter (fun e => v ∈ e)).card = 0
  alternating : ∃ (M1 M2 : Cubic.Matching.PerfectMatchingEdges G),
    (∀ v ∈ support, ((edges ∩ M1.val).filter (fun e => v ∈ e)).card = 1) ∧
    (∀ v ∈ support, ((edges ∩ M2.val).filter (fun e => v ∈ e)).card = 1)

/-- Construction of an EvenCyclePacking from the symmetric difference of two perfect matchings. -/
def evenCyclePackingOfMatchings (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) : EvenCyclePacking G where
  edges := matchingSymmDiff G M1 M2
  support := symmDiffSupport G M1 M2
  edges_sub := by
    dsimp [matchingSymmDiff]
    intro e he
    simp only [mem_union, mem_sdiff] at he
    rcases he with ⟨he1, _⟩ | ⟨he2, _⟩
    · exact M1.property.1 he1
    · exact M2.property.1 he2
  support_eq := rfl
  degree_two := by
    intro v hv
    dsimp [symmDiffSupport] at hv
    simp only [mem_filter, mem_univ, true_and] at hv
    obtain ⟨e0, he0, hve0⟩ := hv
    obtain ⟨e1, he1⟩ : ∃ e1, (M1.val.filter (fun e => v ∈ e)) = {e1} := by
      have := M1.property.2 v; rw [card_eq_one] at this; exact this
    obtain ⟨e2, he2⟩ : ∃ e2, (M2.val.filter (fun e => v ∈ e)) = {e2} := by
      have := M2.property.2 v; rw [card_eq_one] at this; exact this
    have he1_in : e1 ∈ M1.val ∧ v ∈ e1 := by
      have : e1 ∈ {e1} := mem_singleton_self e1; rw [← he1] at this; exact mem_filter.mp this
    have he2_in : e2 ∈ M2.val ∧ v ∈ e2 := by
      have : e2 ∈ {e2} := mem_singleton_self e2; rw [← he2] at this; exact mem_filter.mp this
    have he12_ne : e1 ≠ e2 := by
      dsimp [matchingSymmDiff] at he0
      simp only [mem_union, mem_sdiff] at he0
      rcases he0 with ⟨he0M1, he0M2_not⟩ | ⟨he0M2, he0M1_not⟩
      · have : e0 ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨he0M1, hve0⟩
        rw [he1, mem_singleton] at this; subst this
        intro h_eq; subst h_eq
        exact he0M2_not he2_in.1
      · have : e0 ∈ M2.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨he0M2, hve0⟩
        rw [he2, mem_singleton] at this; subst this
        intro h_eq; subst h_eq
        exact he0M1_not he1_in.1
    have he1_sdiff : e1 ∈ M1.val \ M2.val := by
      rw [mem_sdiff]; refine ⟨he1_in.1, ?_⟩
      intro h; have : e1 ∈ M2.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he1_in.2⟩
      rw [he2, mem_singleton] at this; exact he12_ne this
    have he2_sdiff : e2 ∈ M2.val \ M1.val := by
      rw [mem_sdiff]; refine ⟨he2_in.1, ?_⟩
      intro h; have : e2 ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he2_in.2⟩
      rw [he1, mem_singleton] at this; exact he12_ne this.symm
    have h_filt_eq : (matchingSymmDiff G M1 M2).filter (fun e => v ∈ e) = {e1, e2} := by
      ext e
      simp only [matchingSymmDiff, mem_filter, mem_union, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h_or, hve⟩
        rcases h_or with ⟨heM1, _⟩ | ⟨heM2, _⟩
        · have : e ∈ M1.val.filter (fun x => v ∈ x) := mem_filter.mpr ⟨heM1, hve⟩
          rw [he1, mem_singleton] at this; exact Or.inl this
        · have : e ∈ M2.val.filter (fun x => v ∈ x) := mem_filter.mpr ⟨heM2, hve⟩
          rw [he2, mem_singleton] at this; exact Or.inr this
      · rintro (rfl | rfl)
        · rw [mem_sdiff] at he1_sdiff
          exact ⟨Or.inl he1_sdiff, he1_in.2⟩
        · rw [mem_sdiff] at he2_sdiff
          exact ⟨Or.inr he2_sdiff, he2_in.2⟩
    rw [h_filt_eq, card_pair he12_ne]
  degree_zero := by
    intro v hv
    dsimp [symmDiffSupport] at hv
    simp only [mem_filter, mem_univ, true_and, not_exists, not_and] at hv
    have h_empty : (matchingSymmDiff G M1 M2).filter (fun e => v ∈ e) = ∅ := by
      ext e; simp only [mem_filter, notMem_empty, iff_false]
      rintro ⟨he, hve⟩; exact hv e he hve
    rw [h_empty, card_empty]
  alternating := by
    refine ⟨M1, M2, ?_, ?_⟩
    · intro v hv
      obtain ⟨e1, he1⟩ : ∃ e1, (M1.val.filter (fun e => v ∈ e)) = {e1} := by
        have := M1.property.2 v; rw [card_eq_one] at this; exact this
      have he1_in : e1 ∈ M1.val ∧ v ∈ e1 := by
        have : e1 ∈ {e1} := mem_singleton_self e1; rw [← he1] at this; exact mem_filter.mp this
      obtain ⟨e2, he2⟩ : ∃ e2, (M2.val.filter (fun e => v ∈ e)) = {e2} := by
        have := M2.property.2 v; rw [card_eq_one] at this; exact this
      have he2_in : e2 ∈ M2.val ∧ v ∈ e2 := by
        have : e2 ∈ {e2} := mem_singleton_self e2; rw [← he2] at this; exact mem_filter.mp this
      dsimp [symmDiffSupport] at hv
      simp only [mem_filter, mem_univ, true_and] at hv
      obtain ⟨e0, he0, hve0⟩ := hv
      have he12_ne : e1 ≠ e2 := by
        dsimp [matchingSymmDiff] at he0
        simp only [mem_union, mem_sdiff] at he0
        rcases he0 with ⟨he0M1, he0M2_not⟩ | ⟨he0M2, he0M1_not⟩
        · have : e0 ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨he0M1, hve0⟩
          rw [he1, mem_singleton] at this; subst this
          intro h_eq; subst h_eq
          exact he0M2_not he2_in.1
        · have : e0 ∈ M2.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨he0M2, hve0⟩
          rw [he2, mem_singleton] at this; subst this
          intro h_eq; subst h_eq
          exact he0M1_not he1_in.1
      have he1_sdiff : e1 ∈ M1.val \ M2.val := by
        rw [mem_sdiff]; refine ⟨he1_in.1, ?_⟩
        intro h; have : e1 ∈ M2.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he1_in.2⟩
        rw [he2, mem_singleton] at this; exact he12_ne this
      have h_eq : (matchingSymmDiff G M1 M2 ∩ M1.val).filter (fun e => v ∈ e) = {e1} := by
        ext e
        simp only [matchingSymmDiff, mem_filter, mem_inter, mem_union, mem_sdiff, mem_singleton]
        constructor
        · rintro ⟨⟨⟨heM1, _⟩ | ⟨_, heM1_not⟩, heM1_again⟩, hve⟩
          · have : e ∈ M1.val.filter (fun x => v ∈ x) := mem_filter.mpr ⟨heM1, hve⟩
            rw [he1, mem_singleton] at this; exact this
          · contradiction
        · rintro rfl
          rw [mem_sdiff] at he1_sdiff
          exact ⟨⟨Or.inl he1_sdiff, he1_in.1⟩, he1_in.2⟩
      rw [h_eq, card_singleton]
    · intro v hv
      obtain ⟨e1, he1⟩ : ∃ e1, (M1.val.filter (fun e => v ∈ e)) = {e1} := by
        have := M1.property.2 v; rw [card_eq_one] at this; exact this
      have he1_in : e1 ∈ M1.val ∧ v ∈ e1 := by
        have : e1 ∈ {e1} := mem_singleton_self e1; rw [← he1] at this; exact mem_filter.mp this
      obtain ⟨e2, he2⟩ : ∃ e2, (M2.val.filter (fun e => v ∈ e)) = {e2} := by
        have := M2.property.2 v; rw [card_eq_one] at this; exact this
      have he2_in : e2 ∈ M2.val ∧ v ∈ e2 := by
        have : e2 ∈ {e2} := mem_singleton_self e2; rw [← he2] at this; exact mem_filter.mp this
      dsimp [symmDiffSupport] at hv
      simp only [mem_filter, mem_univ, true_and] at hv
      obtain ⟨e0, he0, hve0⟩ := hv
      have he12_ne : e1 ≠ e2 := by
        dsimp [matchingSymmDiff] at he0
        simp only [mem_union, mem_sdiff] at he0
        rcases he0 with ⟨he0M1, he0M2_not⟩ | ⟨he0M2, he0M1_not⟩
        · have : e0 ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨he0M1, hve0⟩
          rw [he1, mem_singleton] at this; subst this
          intro h_eq; subst h_eq
          exact he0M2_not he2_in.1
        · have : e0 ∈ M2.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨he0M2, hve0⟩
          rw [he2, mem_singleton] at this; subst this
          intro h_eq; subst h_eq
          exact he0M1_not he1_in.1
      have he2_sdiff : e2 ∈ M2.val \ M1.val := by
        rw [mem_sdiff]; refine ⟨he2_in.1, ?_⟩
        intro h; have : e2 ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he2_in.2⟩
        rw [he1, mem_singleton] at this; exact he12_ne this.symm
      have h_eq : (matchingSymmDiff G M1 M2 ∩ M2.val).filter (fun e => v ∈ e) = {e2} := by
        ext e
        simp only [matchingSymmDiff, mem_filter, mem_inter, mem_union, mem_sdiff, mem_singleton]
        constructor
        · rintro ⟨⟨⟨_, heM2_not⟩ | ⟨heM2, _⟩, heM2_again⟩, hve⟩
          · contradiction
          · have : e ∈ M2.val.filter (fun x => v ∈ x) := mem_filter.mpr ⟨heM2, hve⟩
            rw [he2, mem_singleton] at this; exact this
        · rintro rfl
          rw [mem_sdiff] at he2_sdiff
          exact ⟨⟨Or.inr he2_sdiff, he2_in.1⟩, he2_in.2⟩
      rw [h_eq, card_singleton]

/-- Priority 1C headline theorem: Certified even-cycle packing covering >= 6/7 of the vertices. -/
theorem certified_near_spanning_cycle_packing (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (hFive : FiveBoundaryMatchingBound G) :
    ∃ C : EvenCyclePacking G, 7 * C.support.card ≥ 6 * Fintype.card V := by
  obtain ⟨M1, M2, h_supp⟩ := near_spanning_cycle_packing G hC hOdd hFive
  let C := evenCyclePackingOfMatchings G M1 M2
  refine ⟨C, ?_⟩
  exact h_supp

/-- Priority 1C structural wrapper: Certified even-cycle packing for standard bridgeless cubic graphs with sparse shores. -/
theorem certified_near_spanning_cycle_packing_structural (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) (hSparse : HasSparseShoreFiveCuts G) :
    ∃ C : EvenCyclePacking G, 7 * C.support.card ≥ 6 * Fintype.card V := by
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  have hFive := fiveBoundaryMatchingBound_of_sparse_shores G hC hSparse
  exact certified_near_spanning_cycle_packing G hC hOdd hFive

/-- Spanning subgraph of G induced by a perfect matching. -/
def PerfectMatching.toSubgraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Cubic.Matching.PerfectMatchingEdges G) : Subgraph G where
  verts := Set.univ
  Adj u v := s(u, v) ∈ M.val
  adj_sub := by
    intro u v hadj
    have := M.property.1 hadj
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
    exact this
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun _ _ hadj => by rw [Sym2.eq_swap]; exact hadj⟩

/-- The spanning subgraph of a perfect matching is a Mathlib perfect matching. -/
lemma PerfectMatching.toSubgraph_isPerfectMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Cubic.Matching.PerfectMatchingEdges G) : (PerfectMatching.toSubgraph G M).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  obtain ⟨e, he⟩ : ∃ e, (M.val.filter (fun e => v ∈ e)) = {e} := by
    have := M.property.2 v; rw [card_eq_one] at this; exact this
  have he_in : e ∈ M.val ∧ v ∈ e := by
    have : e ∈ {e} := mem_singleton_self e; rw [← he] at this; exact mem_filter.mp this
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at he_in
    rcases he_in.2 with rfl | rfl
    · use y
      refine ⟨he_in.1, ?_⟩
      intro w hw
      have hw_in : s(v, w) ∈ M.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨hw, Sym2.mem_mk_left v w⟩
      rw [he, mem_singleton, Sym2.eq_iff] at hw_in
      rcases hw_in with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rfl
    · use x
      have he_swap : s(v, x) ∈ M.val := by
        have h := he_in.1; rwa [Sym2.eq_swap] at h
      refine ⟨he_swap, ?_⟩
      intro w hw
      have hw_in : s(v, w) ∈ M.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨hw, Sym2.mem_mk_left v w⟩
      rw [he, mem_singleton, Sym2.eq_iff] at hw_in
      rcases hw_in with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      · rfl
      · rfl

open scoped symmDiff

/-- The symmetric difference graph of two perfect matchings as a SimpleGraph. -/
def symmDiffGraph (G : SimpleGraph V) [DecidableRel G.Adj] (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) : SimpleGraph V :=
  symmDiff (PerfectMatching.toSubgraph G M1).spanningCoe (PerfectMatching.toSubgraph G M2).spanningCoe

/-- The symmetric difference graph satisfies Mathlib's IsCycles predicate. -/
theorem symmDiffGraph_isCycles (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) : (symmDiffGraph G M1 M2).IsCycles :=
  Subgraph.IsPerfectMatching.symmDiff_isCycles (PerfectMatching.toSubgraph_isPerfectMatching G M1) (PerfectMatching.toSubgraph_isPerfectMatching G M2)

/-- The symmetric difference graph is alternating with respect to M1. -/
theorem symmDiffGraph_isAlternating_M1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    (symmDiffGraph G M1 M2).IsAlternating (PerfectMatching.toSubgraph G M1).spanningCoe :=
  Subgraph.IsPerfectMatching.isAlternating_symmDiff_left (PerfectMatching.toSubgraph_isPerfectMatching G M1) (PerfectMatching.toSubgraph_isPerfectMatching G M2)

/-- The symmetric difference graph is alternating with respect to M2. -/
theorem symmDiffGraph_isAlternating_M2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    (symmDiffGraph G M1 M2).IsAlternating (PerfectMatching.toSubgraph G M2).spanningCoe :=
  Subgraph.IsPerfectMatching.isAlternating_symmDiff_right (PerfectMatching.toSubgraph_isPerfectMatching G M1) (PerfectMatching.toSubgraph_isPerfectMatching G M2)

/-- The support of the symmetric difference graph equals symmDiffSupport. -/
theorem symmDiffGraph_support_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    {v : V | (symmDiffGraph G M1 M2).neighborSet v ≠ ∅} = (symmDiffSupport G M1 M2 : Set V) := by
  ext v
  rw [Set.mem_ofPred_eq, Finset.mem_coe, symmDiffSupport, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, matchingSymmDiff]
  simp only [symmDiffGraph, Set.nonempty_iff_ne_empty.symm, Set.Nonempty, mem_neighborSet,
    symmDiff_def, SimpleGraph.sup_adj, sdiff_adj, Subgraph.spanningCoe_adj,
    PerfectMatching.toSubgraph]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
    · exact ⟨s(v, w), mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h1, h2⟩)), Sym2.mem_mk_left v w⟩
    · exact ⟨s(v, w), mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨h2, h1⟩)), Sym2.mem_mk_left v w⟩
  · rintro ⟨e, he, hve⟩
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · rcases mem_union.mp he with h1 | h2
        · use y; left; exact ⟨(mem_sdiff.mp h1).1, (mem_sdiff.mp h1).2⟩
        · use y; right; exact ⟨(mem_sdiff.mp h2).1, (mem_sdiff.mp h2).2⟩
      · rcases mem_union.mp he with h1 | h2
        · use x; left; refine ⟨by rw [Sym2.eq_swap]; exact (mem_sdiff.mp h1).1,
                              by rw [Sym2.eq_swap]; exact (mem_sdiff.mp h1).2⟩
        · use x; right; refine ⟨by rw [Sym2.eq_swap]; exact (mem_sdiff.mp h2).1,
                               by rw [Sym2.eq_swap]; exact (mem_sdiff.mp h2).2⟩

/-- Every nonempty connected component of the symmetric difference graph is a cycle walk. -/
theorem symmDiffGraph_component_is_cycle (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) (c : (symmDiffGraph G M1 M2).ConnectedComponent)
    (v : V) (hv : v ∈ c.supp) (hn : ((symmDiffGraph G M1 M2).neighborSet v).Nonempty) :
    ∃ (p : (symmDiffGraph G M1 M2).Walk v v), p.IsCycle ∧ p.toSubgraph.verts = c.supp :=
  IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (symmDiffGraph_isCycles G M1 M2) hv hn

/-- The support of an EvenCyclePacking has even cardinality. -/
theorem EvenCyclePacking.support_card_even (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : EvenCyclePacking G) : Even C.support.card := by
  classical
  obtain ⟨M1, M2, hM1, _⟩ := C.alternating
  let E1 := C.edges ∩ M1.val
  have h_sum1 : ∑ v ∈ C.support, ((E1).filter (fun e => v ∈ e)).card = C.support.card := by
    have h_each : ∀ v ∈ C.support, ((E1).filter (fun e => v ∈ e)).card = 1 := fun v hv => hM1 v hv
    rw [Finset.sum_congr rfl h_each, Finset.sum_const, smul_eq_mul, mul_one]
  have h_univ_eq : (∑ v ∈ Finset.univ, ((E1).filter (fun e => v ∈ e)).card) =
      ∑ v ∈ C.support, ((E1).filter (fun e => v ∈ e)).card := by
    have h_split : Finset.univ = C.support ∪ (Finset.univ \ C.support) := by
      ext v; simp only [mem_univ, mem_union, mem_sdiff, true_iff]; tauto
    have h_disj : Disjoint C.support (Finset.univ \ C.support) := disjoint_sdiff_self_right
    rw [h_split, Finset.sum_union h_disj]
    have h_zero : ∑ v ∈ Finset.univ \ C.support, ((E1).filter (fun e => v ∈ e)).card = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hv_not : v ∉ C.support := (mem_sdiff.mp hv).2
      have h_deg0 := C.degree_zero v hv_not
      have h_sub : (E1).filter (fun e => v ∈ e) ⊆ C.edges.filter (fun e => v ∈ e) := by
        intro e he
        simp only [mem_filter, mem_inter, E1] at he
        simp only [mem_filter]
        exact ⟨he.1.1, he.2⟩
      have : ((E1).filter (fun e => v ∈ e)).card = 0 := by
        have := card_le_card h_sub
        omega
      exact this
    rw [h_zero, add_zero]
  have h_handshake : (∑ v ∈ Finset.univ, ((E1).filter (fun e => v ∈ e)).card) = 2 * E1.card := by
    have h_card_sum : (∑ v ∈ Finset.univ, (E1.filter (fun e => v ∈ e)).card) =
        ∑ v ∈ Finset.univ, ∑ e ∈ E1, (if v ∈ e then 1 else 0) := by
      apply Finset.sum_congr rfl; intro v _
      exact filter_card_eq_sum_ite E1 (fun e => v ∈ e)
    rw [h_card_sum, Finset.sum_comm]
    have h_edge_verts : ∀ e ∈ E1, (∑ v ∈ Finset.univ, (if v ∈ e then 1 else 0)) = 2 := by
      intro e he
      have he_edges : e ∈ C.edges := (mem_inter.mp he).1
      have heG : e ∈ G.edgeFinset := C.edges_sub he_edges
      rw [SimpleGraph.mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | h x y =>
        have hxy : x ≠ y := by intro h_eq; subst h_eq; exact heG.ne rfl
        have h_filt : (Finset.univ.filter (fun v => v ∈ s(x, y))) = ({x, y} : Finset V) := by
          ext v; simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff, mem_insert, mem_singleton]
        have h_sum_boole : (∑ v ∈ Finset.univ, (if v ∈ s(x, y) then 1 else 0)) = ({x, y} : Finset V).card := by
          rw [← filter_card_eq_sum_ite Finset.univ (fun v => v ∈ s(x, y)), h_filt]
        rw [h_sum_boole, card_pair hxy]
    rw [Finset.sum_congr rfl h_edge_verts, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h_univ_eq, h_sum1] at h_handshake
  have h_even : C.support.card = E1.card + E1.card := by omega
  exact ⟨E1.card, h_even⟩

end SnarkBounds
