module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching
public import SnarkBounds.EdmondsAxiom
public import SnarkBounds.Arithmetic
public import SnarkBounds.KKNPair
public import SnarkBounds.CommonSeven
public import SnarkBounds.Order68
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph has no 1-edge cuts (no 1-element boundaries). -/
def HasNoOneBoundary (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ X : Finset V, (SimpleGraph.edgeBoundary G X).card ≠ 1

omit [DecidableEq V] in
/-- A finite graph containing an edge cannot be both acyclic and bridgeless.
This packages the conversion from `edgeFinset` membership to Mathlib's
set-level acyclicity characterization. -/
theorem not_isAcyclic_of_hasNoBridge_of_mem_edgeFinset
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : SimpleGraph.HasNoBridge G) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ¬ G.IsAcyclic := by
  intro hacyclic
  exact hB e he ((SimpleGraph.isAcyclic_iff_forall_isBridge.mp hacyclic)
    (by simpa only [SimpleGraph.mem_edgeFinset] using he))

/-- Helper: any walk from inside X to outside X must contain an edge of boundary G X. -/
lemma exists_boundary_edge_of_walk {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} :
    ∀ {u w : V} (p : G.Walk u w), u ∈ X → w ∉ X → ∃ e ∈ p.edges, e ∈ SimpleGraph.edgeBoundary G X
  | u, _, .nil, hu, hw => False.elim (hw hu)
  | u, _, .cons (v := v) hadj p_tail, hu, hw => by
    by_cases hv : v ∈ X
    · obtain ⟨e, he_edges, he_bound⟩ := exists_boundary_edge_of_walk p_tail hv hw
      exact ⟨e, List.mem_cons_of_mem s(u, v) he_edges, he_bound⟩
    · refine ⟨s(u, v), List.mem_cons.mpr (Or.inl rfl), ?_⟩
      dsimp [SimpleGraph.edgeBoundary]
      rw [mem_filter]
      refine ⟨by rw [mem_edgeFinset, mem_edgeSet]; exact hadj, ⟨u, hu, v, hv, rfl⟩⟩

/-- Work Package 0A: A graph with no bridges in Mathlib's sense has no 1-edge boundaries. -/
theorem hasNoOneBoundary_of_hasNoBridge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : SimpleGraph.HasNoBridge G) : HasNoOneBoundary G := by
  intro X h_card1
  rw [card_eq_one] at h_card1
  obtain ⟨e, heX⟩ := h_card1
  have he_in : e ∈ SimpleGraph.edgeBoundary G X := by rw [heX]; exact mem_singleton_self e
  have he_edgeFinset : e ∈ G.edgeFinset := (mem_filter.mp he_in).1
  induction e using Sym2.ind with
  | _ u v =>
    have he_cut := (mem_filter.mp he_in).2
    obtain ⟨u_1, hu_1, w, hw, h_eq⟩ := he_cut
    rw [Sym2.eq_iff] at h_eq
    have h_cross : (u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X) := by
      rcases h_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu_1, hw⟩
      · exact Or.inr ⟨hu_1, hw⟩
    have h_bridge : G.IsBridge s(u, v) := by
      rw [isBridge_iff]
      intro h_reach
      rw [reachable_deleteEdges_iff_exists_walk] at h_reach
      obtain ⟨p, hp_no_e⟩ := h_reach
      rcases h_cross with ⟨huX, hvX⟩ | ⟨hvX, huX⟩
      · obtain ⟨e', he'_p, he'_b⟩ := exists_boundary_edge_of_walk p huX hvX
        rw [heX, mem_singleton] at he'_b
        subst he'_b
        exact hp_no_e he'_p
      · obtain ⟨e', he'_p, he'_b⟩ := exists_boundary_edge_of_walk p.reverse hvX huX
        rw [heX, mem_singleton] at he'_b
        subst he'_b
        have h_in_p : s(u, v) ∈ p.edges := by
          have : s(u, v) ∈ p.reverse.edges := he'_p
          simpa [Walk.edges_reverse] using this
        exact hp_no_e h_in_p
    exact hB s(u, v) he_edgeFinset h_bridge

/-- In a cubic graph, having no 1-edge cuts implies OddBoundaryGeThree. -/
theorem oddBoundaryGeThree_of_hasNoOneBoundary (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (h_no1 : HasNoOneBoundary G) :
    OddBoundaryGeThree G := by
  intro X hX
  have h_odd := odd_boundary_of_odd G hC X hX
  have h_mod : (SimpleGraph.edgeBoundary G X).card % 2 = 1 := Nat.odd_iff.mp h_odd
  have h_ne1 := h_no1 X
  omega

/-- Work Package 0A: Standard bridgeless cubic graphs satisfy OddBoundaryGeThree. -/
theorem oddBoundaryGeThree_of_hasNoBridge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) :
    OddBoundaryGeThree G := by
  apply oddBoundaryGeThree_of_hasNoOneBoundary G hC
  exact hasNoOneBoundary_of_hasNoBridge G hB

/-- Paper-facing Order-68 theorem for standard bridgeless cubic graphs. -/
theorem order_68_bridgeless_seven_ninths (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) (hn : Fintype.card V ≤ 68) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      9 * covered3Card G M1 M2 M3 ≥ 7 * G.edgeFinset.card := by
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  exact order_68_seven_ninths G hC hOdd hn

/-- Paper-facing KKN pair existence for standard bridgeless cubic graphs. -/
theorem kkn_pair_bridgeless (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) :
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
      5 * matchingUnionCard G M1 M2 ≥ 3 * G.edgeFinset.card ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1) ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M2.val X = 1) ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 → SimpleGraph.edgeBoundary G X ⊆ M1.val →
        crossingCard G M2.val X = 1) := by
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  exact kkn_pair G hC hOdd

/-- Paper-facing Common-Seven theorem for standard bridgeless cubic graphs. -/
theorem commonSeven_bridgeless_sevenNinths (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) (M1 M2 : Cubic.Matching.PerfectMatchingEdges G)
    (h_KKN : 5 * matchingUnionCard G M1 M2 ≥ 3 * G.edgeFinset.card)
    (hM1_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (hM2_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M2.val X = 1)
    (hM2_5 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 → SimpleGraph.edgeBoundary G X ⊆ M1.val → crossingCard G M2.val X = 1)
    (h_no7 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 7 →
      ¬ (SimpleGraph.edgeBoundary G X ⊆ M1.val ∩ M2.val)) :
    ∃ M3 : Cubic.Matching.PerfectMatchingEdges G,
      9 * covered3Card G M1 M2 M3 ≥ 7 * G.edgeFinset.card := by
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  exact commonSeven_sevenNinths G hC hOdd M1 M2 h_KKN hM1_3 hM2_3 hM2_5 h_no7

end SnarkBounds
