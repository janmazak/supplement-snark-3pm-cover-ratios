module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching
public import SnarkBounds.EdmondsAxiom
public import SnarkBounds.Arithmetic
public import SnarkBounds.KKNPair
public import SnarkBounds.CommonSeven
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Target D: Unconditional 7/9 covering for cubic graphs of order at most 68. -/
theorem order_68_seven_ninths (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G)
    (hn : Fintype.card V ≤ 68) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      9 * covered3Card G M1 M2 M3 ≥ 7 * G.edgeFinset.card := by
  classical
  obtain ⟨M1, M2, h_KKN, hM1_3, hM2_3, hM2_5⟩ := kkn_pair G hC hOdd
  have h_no7 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 7 → ¬(SimpleGraph.edgeBoundary G X ⊆ M1.val ∩ M2.val) := by
    intro X hX h7 h_sub
    have h_card_le : (SimpleGraph.edgeBoundary G X).card ≤ (M1.val ∩ M2.val).card := card_le_card h_sub
    have h_edge : 2 * G.edgeFinset.card = 3 * Fintype.card V := cubic_edge_count G hC
    have h_union : matchingUnionCard G M1 M2 + matchingInterCard G M1 M2 = Fintype.card V :=
      union_inter_card G M1 M2
    have h_inter_eq : (M1.val ∩ M2.val).card = matchingInterCard G M1 M2 := rfl
    rw [h_inter_eq] at h_card_le
    have h_q_le6 : matchingInterCard G M1 M2 ≤ 6 :=
      order_68_arithmetic (Fintype.card V) G.edgeFinset.card (matchingUnionCard G M1 M2)
        (matchingInterCard G M1 M2) h_edge h_union h_KKN hn
    omega
  obtain ⟨M3, h_cov⟩ := commonSeven_sevenNinths G hC hOdd M1 M2 h_KKN hM1_3 hM2_3 hM2_5 h_no7
  exact ⟨M1, M2, M3, h_cov⟩

end SnarkBounds
