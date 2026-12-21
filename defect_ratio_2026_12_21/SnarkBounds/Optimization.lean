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
public import SnarkBounds.SmokeTest
public import SnarkBounds.KKNPair
public import SnarkBounds.KKNThree
public import SnarkBounds.CommonSeven
public import SnarkBounds.Order68
public import SnarkBounds.NoCyclicFive
public import SnarkBounds.CyclePacking
public import SnarkBounds.StructuralBoundary
public import SnarkBounds.ForestShore
public import SnarkBounds.Order124
public import SnarkBounds.MatchingFamilies
public import Cubic.Matching.External.Edmonds

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Priority 3: Maximum 2-matching coverage satisfies 5 * maxCovered G 2 >= 3 * edgeCount. -/
theorem max_kkn_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) :
    let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
      obtain ⟨M1, _, _, _, _, _⟩ := kkn_pair G hC hOdd; exact ⟨M1⟩
    5 * maxCovered G 2 ≥ 3 * G.edgeFinset.card := by
  have : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
    obtain ⟨M1, _, _, _, _, _⟩ := kkn_pair G hC hOdd; exact ⟨M1⟩
  obtain ⟨M1, M2, h_KKN, _, _, _⟩ := kkn_pair G hC hOdd
  have h_le := matchingUnionCard_le_maxCovered_two G M1 M2
  omega

/-- Priority 3: Maximum 3-matching coverage satisfies 35 * maxCovered G 3 >= 27 * edgeCount. -/
theorem max_kkn_twenty_seven_thirty_fifths (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) :
    let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
      obtain ⟨M1, _, _, _⟩ := kkn_twenty_seven_thirty_fifths G hC hOdd; exact ⟨M1⟩
    35 * maxCovered G 3 ≥ 27 * G.edgeFinset.card := by
  have : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
    obtain ⟨M1, _, _, _⟩ := kkn_twenty_seven_thirty_fifths G hC hOdd; exact ⟨M1⟩
  obtain ⟨M1, M2, M3, h_cov⟩ := kkn_twenty_seven_thirty_fifths G hC hOdd
  have h_le := covered3Card_le_maxCovered_three G M1 M2 M3
  omega

/-- Priority 3: Maximum 3-matching coverage satisfies 9 * maxCovered G 3 >= 7 * edgeCount for order <= 68. -/
theorem max_order_68_seven_ninths (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (hn : Fintype.card V ≤ 68) :
    let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
      obtain ⟨M1, _, _, _⟩ := order_68_seven_ninths G hC hOdd hn; exact ⟨M1⟩
    9 * maxCovered G 3 ≥ 7 * G.edgeFinset.card := by
  have : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
    obtain ⟨M1, _, _, _⟩ := order_68_seven_ninths G hC hOdd hn; exact ⟨M1⟩
  obtain ⟨M1, M2, M3, h_cov⟩ := order_68_seven_ninths G hC hOdd hn
  have h_le := covered3Card_le_maxCovered_three G M1 M2 M3
  omega

/-- Priority 3: Maximum 3-matching coverage satisfies 189 * maxCovered G 3 >= 149 * edgeCount. -/
theorem max_no_cyclic_five_149_189 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (hFive : FiveBoundaryMatchingBound G) :
    let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
      obtain ⟨M1, _, _, _⟩ := no_cyclic_five_149_189 G hC hOdd hFive; exact ⟨M1⟩
    189 * maxCovered G 3 ≥ 149 * G.edgeFinset.card := by
  have : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
    obtain ⟨M1, _, _, _⟩ := no_cyclic_five_149_189 G hC hOdd hFive; exact ⟨M1⟩
  obtain ⟨M1, M2, M3, h_cov⟩ := no_cyclic_five_149_189 G hC hOdd hFive
  have h_le := covered3Card_le_maxCovered_three G M1 M2 M3
  omega

/-- Priority 3: Maximum 3-matching coverage satisfies 77 * maxCovered G 3 >= 61 * edgeCount for n <= 124. -/
theorem max_order_124_sixty_one_seventy_sevenths (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (hFive : FiveBoundaryMatchingBound G)
    (hn : Fintype.card V ≤ 124) :
    let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
      obtain ⟨M1, _, _, _⟩ := order_124_sixty_one_seventy_sevenths G hC hOdd hFive hn; exact ⟨M1⟩
    77 * maxCovered G 3 ≥ 61 * G.edgeFinset.card := by
  have : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
    obtain ⟨M1, _, _, _⟩ := order_124_sixty_one_seventy_sevenths G hC hOdd hFive hn; exact ⟨M1⟩
  obtain ⟨M1, M2, M3, h_cov⟩ := order_124_sixty_one_seventy_sevenths G hC hOdd hFive hn
  have h_le := covered3Card_le_maxCovered_three G M1 M2 M3
  omega

end SnarkBounds
