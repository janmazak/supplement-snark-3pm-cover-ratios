module

public import SnarkBounds.Hierarchy
public import SnarkBounds.VertexExpansion
public import SnarkBounds.NineCutCount
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic
public import Cubic.CyclicConnectivityMono

@[expose] public section


/-!
# Higher cyclic-connectivity consequences

This module connects the finite cyclic-connectivity predicate used for explicit
graphs with the odd-cut hypothesis of the general matching hierarchy.
-/

open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A shore containing a cycle is nonempty. -/
lemma nonempty_of_cyclicShore (G : SimpleGraph V) (X : Finset V)
    (hX : SimpleGraph.cyclicShore G X) : X.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h_empty
  subst X
  apply hX
  have h_bot : G.induce ((∅ : Finset V) : Set V) = ⊥ := by
    ext x y
    exact False.elim (by simpa using x.property)
  rw [h_bot]
  exact SimpleGraph.isAcyclic_bot

/-- Cyclic edge-connectivity at least `2 * r` implies the odd cyclic-cut
hypothesis at level `r`. The extra one in the odd lower bound comes from the
parity of a boundary in a cubic graph. -/
theorem cyclicOddCutAtLeast_of_cyclicallyAtLeast_even
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Nat)
    (hC : IsCubic G) (hConn : SimpleGraph.CyclicallyAtLeast G (2 * r)) :
    CyclicOddCutAtLeast G r := by
  intro X hX hCyclic _h_ne_three
  have hCut : SimpleGraph.IsCyclicCut G X := by
    refine ⟨?_, ?_, hCyclic.1, hCyclic.2⟩
    · rcases hX with ⟨k, hk⟩
      exact Finset.card_pos.mp (by omega)
    · exact nonempty_of_cyclicShore G (Finset.univ \ X) hCyclic.2
  have hEvenLower : 2 * r ≤ (SimpleGraph.edgeBoundary G X).card := hConn X hCut
  have hOddBoundary : Odd (SimpleGraph.edgeBoundary G X).card := odd_boundary_of_odd G hC X hX
  have hParity : (SimpleGraph.edgeBoundary G X).card % 2 = 1 := Nat.odd_iff.mp hOddBoundary
  omega

/-- The paper's general hierarchy stated directly for ordinary cyclic
connectivity `2 * r`. -/
theorem higher_even_connectivity_matching_bounds
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Nat)
    (hr : 2 ≤ r) (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hConn : SimpleGraph.CyclicallyAtLeast G (2 * r)) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      3 * (2 * r + 1) * matchingUnionCard G M1 M2 ≥
        (4 * r + 1) * G.edgeFinset.card ∧
      (12 * r ^ 2 + 24 * r + 9) * covered3Card G M1 M2 M3 ≥
        (10 * r ^ 2 + 18 * r + 5) * G.edgeFinset.card := by
  have hCyc := cyclicOddCutAtLeast_of_cyclicallyAtLeast_even G r hC hConn
  have hHierarchy := hierarchyBoundaryCondition_of_cyclicOddCutAtLeast G r hr hC hCyc
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  obtain ⟨M1, hM1_3⟩ := kkn_first_matching G hC hOdd
  obtain ⟨M2, M3, hPair, hTriple⟩ :=
    hierarchy_three_matchings G r hr hC hOdd hHierarchy M1 hM1_3
  exact ⟨M1, M2, M3, hPair, hTriple⟩

/-- The hierarchy for an arbitrary cyclic-connectivity lower bound `c`.
Taking `r = c / 2` uses the strongest even threshold not exceeding `c`. -/
theorem arbitrary_high_connectivity_matching_bounds
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Nat)
    (hc : 4 ≤ c) (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hConn : SimpleGraph.CyclicallyAtLeast G c) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      3 * (2 * (c / 2) + 1) * matchingUnionCard G M1 M2 ≥
        (4 * (c / 2) + 1) * G.edgeFinset.card ∧
      (12 * (c / 2) ^ 2 + 24 * (c / 2) + 9) *
          covered3Card G M1 M2 M3 ≥
        (10 * (c / 2) ^ 2 + 18 * (c / 2) + 5) *
          G.edgeFinset.card := by
  have hr : 2 ≤ c / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hEven : 2 * (c / 2) ≤ c := Nat.mul_div_le c 2
  exact higher_even_connectivity_matching_bounds G (c / 2) hr hC hB
    (SimpleGraph.cyclicallyAtLeast_mono G hEven hConn)

/-- `cor:cyclicconnectivitylower` in `an earlier extended-results draft`.

This is the paper's lower bound stated only in terms of ordinary cyclic
connectivity. The natural-number inequality is the division-free form of

`m₃(G) ≥ (10*r^2 + 18*r + 5) / (12*r^2 + 24*r + 9)`,

where `r = floor(c / 2)`. -/
theorem cyclic_connectivity_lower_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Nat)
    (hc : 4 ≤ c) (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hConn : SimpleGraph.CyclicallyAtLeast G c) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      (12 * (c / 2) ^ 2 + 24 * (c / 2) + 9) *
          covered3Card G M1 M2 M3 ≥
        (10 * (c / 2) ^ 2 + 18 * (c / 2) + 5) *
          G.edgeFinset.card := by
  obtain ⟨M1, M2, M3, _hPair, hTriple⟩ :=
    arbitrary_high_connectivity_matching_bounds G c hc hC hB hConn
  exact ⟨M1, M2, M3, hTriple⟩

/-- Explicit cyclic-connectivity-six specialization: `m_2 >= 13/21` and
`m_3 >= 149/189`, expressed without division. -/
theorem cyclically_six_matching_bounds
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) (hConn : SimpleGraph.CyclicallyAtLeast G 6) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      21 * matchingUnionCard G M1 M2 ≥ 13 * G.edgeFinset.card ∧
      189 * covered3Card G M1 M2 M3 ≥ 149 * G.edgeFinset.card := by
  simpa using higher_even_connectivity_matching_bounds G 3 (by omega) hC hB hConn

/-- Ordinary cyclic connectivity `2 * r` produces an explicit near-spanning
packing of vertex-disjoint even cycles. The certificate records the two
alternating perfect matchings and identifies its support with their symmetric
difference. -/
theorem higher_even_connectivity_even_cycle_packing
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Nat)
    (hr : 2 ≤ r) (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hConn : SimpleGraph.CyclicallyAtLeast G (2 * r)) :
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G, ∃ C : EvenCyclePacking G,
      C.support = symmDiffSupport G M1 M2 ∧
      (2 * r + 1) * C.support.card ≥ 2 * r * Fintype.card V := by
  obtain ⟨M1, M2, _M3, hPair, _hTriple⟩ :=
    higher_even_connectivity_matching_bounds G r hr hC hB hConn
  let C := evenCyclePackingOfMatchings G M1 M2
  refine ⟨M1, M2, C, rfl, ?_⟩
  exact hierarchy_cycle_packing G r hC M1 M2 hPair

/-- Near-spanning even-cycle packing at an arbitrary cyclic-connectivity
threshold `c`, using hierarchy level `c / 2`. -/
theorem arbitrary_high_connectivity_even_cycle_packing
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Nat)
    (hc : 4 ≤ c) (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hConn : SimpleGraph.CyclicallyAtLeast G c) :
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G, ∃ C : EvenCyclePacking G,
      C.support = symmDiffSupport G M1 M2 ∧
      (2 * (c / 2) + 1) * C.support.card ≥
        2 * (c / 2) * Fintype.card V := by
  have hr : 2 ≤ c / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hEven : 2 * (c / 2) ≤ c := Nat.mul_div_le c 2
  exact higher_even_connectivity_even_cycle_packing G (c / 2) hr hC hB
    (SimpleGraph.cyclicallyAtLeast_mono G hEven hConn)

/-- Every cyclically six-edge-connected bridgeless cubic graph has a certified
even-cycle packing covering at least `6/7` of its vertices. -/
theorem cyclically_six_even_cycle_packing
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) (hConn : SimpleGraph.CyclicallyAtLeast G 6) :
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G, ∃ C : EvenCyclePacking G,
      C.support = symmDiffSupport G M1 M2 ∧
      7 * C.support.card ≥ 6 * Fintype.card V := by
  simpa using
    higher_even_connectivity_even_cycle_packing G 3 (by omega) hC hB hConn

/-- In a cyclically six-edge-connected cubic graph, every perfect matching
meets an odd 3-boundary exactly once. If neither shore were acyclic, the
boundary would be a cyclic cut of size at least six; an acyclic shore rules
out using all three boundary edges. -/
theorem cyclically_six_crossing_three_eq_one
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hConn : SimpleGraph.CyclicallyAtLeast G 6)
    (M : Cubic.Matching.PerfectMatchingEdges G) (X : Finset V) (hX : Odd X.card)
    (hThree : (SimpleGraph.edgeBoundary G X).card = 3) :
    crossingCard G M.val X = 1 := by
  have hShore : ShoreIsAcyclic G X ∨
      ShoreIsAcyclic G (Finset.univ \ X) := by
    by_cases hAcyclic : ShoreIsAcyclic G X
    · exact Or.inl hAcyclic
    · right
      by_contra hComplement
      have hCut : SimpleGraph.IsCyclicCut G X := by
        refine ⟨?_, ?_, hAcyclic, hComplement⟩
        · rcases hX with ⟨k, hk⟩
          exact Finset.card_pos.mp (by omega)
        · exact nonempty_of_cyclicShore G (Finset.univ \ X) hComplement
      have hSix := hConn X hCut
      omega
  apply crossingCard_eq_one_of_sparse_three G hC M X hX hThree
  rcases hShore with hAcyclic | hAcyclic
  · exact Or.inl (internalEdges_lt_card_of_acyclic G X hX hAcyclic)
  · right
    have hComplementPos : 0 < (Finset.univ \ X).card := by
      by_contra hZero
      have hEmpty : Finset.univ \ X = ∅ := Finset.card_eq_zero.mp (by omega)
      have hBoundaryZero : (SimpleGraph.edgeBoundary G (Finset.univ \ X)).card = 0 := by
        simp [hEmpty, SimpleGraph.edgeBoundary]
      rw [boundary_compl G X, hThree] at hBoundaryZero
      omega
    exact internalEdges_lt_card_of_acyclic_of_pos G (Finset.univ \ X)
      hComplementPos hAcyclic

/-- The nine-cut-count refinement under its ordinary paper hypothesis. The
count is the canonical deduplicated finset of full odd 9-boundaries contained
in the prescribed first matching. -/
theorem cyclically_six_nine_cut_count
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) (hConn : SimpleGraph.CyclicallyAtLeast G 6)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (hb : (fullOddCutsContained G M1 9).card ≤ 27) :
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      (308 - 11 * (fullOddCutsContained G M1 9).card) *
          covered3Card G M1 M2 M3 ≥
        (244 - 9 * (fullOddCutsContained G M1 9).card) *
          G.edgeFinset.card := by
  have hCyc := cyclicOddCutAtLeast_of_cyclicallyAtLeast_even G 3 hC hConn
  have hAcyclic := hasAcyclicShoreFiveCuts_of_cyclicOddCutAtLeast3 G hCyc
  have hSparse := hasSparseShoreFiveCuts_of_hasAcyclicShoreFiveCuts G hAcyclic
  have hFive := fiveBoundaryMatchingBound_of_sparse_shores G hC hSparse
  have hThree : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 →
      crossingCard G M1.val X = 1 := by
    intro X hX hXThree
    exact cyclically_six_crossing_three_eq_one G hC hConn M1 X hX hXThree
  exact nine_cut_count_canonical_refinement G hC hB hFive M1 hThree hb

/-- Exact ordinary-connectivity form of `thm:smallcc6`: through order 124,
cyclic connectivity six gives the `61/77` three-matching bound. -/
theorem cyclically_six_order_124_sixty_one_seventy_sevenths
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) (hConn : SimpleGraph.CyclicallyAtLeast G 6)
    (hOrder : Fintype.card V ≤ 124) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      77 * covered3Card G M1 M2 M3 ≥ 61 * G.edgeFinset.card := by
  have hCyc := cyclicOddCutAtLeast_of_cyclicallyAtLeast_even G 3 hC hConn
  exact order_124_sixty_one_seventy_sevenths_cyclic G hC hB hCyc hOrder

end SnarkBounds
