module

public import SnarkBounds.HigherConnectivity
public import SnarkBounds.StructuralBoundary
public import Cubic.Basic

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Translate the paper's lower-bound hypothesis on odd cyclic cuts into the
structural hypotheses used by the matching hierarchy.  Bridgelessness gives
the lower bound 3 on every odd boundary; the assumed exclusion of small cyclic
odd cuts then supplies the hierarchy condition. -/
theorem paper_odd_cut_hypotheses
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hr : 2 ≤ r)
    (hC : IsCubic G) (hB : G.IsBridgeless)
    (hcuts : ∀ X : Finset V, G.IsCyclicCut X →
      Odd (G.edgeBoundary X).card → 5 ≤ (G.edgeBoundary X).card →
        2 * r - 1 < (G.edgeBoundary X).card) :
    OddBoundaryGeThree G ∧ HierarchyBoundaryCondition G r := by
  have hNoBridge : SimpleGraph.HasNoBridge G := by
    intro e he
    apply hB e
    · simpa only [SimpleGraph.mem_edgeFinset] using he
  have hOdd : OddBoundaryGeThree G :=
    oddBoundaryGeThree_of_hasNoBridge G hC hNoBridge
  have hCyclicOdd : CyclicOddCutAtLeast G r := by
    intro X hX hCyclic hNotThree
    have hCut : G.IsCyclicCut X := by
      refine ⟨nonempty_of_cyclicShore G X hCyclic.1,
        nonempty_of_cyclicShore G (Finset.univ \ X) hCyclic.2,
        hCyclic.1, hCyclic.2⟩
    have hBoundaryOdd : Odd (SimpleGraph.edgeBoundary G X).card :=
      odd_boundary_of_odd G hC X hX
    have hBoundaryAtLeastThree := hOdd X hX
    have hBoundaryAtLeastFive : 5 ≤ (SimpleGraph.edgeBoundary G X).card := by
      have hBoundaryOdd' := Nat.odd_iff.mp hBoundaryOdd
      omega
    have hLarge := hcuts X hCut hBoundaryOdd hBoundaryAtLeastFive
    have hBoundaryOdd' := Nat.odd_iff.mp hBoundaryOdd
    omega
  exact ⟨hOdd,
    hierarchyBoundaryCondition_of_cyclicOddCutAtLeast G r hr hC hCyclicOdd⟩

end SnarkBounds
