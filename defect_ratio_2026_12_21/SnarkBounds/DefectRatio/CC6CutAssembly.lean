module

public import SnarkBounds.DefectRatio.CC6CutGraph
public import SnarkBounds.CyclicConnectivity
public import SnarkBounds.SmallCuts
public import Cubic.CyclicParts.NontrivialProperAtom

@[expose] public section

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

/-- The strip and closure bounds suffice for the cyclic connectivity lower bound.
The shore-size premises are those used by the finite checks. -/
theorem cc6_cyclicallyAtLeast_of_local_bounds {k : Nat} [NeZero k]
    (W : Fin k → CC6Letter) (hg : (cc6WordGraph W).egirth = 6)
    (hconn : ∀ i, ((cc6SmallCutComposition W).blockGraph i).Connected)
    (hbridge : ∀ i, ((cc6SmallCutComposition W).blockGraph i).IsBridgeless)
    (hstrip : 3 ≤ k → ∀ (start : Fin (k - 1 + 1)) (len : Nat),
      0 < len → len ≤ 2 → ∀ S : Finset (CC6WordVertex W),
      S ⊆ (cc6SmallCutComposition W).stripVertices start len → 6 ≤ S.card →
      6 ≤ ((cc6SmallCutComposition W).stripBoundary start len S).card)
    (hclosure : k ≤ 2 → ∀ S : Finset (CC6WordVertex W),
      6 ≤ S.card → 6 ≤ (univ \ S).card →
      6 ≤ ((cc6WordGraph W).edgeBoundary S).card) :
    (cc6WordGraph W).CyclicallyAtLeast 6 := by
  have hg' : (cc6WordGraph W).egirth = ((6 : Nat) : ENat) := hg
  by_cases hk : 3 ≤ k
  · refine smallCut_cyclicallyAtLeast (cc6SmallCutComposition W) (cc6ConnectorPaths W)
      hconn hbridge (by decide) (by decide) (by omega) ?_
    intro start len hlen hlen' S hS hcyc
    exact hstrip hk start len hlen hlen' S hS (girth_le_card_of_cyclicShore hg' hcyc)
  · intro S hS
    exact hclosure (by omega) S (girth_le_card_of_cyclicShore hg' hS.2.2.1)
      (girth_le_card_of_cyclicShore hg' hS.2.2.2)

end SnarkBounds.DefectRatio
