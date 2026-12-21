module

public import SnarkBounds.CC4SevenBitSearch

@[expose] public section


/-!
# Local matchings of the neutral pole `N = (2,3; 0,4)`

`N` is the Petersen graph minus the adjacent vertices `0, 1`, relabelled as in
`cc4NPole` (`CC4DilutionBase.lean`); its terminals are `2, 3` (left) and `0, 4`
(right).  The internal edges are indexed `0, ..., 9` in the order of `cc4NEdges`.
The constraints and the search are those of `CC4SevenQLocal.lean`.
-/

namespace SnarkBounds.CC4SevenNLocal

open SnarkBounds.CC4SevenBits

/-- Vertex constraints of `N`: `(incident edge indices, exact)` for `v = 0, ..., 7`. -/
def nCons : List (List Nat × Bool) :=
  [
    ([0, 1], false),
    ([0, 2, 3], true),
    ([2, 4], false),
    ([5, 6], false),
    ([7, 8], false),
    ([1, 5, 9], true),
    ([3, 6, 7], true),
    ([4, 8, 9], true)]

/-- The 11 local matchings of `N` as bit words over the 10 internal edges. -/
def nLocal : List Nat :=
  [
    520, 296, 56, 644, 580, 266, 26, 326, 641, 577, 177]

theorem nChunk : levelsFrom nCons 0 10 [0] = nLocal := by
  decide +kernel

/-- Completeness: every vertex-valid word below `2 ^ 10` is a local matching of `N`. -/
theorem nLocal_complete (x : Nat) (hx : x < 2 ^ 10)
    (hv : ∀ c ∈ nCons, consB x c = true) : x ∈ nLocal := by
  have h := mem_levelsFrom_of_valid nCons x 10 hx hv
  rw [nChunk] at h
  exact h

end SnarkBounds.CC4SevenNLocal
