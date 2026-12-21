module

public import SnarkBounds.DefectRatio.CC6CutGraph
public import SnarkBounds.SmallCuts
public import SnarkBounds.BlockJunctionWalk

@[expose] public section

namespace SnarkBounds.DefectRatio

open SimpleGraph

def cc6ToWord {k : Nat} [NeZero k] (i : Fin ((k - 1) + 1)) : Fin k :=
  Fin.cast (by have hk := NeZero.pos k; omega) i

def cc6ToBlock {k : Nat} [NeZero k] (i : Fin k) : Fin ((k - 1) + 1) :=
  Fin.cast (by have hk := NeZero.pos k; omega) i

theorem cc6BlockIndex_cast {k : Nat} [NeZero k]
    (i : Fin ((k - 1) + 1)) : cc6ToBlock (cc6ToWord i) = i := by
  apply Fin.ext
  simp [cc6ToBlock, cc6ToWord]

theorem cc6ToWord_eq_of_toBlock_eq {k : Nat} [NeZero k]
    {j : Fin k} {i : Fin ((k - 1) + 1)} (h : cc6ToBlock j = i) :
    j = cc6ToWord i := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simpa [cc6ToBlock, cc6ToWord] using hv

/-- The vertices of a composition block are exactly the vertices of its pole.
This is the vertex equivalence underlying the expected graph isomorphism. -/
def cc6_blockVertexEquiv {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (i : Fin ((k - 1) + 1)) :
    {x : CC6WordVertex W // (cc6SmallCutComposition W).blockOf x = i} ≃
      Fin (cc6PoleSize (W (cc6ToWord i))) where
  toFun x :=
    (cc6ToWord_eq_of_toBlock_eq (j := x.1.1) (i := i)
      (by simpa [cc6SmallCutComposition, cc6ToBlock] using x.2)) ▸ x.1.2
  invFun v := ⟨⟨cc6ToWord i, v⟩, by
    change cc6ToBlock (cc6ToWord i) = i
    exact cc6BlockIndex_cast i⟩
  left_inv x := by
    rcases x with ⟨⟨j, u⟩, hj⟩
    have hji : j = cc6ToWord i := by
      apply cc6ToWord_eq_of_toBlock_eq (j := j) (i := i)
      simpa [cc6SmallCutComposition, cc6ToBlock] using hj
    subst j
    apply Subtype.ext
    apply Sigma.ext
    · rfl
    · exact HEq.rfl
  right_inv _ := rfl
/-!
## Remaining block-transfer interfaces

The following statements are the intended next declarations, and are not
proved in this module yet:

* `cc6_blockGraph_iso`: for every `k ≥ 1`, the induced graph isomorphism
  between `(cc6SmallCutComposition W).blockGraph i` and
  `cc6PoleGraph (W (cc6ToWord i))`. The vertex map is
  `cc6_blockVertexEquiv`; the edge proof must use exact internal/junction edge
  separation, including the wraparound case when `k = 1`.
* For `2 ≤ k`, a `BlockJunctionData` instance with `blockOf x := x.1` and
  junction predicate `e ∈ Set.range (cc6SmallCutComposition W).junctionEdge`.
  The `k ≥ 2` hypothesis is necessary because a junction changes the block
  index. Its edge split follows from `SmallCutComposition.link_same_block`.
  Consecutive-junction return follows by showing distinct left and right
  terminals cannot coincide, using `cc6TerminalVert_injective`.
* Connectedness and bridgelessness of `cc6WordGraph W`, by transferring
  connected, bridgeless pole graphs across the deleted-junction block
  isomorphisms and reconnecting consecutive blocks through the three junctions.
  For `k = 1`, handle the circular closure edges explicitly.
-/

end SnarkBounds.DefectRatio
