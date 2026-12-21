module

public import SnarkBounds.MaskReflection
public import SnarkBounds.PetersenThreePole.Tables

@[expose] public section


/-!
# Tables for the cut classification of the pole `cc4NPole`

The eight-vertex pole `N` of `SnarkBounds.CC4NPoleFacts`, restated on `Fin 8` by its
neighbour lists, with the terminal set `{0, 2, 3, 4}` (the two vertices of each connector).
The two-cut and three-cut classifications are decided on masks `m < 2 ^ 8` in blocks of 32
masks (`SnarkBounds.CC4NPole.Blocks0` to `Blocks3`), assembled by `mask_of_blocks`.
-/

namespace SnarkBounds

/-- Neighbour lists of the pole `N` on `Fin 8`. -/
def cc4NNbrs : List (List Nat) :=
  [[1, 5], [0, 2, 6], [1, 7], [5, 6], [6, 7], [0, 3, 7], [1, 3, 4], [2, 4, 5]]

/-- Adjacency table of `N`, for kernel-cheap checks. -/
def cc4NAdjTbl (i j : Fin 8) : Bool :=
  (cc4NNbrs.getD i.val []).contains j.val

/-- The four terminals of `N`. -/
def cc4NTerminals : Finset (Fin 8) := {0, 2, 3, 4}

end SnarkBounds
