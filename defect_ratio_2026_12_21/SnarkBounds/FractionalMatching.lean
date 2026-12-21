module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- Linear objective function evaluated on a perfect matching M. -/
def objective (c : Sym2 V → ℚ) (G : SimpleGraph V) [DecidableRel G.Adj] (M : Cubic.Matching.PerfectMatchingEdges G) : ℚ :=
  ∑ e ∈ M.val, c e







end SnarkBounds
