module

public import Cubic.Basic

@[expose] public section

/-!
# Monotonicity of cyclic edge-connectivity bounds

A cyclic lower bound `d` implies every weaker bound `c <= d`.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A stronger cyclic-connectivity lower bound implies every weaker one. -/
theorem cyclicallyAtLeast_mono (G : SimpleGraph V) [DecidableRel G.Adj] {c d : Nat}
    (hcd : c ≤ d) (hConn : CyclicallyAtLeast G d) : CyclicallyAtLeast G c := by
  intro X hCut
  exact hcd.trans (hConn X hCut)

end SimpleGraph
