module

public import Cubic.Multigraph.VertexDeletionParity
public import SnarkBounds.CC6PairedData

@[expose] public section


/-!
# The paired cyclic-connectivity-six family `H_{k,l}`

Definitions only. `H_{k,l}` is the circuit superposition of the word
`(A^(2k) B^(2l))^2` of `thm:cc6pairedinterval` (`an earlier extended-results draft`),
built from the checked reordered circuit data in `CC6PairedRepair` and
`CC6PairedData`. It has `4k` active cells `A = P_3` and `4l` neutral cells
`B`, and is defined for `k >= 1`, `l >= 0`, as in the paper.

The premises and the interval statement are in `PaperStatements.lean`.
Nothing here asserts a graph-theoretic property of `H_{k,l}`.
-/

namespace SnarkBounds

open Cubic.CircuitSuperposition

open SimpleGraph

/-- Vertex type of `H_{k,l}`. -/
abbrev cc6PairedVertex (k l : Nat) (hk : 0 < k) :=
  CircuitSuperpositionVertex (cc6PairedCircuitData k l hk (cc6PairedCircuitData_proved k l hk))
    cc6ProperSuperedge

/-- The paired graph `H_{k,l}` of the word `(A^(2k) B^(2l))^2`. -/
noncomputable def cc6PairedH (k l : Nat) (hk : 0 < k) : SimpleGraph (cc6PairedVertex k l hk) :=
  cc6PairedGraph k l hk (cc6PairedCircuitData_proved k l hk)

noncomputable instance cc6PairedH_decidableRel (k l : Nat) (hk : 0 < k) :
    DecidableRel (cc6PairedH k l hk).Adj :=
  Classical.decRel _

/-- Vertex-deletion resistance `rho(G)`, the minimum number of vertices whose
deletion leaves a 3-edge-colourable graph (the resistance of the paper,
not the flow resistance `r_f`). -/
noncomputable def cc6PairedResistance {V : Type*}
    (G : SimpleGraph V) : Nat :=
  sInf {k : Nat | ∃ D : Finset V, D.card = k ∧
    (Graph.ofSimpleGraph G).DelColourable (D : Set V)}

/-- Parameters `(k, l)` of the paper's interval family for `p/q` in `[98/99,1)`
and scale `t >= 1`:
`k = 19 t (q-p)` and `l = t (99p-98q)` when `98q < 99p`; at the endpoint
`98q = 99p` the proof of `thm:cc6pairedinterval` uses `l = 0` and `k = 2t+1`. -/
def cc6PairedParams (p q t : Nat) : Nat × Nat :=
  if 98 * q = 99 * p then (2 * t + 1, 0)
  else (19 * t * (q - p), t * (99 * p - 98 * q))

end SnarkBounds
