module

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

/-!
# Multipoles on Mathlib multigraphs

A multipole is a multigraph `G : Graph α β` (loops and parallel edges allowed) together with a set
of terminal vertices. Each terminal has exactly one incident edge, which is not a loop: the
terminal is the free end of that dangling edge. Every edge therefore has two end vertices, as in
ba-graph (one terminal vertex per dangling edge), and all multigraph notions apply to the multipole
unchanged. The vertices of `G` that are not terminals are the internal vertices; properties of the
multipole (cubicity, proper colourings, factors) are required at internal vertices only.

A multigraph is the multipole with no terminals (`Graph.toMultipole`).
-/

namespace Graph

/-- A multipole: a multigraph with terminal vertices, each the free end of one dangling edge. -/
@[ext]
structure Multipole (α β : Type*) where
  /-- The underlying multigraph, terminals included. -/
  graph : Graph α β
  /-- The terminal vertices (free ends of dangling edges). -/
  terminals : Set α
  terminals_subset : terminals ⊆ V(graph)
  existsUnique_inc : ∀ t ∈ terminals, ∃! e, graph.Inc e t
  not_isLoopAt : ∀ t ∈ terminals, ∀ e, ¬ graph.IsLoopAt e t

namespace Multipole

variable {α β κ : Type*} (M : Multipole α β)

/-- The internal vertices: the vertices of the multigraph that are not terminals. -/
def internal : Set α := V(M.graph) \ M.terminals

/-- A proper edge colouring of a multipole: at every internal vertex, no loop and no two distinct
incident edges of the same colour. Terminals impose no condition. -/
def IsProperColouring (c : β → κ) : Prop :=
  ∀ x ∈ M.internal, (∀ e, ¬ M.graph.IsLoopAt e x) ∧
    ∀ e f, M.graph.Inc e x → M.graph.Inc f x → c e = c f → e = f

variable {M}

/-- The edge at a terminal is unique. -/
lemma eq_of_inc_terminal {t : α} {e f : β} (ht : t ∈ M.terminals) (he : M.graph.Inc e t)
    (hf : M.graph.Inc f t) : e = f :=
  (M.existsUnique_inc t ht).unique he hf

/-- A labelling of the terminals by `Fin t` gives exactly `t` terminals: the cardinality of the terminal set is `t`. -/
theorem natCard_terminals_eq {t : ℕ} (label : Fin t ≃ M.terminals) :
    Nat.card M.terminals = t := by
  rw [Nat.card_congr label.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

end Multipole

variable {α β : Type*}

/-- A multigraph as the multipole with no terminals. -/
def toMultipole (G : Graph α β) : Multipole α β where
  graph := G
  terminals := ∅
  terminals_subset := Set.empty_subset _
  existsUnique_inc := fun _ ht => absurd ht (Set.notMem_empty _)
  not_isLoopAt := fun _ ht => absurd ht (Set.notMem_empty _)

@[simp] lemma toMultipole_internal (G : Graph α β) : G.toMultipole.internal = V(G) := by
  simp [Multipole.internal, toMultipole]

end Graph
