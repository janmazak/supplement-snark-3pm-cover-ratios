module

public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Finite neighbourhoods from finite edge support

Each neighbour of a vertex is joined to it by some linking edge, and that edge determines the
neighbour. So a set of such neighbours is finite whenever the edge type is finite, with no finiteness
of the vertex type. Finiteness of the edge type is taken on the actual edge support (`E(G)` as a
subtype), never on the ambient edge names.

`Graph.finite_of_linked` is the single lemma behind every neighbourhood finiteness of the multipole
layer: the `LocallyFinite` instances of `InternalGraph.lean` (`internalGraph_locallyFinite`,
`selectedInternalGraph_locallyFinite`) and of `SelectedCompletion.lean`
(`selectedCompletion_locallyFinite`) are `Fintype.ofFinite` applied to it. The neighbourhood
`Fintype` is therefore provided only by those instances, so every degree term uses one path.
-/

namespace Graph

/-- A set of vertices, each linked to a fixed vertex by an edge satisfying a relation `P`, is finite
when the edge type is finite: the chosen edge determines the vertex. -/
theorem finite_of_linked {ι V : Type*} [Finite ι] (S : Set V) (P : V → ι → Prop)
    (hex : ∀ y ∈ S, ∃ e, P y e) (huniq : ∀ y z e, P y e → P z e → y = z) : Finite S := by
  refine Finite.of_injective (fun y : S => Classical.choose (hex y y.2)) ?_
  intro y z hyz
  apply Subtype.ext
  have hy := Classical.choose_spec (hex y y.2)
  have hz := Classical.choose_spec (hex z z.2)
  change Classical.choose (hex y y.2) = Classical.choose (hex z z.2) at hyz
  rw [hyz] at hy
  exact huniq _ _ _ hy hz

end Graph
