module
public import Cubic.Multigraph.Transport
@[expose] public section

/-!
# Vertex-transitive multigraphs

A multigraph `G` is vertex-transitive when every ordered pair of its actual vertices is carried
onto each other by an isomorphism of `G` onto itself (`Graph.Iso G G`, which relabels vertices
and edges bijectively and preserves incidence). The predicate uses the whole-type isomorphisms of
`Graph.Iso`; only the actual vertices `V(G)` are quantified over.
-/

namespace Graph

variable {α β : Type*}

/-- `G` is vertex-transitive: for all actual vertices `u, v` some automorphism `f` of `G` sends
`u` to `v`. -/
def IsVertexTransitive (G : Graph α β) : Prop :=
  ∀ u ∈ V(G), ∀ v ∈ V(G), ∃ f : Graph.Iso G G, f.vertexEquiv u = v

end Graph
