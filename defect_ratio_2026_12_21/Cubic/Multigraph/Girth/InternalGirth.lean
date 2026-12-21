module

public import Cubic.Multigraph.InternalGraph
public import Cubic.Multigraph.CyclicConnectivity

@[expose] public section

/-!
# Internal girth and the full selected graph

Girth passes to subgraphs: a walk or an elementary cycle of a subgraph is a walk or a cycle of the
ambient graph with the same length, edges and tails.

* `Graph.Walk.ofLE`, `Graph.Walk.Cycle.ofLE`: restriction-free transport along `G ≤ H`;
* `Graph.GirthAtLeast.of_le`: girth at least `k` in `H` gives girth at least `k` in every `G ≤ H`;
* `Graph.Multipole.girthAtLeast_internal`: girth of a multipole gives girth of its internal part
  `M.graph.induce M.internal` (the multigraph on the non-terminal vertices);
* `Graph.selectedSimpleGraph_univ`: with every edge selected, the selected simple graph is the
  simple graph `G.toSimpleGraph` of the multigraph (the analogue of the completion graph with all
  edges selected).
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- A walk of a subgraph is a walk of the ambient graph, with the same vertices and edges. -/
def Walk.ofLE (h : G ≤ H) : {x y : α} → G.Walk x y → H.Walk x y
  | _, _, .nil x => .nil x
  | _, _, .cons e hl p => .cons e (IsLink.mono h hl) (Walk.ofLE h p)

/-- Restriction along an inclusion keeps the length of a walk. -/
@[simp] theorem Walk.length_ofLE (h : G ≤ H) {x y : α} (p : G.Walk x y) :
    (Walk.ofLE h p).length = p.length := by
  induction p with
  | nil => rfl
  | cons e hl p ih => simp only [Walk.ofLE, Walk.length_cons, ih]

/-- Restriction along an inclusion keeps the edges of a walk. -/
@[simp] theorem Walk.edges_ofLE (h : G ≤ H) {x y : α} (p : G.Walk x y) :
    (Walk.ofLE h p).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons e hl p ih => simp only [Walk.ofLE, Walk.edges_cons, ih]

/-- Restriction along an inclusion keeps the tails of a walk. -/
@[simp] theorem Walk.tails_ofLE (h : G ≤ H) {x y : α} (p : G.Walk x y) :
    (Walk.ofLE h p).tails = p.tails := by
  induction p with
  | nil => rfl
  | cons e hl p ih => simp only [Walk.ofLE, Walk.tails, ih]

/-- Restriction along an inclusion keeps the vertices of a walk. -/
@[simp] theorem Walk.vertices_ofLE (h : G ≤ H) {x y : α} (p : G.Walk x y) :
    (Walk.ofLE h p).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | cons e hl p ih => simp only [Walk.ofLE, Walk.vertices, ih]

/-- An elementary cycle of a subgraph is an elementary cycle of the ambient graph. -/
def Walk.Cycle.ofLE (h : G ≤ H) (C : Graph.Walk.Cycle (G := G)) :
    Graph.Walk.Cycle (G := H) where
  base := C.base
  walk := Walk.ofLE h C.walk
  nonempty := by rw [Walk.length_ofLE]; exact C.nonempty
  trail := by
    change (Walk.ofLE h C.walk).edges.Nodup
    rw [Walk.edges_ofLE]
    exact C.trail
  simple := by
    rw [Walk.tails_ofLE]
    exact C.simple

/-- Restriction along an inclusion keeps the vertex support of an elementary cycle. -/
theorem Walk.Cycle.vertexSupport_ofLE (h : G ≤ H) (C : Graph.Walk.Cycle (G := G)) :
    (Walk.Cycle.ofLE h C).vertexSupport = C.vertexSupport := by
  show {z | z ∈ (Walk.ofLE h C.walk).vertices} = {z | z ∈ C.walk.vertices}
  rw [Walk.vertices_ofLE]

/-- Girth at least `k` passes from an ambient graph to every subgraph. -/
theorem GirthAtLeast.of_le {k : ℕ} (h : G ≤ H) (hH : H.GirthAtLeast k) : G.GirthAtLeast k := by
  intro C
  have h1 : (Walk.Cycle.ofLE h C).walk.length = C.walk.length := Walk.length_ofLE h C.walk
  have h2 := hH (Walk.Cycle.ofLE h C)
  omega

namespace Multipole

variable {M : Multipole α β}

/-- The internal part of a multipole, as a multigraph on its non-terminal vertices, inherits the
girth of the multipole. -/
theorem girthAtLeast_internal {k : ℕ} (hM : M.graph.GirthAtLeast k) :
    (M.graph.induce M.internal).GirthAtLeast k :=
  GirthAtLeast.of_le (Graph.induce_le Set.sdiff_subset) hM

end Multipole

/-- With every edge selected, the selected simple graph is the simple graph of the multigraph. -/
theorem selectedSimpleGraph_univ (G : Graph α β) :
    selectedSimpleGraph G Set.univ = G.toSimpleGraph := by
  ext x y
  simp only [selectedSimpleGraph_adj_iff, Graph.toSimpleGraph, Set.mem_univ, true_and]
  constructor
  · rintro ⟨hne, e, hl⟩
    exact ⟨fun h => hne (congrArg Subtype.val h), e, hl⟩
  · rintro ⟨hne, e, hl⟩
    exact ⟨fun h => hne (Subtype.ext h), e, hl⟩

end Graph
