module

public import Cubic.Multigraph.IncBijection
public import Cubic.Multigraph.Simple
public import Cubic.Multigraph.Basics.Finiteness
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Simple graphs attached to multigraphs and multipoles

Three simple graphs on vertex sets, none of which needs a simplicity hypothesis, since loops and
parallel edges simply do not contribute to adjacency:

* `Graph.selectedSimpleGraph G S`: on the vertex set of a multigraph, two distinct vertices are
  adjacent when an edge of the selection `S` links them;
* `Graph.Multipole.selectedInternalGraph M S`: on the internal vertices, with adjacency from the
  selected edges `S` only. It is the restriction of `Graph.selectedSimpleGraph M.graph S` to the
  internal vertices (`selectedInternalGraph_adj_iff_selectedSimpleGraph`);
* `Graph.Multipole.internalGraph M`: the selected internal graph for the whole edge set,
  `M.selectedInternalGraph Set.univ`, so its adjacency comes from all edges.

Finiteness: when the edge support `E(M.graph)` is finite, the internal and selected internal graphs are
locally finite (`internalGraph_locallyFinite`, `selectedInternalGraph_locallyFinite`), through
`Graph.finite_of_linked`. The selected completion has its own instance in `SelectedCompletion.lean`.

The terminal-free multipole `Graph.Multipole.ofSimpleGraph H` of a simple graph `H` has internal
graph `H` itself (`internalGraphOfSimpleGraphIso`), which is the correspondence from simple-graph
constructions to the multipole framework.
-/

namespace Graph

variable {α β : Type*}

/-- The simple graph on the vertex set of a multigraph in which distinct vertices are adjacent when
an edge of `S` links them. -/
def selectedSimpleGraph (G : Graph α β) (S : Set β) : SimpleGraph G.vertexSet where
  Adj x y := (x : α) ≠ (y : α) ∧ ∃ e ∈ S, G.IsLink e x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨e, he, hl⟩ := h.2
    exact ⟨e, he, hl.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency in the selected simple graph: distinctness together with a selected linking edge. -/
theorem selectedSimpleGraph_adj_iff (G : Graph α β) (S : Set β) (x y : G.vertexSet) :
    (selectedSimpleGraph G S).Adj x y ↔ (x : α) ≠ (y : α) ∧ ∃ e ∈ S, G.IsLink e x y :=
  Iff.rfl

namespace Multipole

/-- The selected internal graph of a multipole: distinct internal vertices are adjacent when an edge
of the selection `S` links them. -/
def selectedInternalGraph (M : Multipole α β) (S : Set β) : SimpleGraph M.internal where
  Adj x y := (x : α) ≠ (y : α) ∧ ∃ e ∈ S, M.graph.IsLink e x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨e, he, hl⟩ := h.2
    exact ⟨e, he, hl.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency in the selected internal graph: distinctness together with a selected linking edge. -/
theorem selectedInternalGraph_adj_iff (M : Multipole α β) (S : Set β) (x y : M.internal) :
    (M.selectedInternalGraph S).Adj x y ↔ (x : α) ≠ (y : α) ∧ ∃ e ∈ S, M.graph.IsLink e x y :=
  Iff.rfl

/-- The internal graph of a multipole: the simple graph on the internal vertices in which distinct
internal vertices are adjacent when an edge of the multigraph links them. It is the selected internal
graph for the whole edge set (`internalGraph_eq_selectedInternalGraph_univ`). Loops and parallel edges
do not contribute, and no simplicity hypothesis is needed. -/
def internalGraph (M : Multipole α β) : SimpleGraph M.internal :=
  M.selectedInternalGraph Set.univ

/-- The internal graph is the selected internal graph for the whole edge set. -/
theorem internalGraph_eq_selectedInternalGraph_univ (M : Multipole α β) :
    M.internalGraph = M.selectedInternalGraph Set.univ :=
  rfl

/-- Adjacency in the internal graph: distinctness together with a linking edge. -/
theorem internalGraph_adj_iff (M : Multipole α β) (x y : M.internal) :
    M.internalGraph.Adj x y ↔ (x : α) ≠ (y : α) ∧ ∃ e, M.graph.IsLink e x y := by
  rw [internalGraph_eq_selectedInternalGraph_univ, selectedInternalGraph_adj_iff]
  simp

/-! ### Finiteness

Neighbourhoods are finite whenever the edge support `E(M.graph)` is finite: each neighbour is the far
end of a linking edge, which determines it (`Graph.finite_of_linked`). The instances are noncomputable
(they use `Fintype.ofFinite`); a computable `Fintype` of a neighbourhood is supplied by Mathlib when a
decidable adjacency relation and `Fintype` of the internal vertices are available. -/

/-- The selected internal graph is locally finite when the edge support is finite. -/
noncomputable instance selectedInternalGraph_locallyFinite (M : Multipole α β)
    [Finite M.graph.edgeSet] (S : Set β) : (M.selectedInternalGraph S).LocallyFinite :=
  fun x => @Fintype.ofFinite _ (Graph.finite_of_linked ((M.selectedInternalGraph S).neighborSet x)
    (fun y (e : M.graph.edgeSet) => e.1 ∈ S ∧ M.graph.IsLink e.1 x.1 y.1)
    (fun y hy => by
      obtain ⟨-, e, he, hl⟩ :=
        (M.selectedInternalGraph_adj_iff S x y).1 ((SimpleGraph.mem_neighborSet _ _ _).1 hy)
      exact ⟨⟨e, hl.edge_mem⟩, he, hl⟩)
    (fun _ _ _ hy hz => Subtype.ext (hy.2.right_unique hz.2)))

/-- The internal graph is locally finite when the edge support is finite. -/
noncomputable instance internalGraph_locallyFinite (M : Multipole α β)
    [Finite M.graph.edgeSet] : M.internalGraph.LocallyFinite :=
  fun x => @Fintype.ofFinite _ (Graph.finite_of_linked (M.internalGraph.neighborSet x)
    (fun y (e : M.graph.edgeSet) => M.graph.IsLink e.1 x.1 y.1)
    (fun y hy => by
      obtain ⟨-, e, he⟩ :=
        (M.internalGraph_adj_iff x y).1 ((SimpleGraph.mem_neighborSet _ _ _).1 hy)
      exact ⟨⟨e, he.edge_mem⟩, he⟩)
    (fun _ _ _ hy hz => Subtype.ext (hy.right_unique hz)))

/-- The selected internal graph is the selected simple graph of the multigraph, restricted to the
internal vertices. -/
theorem selectedInternalGraph_adj_iff_selectedSimpleGraph (M : Multipole α β) (S : Set β)
    (x y : M.internal) :
    (M.selectedInternalGraph S).Adj x y ↔
      (selectedSimpleGraph M.graph S).Adj ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ := by
  rw [selectedInternalGraph_adj_iff, selectedSimpleGraph_adj_iff]

/-- Selected adjacency of vertex values: the vertices `u` and `v` are distinct and joined by an edge of
the selection `S`. It is the adjacency of `selectedInternalGraph`, stated on vertex values, so that
statements need no membership proofs (`selAdj_iff_selectedInternalGraph`). -/
def SelAdj (M : Multipole α β) (S : Set β) (u v : α) : Prop :=
  u ≠ v ∧ ∃ e ∈ S, M.graph.IsLink e u v

/-- Selected adjacency is symmetric. -/
theorem selAdj_symm {M : Multipole α β} {S : Set β} {u v : α} (h : SelAdj M S u v) :
    SelAdj M S v u :=
  ⟨h.1.symm, by
    obtain ⟨e, he, hl⟩ := h.2
    exact ⟨e, he, Graph.isLink_comm.1 hl⟩⟩

/-- The adjacency of the selected internal graph is selected adjacency of the vertex values. -/
theorem selAdj_iff_selectedInternalGraph {M : Multipole α β} (S : Set β) (x y : M.internal) :
    (M.selectedInternalGraph S).Adj x y ↔ SelAdj M S x.1 y.1 :=
  selectedInternalGraph_adj_iff M S x y

/-- A terminal has at most one selected neighbour: its unique incident edge determines the neighbour. -/
theorem terminal_selAdj_eq {M : Multipole α β} {S : Set β} {z x w : α}
    (hz : z ∈ M.terminals) (hx : SelAdj M S z x) (hw : SelAdj M S z w) : x = w := by
  obtain ⟨hne, e, he, hl⟩ := hx
  obtain ⟨-, f, hf, hl'⟩ := hw
  have hinc : M.graph.Inc e z := hl.inc_left
  have hinc' : M.graph.Inc f z := hl'.inc_left
  have hef : e = f := by
    obtain ⟨g, -, hg⟩ := M.existsUnique_inc z hz
    exact (hg e hinc).trans (hg f hinc').symm
  subst hef
  rcases hl.symm.left_eq_or_eq hl' with h | h
  · exact absurd h.symm hne
  · exact h

/-- Walks of the full selected graph between internal vertices stay internal up to a shortening: the internal selected
graph reaches the same internal endpoints. Terminals have at most one selected neighbour (`terminal_selAdj_eq`). -/
theorem walk_internal_reach {M : Multipole α β} {S : Set β} (n : ℕ) :
    ∀ (a b : α) (q : (SimpleGraph.fromRel fun x y => SelAdj M S x y).Walk a b), q.length ≤ n →
      ∀ (ha : a ∈ M.internal) (hb : b ∈ M.internal),
        (M.selectedInternalGraph S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction n with
  | zero =>
    intro a b q hq ha hb
    cases q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h q' => simp at hq
  | succ n ih =>
    intro a b q hq ha hb
    cases q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons _ c _ h q' =>
      have hsa : SelAdj M S a c ∨ SelAdj M S c a := (SimpleGraph.fromRel_adj _ _ _).1 h |>.2
      have hcV : c ∈ M.graph.vertexSet := by
        rcases hsa with ⟨-, e, -, hl⟩ | ⟨-, e, -, hl⟩
        · exact hl.right_mem
        · exact hl.left_mem
      by_cases hc : c ∈ M.internal
      · have hadj : (M.selectedInternalGraph S).Adj ⟨a, ha⟩ ⟨c, hc⟩ := by
          rcases hsa with hsa | hsa
          · exact (selAdj_iff_selectedInternalGraph (M := M) S ⟨a, ha⟩ ⟨c, hc⟩).2 hsa
          · exact (selAdj_iff_selectedInternalGraph (M := M) S ⟨a, ha⟩ ⟨c, hc⟩).2 (selAdj_symm hsa)
        have hq' : q'.length ≤ n := by simp at hq; omega
        exact (SimpleGraph.Adj.reachable hadj).trans (ih c b q' hq' hc hb)
      · have hcT : c ∈ M.terminals := by
          by_contra hT
          exact hc ⟨hcV, hT⟩
        cases q' with
        | nil => exact absurd hb hc
        | @cons _ d _ h2 q'' =>
          have hsa2 : SelAdj M S c d ∨ SelAdj M S d c := (SimpleGraph.fromRel_adj _ _ _).1 h2 |>.2
          have hcd : SelAdj M S c d := by
            rcases hsa2 with h3 | h3
            · exact h3
            · exact selAdj_symm h3
          have hca : SelAdj M S c a := by
            rcases hsa with h3 | h3
            · exact selAdj_symm h3
            · exact h3
          have had : a = d := terminal_selAdj_eq hcT hca hcd
          subst had
          have hq'' : q''.length ≤ n := by simp at hq; omega
          exact ih a b q'' hq'' ha hb

/-- A reachability of the full selected graph between internal vertices gives reachability of the internal selected
graph. -/
theorem reachable_selectedInternal_of_fromRel {M : Multipole α β} {S : Set β} {u w : α}
    (hu : u ∈ M.internal) (hw : w ∈ M.internal)
    (h : (SimpleGraph.fromRel fun x y => SelAdj M S x y).Reachable u w) :
    (M.selectedInternalGraph S).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  obtain ⟨p⟩ := h
  exact walk_internal_reach p.length u w p le_rfl hu hw

/-- The terminal-free multipole of a simple graph `H`: the multigraph `Graph.ofSimpleGraph H` with
no terminal vertices. Its edges are the `Sym2` edges of `H`. -/
def ofSimpleGraph (H : SimpleGraph α) : Multipole α (Sym2 α) :=
  (Graph.ofSimpleGraph H).toMultipole

@[simp] theorem ofSimpleGraph_graph (H : SimpleGraph α) :
    (ofSimpleGraph H).graph = Graph.ofSimpleGraph H :=
  rfl

@[simp] theorem ofSimpleGraph_terminals (H : SimpleGraph α) :
    (ofSimpleGraph H).terminals = ∅ :=
  rfl

/-- Every vertex of the terminal-free multipole of `H` is internal. -/
@[simp] theorem ofSimpleGraph_internal (H : SimpleGraph α) :
    (ofSimpleGraph H).internal = Set.univ := by
  simp [ofSimpleGraph, Graph.toMultipole_internal]

/-- The internal graph of the terminal-free multipole of a simple graph `H` is `H`. -/
def internalGraphOfSimpleGraphIso (H : SimpleGraph α) :
    (ofSimpleGraph H).internalGraph ≃g H where
  toEquiv :=
    { toFun := fun x => (x : α)
      invFun := fun v => ⟨v, by rw [ofSimpleGraph_internal]; exact Set.mem_univ v⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun v => rfl }
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      exact ⟨h.ne, s(x.1, y.1), Set.mem_univ _, rfl, h⟩
    · rintro ⟨_, e, -, he1, he2⟩
      have hmem : s(x.1, y.1) ∈ H.edgeSet := by
        rw [← (show e = s(x.1, y.1) from he1)]
        exact he2
      exact hmem

/-! ### Selections through their trace on the edge set -/

/-- Selected adjacency depends only on the trace of the selection on the edge set. -/
theorem selAdj_iff_of_inter_eq {M : Multipole α β} {S T : Set β}
    (h : S ∩ E(M.graph) = T ∩ E(M.graph)) {u v : α} :
    M.SelAdj S u v ↔ M.SelAdj T u v := by
  have key : ∀ e, M.graph.IsLink e u v → (e ∈ S ↔ e ∈ T) := fun e hl => by
    have h' := Set.ext_iff.mp h e
    exact ⟨fun hS => (h'.mp ⟨hS, hl.edge_mem⟩).1, fun hT => (h'.mpr ⟨hT, hl.edge_mem⟩).1⟩
  constructor
  · rintro ⟨hne, e, he, hl⟩
    exact ⟨hne, e, (key e hl).1 he, hl⟩
  · rintro ⟨hne, e, he, hl⟩
    exact ⟨hne, e, (key e hl).2 he, hl⟩

/-- Equal traces on the edge set give equal selected internal graphs. -/
theorem selectedInternalGraph_eq_of_inter_eq {M : Multipole α β} {S T : Set β}
    (h : S ∩ E(M.graph) = T ∩ E(M.graph)) :
    M.selectedInternalGraph S = M.selectedInternalGraph T := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  exact (selAdj_iff_selectedInternalGraph S x y).trans
    ((selAdj_iff_of_inter_eq h).trans (selAdj_iff_selectedInternalGraph T x y).symm)

/-- Selections with equal traces on the edge set have isomorphic selected internal graphs (in fact equal,
see `selectedInternalGraph_eq_of_inter_eq`). -/
noncomputable def selectedInternalGraph_iso_of_inter_eq {M : Multipole α β} {S T : Set β}
    (h : S ∩ E(M.graph) = T ∩ E(M.graph)) :
    M.selectedInternalGraph S ≃g M.selectedInternalGraph T := by
  rw [selectedInternalGraph_eq_of_inter_eq h]

/-! ### Transport along incidence bijections -/

/-- An incidence bijection carries the selected internal graph of a multipole, for the selection pulled back
along it, to the selected internal graph of the image selection, through `IncBijection.internalEquiv`. -/
theorem selectedInternalGraph_incBijection {α' β' : Type*} {N : Multipole α' β'}
    (φ : IncBijection M N) (T : Set β') (x y : M.internal) :
    (M.selectedInternalGraph {e | ∃ h : e ∈ E(M.graph), (φ.edge ⟨e, h⟩).1 ∈ T}).Adj x y ↔
      (N.selectedInternalGraph T).Adj (φ.internalEquiv x) (φ.internalEquiv y) := by
  rw [selectedInternalGraph_adj_iff, selectedInternalGraph_adj_iff]
  simp only [IncBijection.internalEquiv_apply]
  constructor
  · rintro ⟨hne, e, ⟨h, hT⟩, hl⟩
    refine ⟨?_, (φ.edge ⟨e, h⟩).1, hT, ?_⟩
    · intro h'
      have hiv : internalVertex x = internalVertex y := φ.vertex.injective (Subtype.ext h')
      have hv : (internalVertex x).1 = (internalVertex y).1 := congrArg Subtype.val hiv
      exact hne hv
    · exact (φ.isLink_iff ⟨e, h⟩ (internalVertex x) (internalVertex y)).1 hl
  · rintro ⟨hne, f, hT, hl⟩
    have hfe : (φ.edge (φ.edge.symm ⟨f, hl.edge_mem⟩)).1 = f :=
      congrArg Subtype.val (φ.edge.apply_symm_apply _)
    have hl' : N.graph.IsLink (φ.edge (φ.edge.symm ⟨f, hl.edge_mem⟩)).1
        (φ.vertex (internalVertex x)).1 (φ.vertex (internalVertex y)).1 := by
      rw [hfe]
      exact hl
    refine ⟨?_, (φ.edge.symm ⟨f, hl.edge_mem⟩).1, ⟨(φ.edge.symm ⟨f, hl.edge_mem⟩).2, ?_⟩, ?_⟩
    · intro h'
      have hxy : x = y := Subtype.ext h'
      subst hxy
      exact hne rfl
    · show (φ.edge (φ.edge.symm ⟨f, hl.edge_mem⟩)).1 ∈ T
      rw [hfe]
      exact hT
    · exact (φ.isLink_iff (φ.edge.symm ⟨f, hl.edge_mem⟩) (internalVertex x) (internalVertex y)).2 hl'

end Multipole

end Graph
