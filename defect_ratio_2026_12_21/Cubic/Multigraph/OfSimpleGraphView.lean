module
public import Cubic.Multigraph.SimpleView
public import Cubic.Multigraph.CyclicallyAtLeastIso
public import Cubic.Multigraph.Bipartite
public import Cubic.Multigraph.Matching
public import Cubic.Multigraph.Regular
public import Cubic.Matching.Definitions
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
@[expose] public section

/-!
# The simple-graph view `ofSimpleGraph` (F2, partial)

For a simple graph `H` on `V`, Mathlib's `Graph.ofSimpleGraph H` has edges `Sym2 V`, with the edge
`s(x, y)` joining `x` and `y` exactly when `x ~ y` in `H`. This module records:

* `Graph.ofSimpleGraph_isLink_iff`: the links of the view;
* `Graph.ofSimpleGraph_simple`: the view is a `Graph.Simple` multigraph (no loops, at most one edge
  per endpoint pair), so the simple-graph correspondences of `Graph.SimpleView` apply;
* `Graph.edgeBoundary_ofSimpleGraph_eq`, `Graph.ncard_edgeBoundary_ofSimpleGraph`: the edge boundary
  of a finite vertex set in the view is the set of `H`-edges crossing it;
* `Graph.cyclicEdgeConnAtLeast_ofSimpleGraph_iff`: cyclic edge-connectivity of the view is the
  simple-graph notion `SimpleGraph.CyclicallyAtLeast H k`, via `Graph.cyclicEdgeConnAtLeast_iff_simple`
  and the isomorphism transport `SimpleGraph.cyclicallyAtLeast_iff_of_iso`.

Not included (left for the rest of F2): the cycle and girth correspondences
(`hasCycleOn_ofSimpleGraph_iff`, `girthAtLeast_ofSimpleGraph_iff`) and `bridgeFree_ofSimpleGraph_iff`.
-/

namespace Graph

variable {V : Type*}

theorem ofSimpleGraph_isLink_iff (H : SimpleGraph V) (e : Sym2 V) (x y : V) :
    (ofSimpleGraph H).IsLink e x y ↔ e = s(x, y) ∧ e ∈ H.edgeSet :=
  Iff.rfl

/-- The simple-graph view of a simple graph is a simple multigraph. -/
instance ofSimpleGraph_simple (H : SimpleGraph V) : (ofSimpleGraph H).Simple where
  toLoopless := ⟨fun e x hl => by
    obtain ⟨rfl, hE⟩ := (ofSimpleGraph_isLink_iff H e x x).1 hl
    exact H.irrefl ((SimpleGraph.mem_edgeSet H).1 hE)⟩
  eq_of_isLink := fun e f x y he hf => by
    obtain ⟨rfl, _⟩ := (ofSimpleGraph_isLink_iff H e x y).1 he
    obtain ⟨rfl, _⟩ := (ofSimpleGraph_isLink_iff H f x y).1 hf
    rfl

/-- The edge boundary of a finite vertex set in the simple-graph view is the set of `H`-edges
crossing it. -/
theorem edgeBoundary_ofSimpleGraph_eq [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) :
    (ofSimpleGraph H).edgeBoundary (X : Set V) = ↑(SimpleGraph.edgeBoundary H X) := by
  ext e
  rw [Finset.mem_coe]
  constructor
  · rintro ⟨x, hx, y, hy, hl⟩
    obtain ⟨rfl, hE⟩ := (ofSimpleGraph_isLink_iff H e x y).1 hl
    unfold SimpleGraph.edgeBoundary
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨hE, x, Finset.mem_coe.1 hx, y, fun h => hy (Finset.mem_coe.2 h), rfl⟩
  · intro he
    unfold SimpleGraph.edgeBoundary at he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨hE, x, hx, y, hy, rfl⟩ := he
    exact ⟨x, Finset.mem_coe.2 hx, y, fun h => hy (Finset.mem_coe.1 h),
      (ofSimpleGraph_isLink_iff H _ x y).2 ⟨rfl, hE⟩⟩

/-- The number of edges of the view leaving a finite vertex set is the simple-graph boundary size. -/
theorem ncard_edgeBoundary_ofSimpleGraph [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) :
    ((ofSimpleGraph H).edgeBoundary (X : Set V)).ncard = (SimpleGraph.edgeBoundary H X).card := by
  rw [edgeBoundary_ofSimpleGraph_eq, Set.ncard_coe_finset]

/-- The cyclic edge-connectivity of the simple-graph view is the simple-graph cyclic connectivity
of `H`. -/
theorem cyclicEdgeConnAtLeast_ofSimpleGraph_iff [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (k : ℕ) :
    (ofSimpleGraph H).CyclicEdgeConnAtLeast k ↔ H.CyclicallyAtLeast k := by
  classical
  have : Fintype (ofSimpleGraph H).vertexSet := Fintype.ofFinite _
  rw [cyclicEdgeConnAtLeast_iff_simple]
  exact SimpleGraph.cyclicallyAtLeast_iff_of_iso _ _ (toSimpleGraphOfSimpleGraphIso H) k

/-- A simple graph is cubic exactly when every vertex of its simple-graph view has degree three. -/
theorem isCubic_iff_ofSimpleGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∀ v ∈ (ofSimpleGraph G).vertexSet, (ofSimpleGraph G).degree v = 3) ↔
      SimpleGraph.IsCubic G := by
  constructor
  · intro h v
    have hv := h v (Set.mem_univ v)
    rwa [degree_ofSimpleGraph] at hv
  · intro h v _
    rw [degree_ofSimpleGraph]
    exact h v

/-- `G - S` of a simple view is bipartite iff the simple graph minus `S` is 2-colourable. -/
theorem isBipartite_deleteEdges_ofSimpleGraph_iff {V : Type*} (H : SimpleGraph V)
    (S : Set (Sym2 V)) :
    ((Graph.ofSimpleGraph H).deleteEdges S).IsBipartite ↔
      (H \ SimpleGraph.fromEdgeSet S).Colorable 2 := by
  have hadj_iff : ∀ x y : V,
      (H \ SimpleGraph.fromEdgeSet S).Adj x y ↔ H.Adj x y ∧ s(x, y) ∉ S := by
    intro x y
    simp only [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro ⟨hxy, hnot⟩
      exact ⟨hxy, fun hs => hnot ⟨hs, hxy.ne⟩⟩
    · rintro ⟨hxy, hnot⟩
      exact ⟨hxy, fun hs => hnot hs.1⟩
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if c v then (0 : Fin 2) else 1) ?_⟩
    intro x y hxy
    have ⟨hH, hS⟩ := (hadj_iff x y).1 hxy
    have hlink : ((Graph.ofSimpleGraph H).deleteEdges S).IsLink s(x, y) x y := by
      rw [deleteEdges_isLink]
      exact ⟨(ofSimpleGraph_isLink_iff H s(x, y) x y).2
        ⟨rfl, (SimpleGraph.mem_edgeSet H).2 hH⟩, hS⟩
    have hne := hc hlink
    cases hx : c x <;> cases hy : c y <;> simp_all
  · rintro ⟨col⟩
    refine ⟨fun v => decide (col v = 0), ?_⟩
    intro e x y hl
    rw [deleteEdges_isLink] at hl
    obtain ⟨hl', hS⟩ := hl
    obtain ⟨rfl, he⟩ := (ofSimpleGraph_isLink_iff H e x y).1 hl'
    have hxy : (H \ SimpleGraph.fromEdgeSet S).Adj x y :=
      (hadj_iff x y).2 ⟨(SimpleGraph.mem_edgeSet H).1 he, hS⟩
    have hne := col.valid hxy
    have hx2 : col x = 0 ∨ col x = 1 := by omega
    have hy2 : col y = 0 ∨ col y = 1 := by omega
    rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1 <;> simp_all

/-- A set of edges of `H` is a perfect matching of the simple view iff it is a perfect matching
of `H` in the `Cubic.Matching` sense. -/
theorem isPerfectMatching_ofSimpleGraph_set_iff {V : Type*} [Fintype V] (H : SimpleGraph V)
    {S : Set (Sym2 V)} (hS : S ⊆ H.edgeSet) :
    (Graph.ofSimpleGraph H).IsPerfectMatching S ↔
      Cubic.Matching.PerfectMatching H (SimpleGraph.fromEdgeSet S) := by
  classical
  have hle : SimpleGraph.fromEdgeSet S ≤ H := by
    intro x y hxy
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    exact (SimpleGraph.mem_edgeSet H).1 (hS hxy.1)
  constructor
  · rintro ⟨_, _, hcov⟩
    refine ⟨hle, fun v => ?_⟩
    obtain ⟨e, ⟨heS, hinc⟩, huniq⟩ := hcov v (Set.mem_univ v)
    obtain ⟨heH, hv⟩ := (ofSimpleGraph_inc H).1 hinc
    let w : V := Sym2.Mem.other hv
    have hew : s(v, w) = e := Sym2.other_spec hv
    have hne : v ≠ w := by
      intro hvw
      have hadj : H.Adj v w := (SimpleGraph.mem_edgeSet H).1 (hew ▸ heH)
      exact H.ne_of_adj hadj hvw
    have hw_mem : w ∈ (SimpleGraph.fromEdgeSet S).neighborSet v := by
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.fromEdgeSet_adj]
      exact ⟨hew.symm ▸ heS, hne⟩
    have hset : (SimpleGraph.fromEdgeSet S).neighborSet v = {w} := by
      ext u
      rw [Set.mem_singleton_iff, SimpleGraph.mem_neighborSet, SimpleGraph.fromEdgeSet_adj]
      constructor
      · rintro ⟨huS, hvu⟩
        have hinc_u : (ofSimpleGraph H).Inc s(v, u) v :=
          (ofSimpleGraph_inc H).2 ⟨hS huS, Sym2.mem_mk_left v u⟩
        have heq : s(v, u) = e := huniq s(v, u) ⟨huS, hinc_u⟩
        have heq' : s(v, u) = s(v, w) := heq.trans hew.symm
        rcases Sym2.eq_iff.1 heq' with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd h.symm hvu
      · rintro rfl
        exact ⟨hew.symm ▸ heS, hne⟩
    unfold Cubic.Matching.degree
    rw [hset, Set.ncard_singleton]
  · rintro ⟨_, hdeg⟩
    refine ⟨hS, fun e _ x hl => ofSimpleGraph_not_isLoopAt H e x hl, fun v _ => ?_⟩
    have hcard : ((SimpleGraph.fromEdgeSet S).neighborSet v).ncard = 1 := hdeg v
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.1 hcard
    have hw_mem : w ∈ (SimpleGraph.fromEdgeSet S).neighborSet v := by
      rw [hw]; exact Set.mem_singleton w
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.fromEdgeSet_adj] at hw_mem
    refine ⟨s(v, w), ⟨hw_mem.1, (ofSimpleGraph_inc H).2 ⟨hS hw_mem.1, Sym2.mem_mk_left v w⟩⟩, ?_⟩
    rintro e ⟨heS, hinc⟩
    obtain ⟨heH, hv⟩ := (ofSimpleGraph_inc H).1 hinc
    let u : V := Sym2.Mem.other hv
    have heu : s(v, u) = e := Sym2.other_spec hv
    have hne : v ≠ u := by
      intro hvu
      exact H.ne_of_adj ((SimpleGraph.mem_edgeSet H).1 (heu ▸ heH)) hvu
    have hu_mem : u ∈ (SimpleGraph.fromEdgeSet S).neighborSet v := by
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.fromEdgeSet_adj]
      exact ⟨heu.symm ▸ heS, hne⟩
    rw [hw, Set.mem_singleton_iff] at hu_mem
    rw [← heu, hu_mem]

/-- The simple view is cubic (multipole form) iff every vertex has degree 3. -/
theorem isCubic_toMultipole_ofSimpleGraph {V : Type*} [Fintype V] (H : SimpleGraph V) :
    (Graph.ofSimpleGraph H).toMultipole.IsCubic ↔ ∀ v, Cubic.Matching.degree H v = 3 := by
  classical
  have hdeg : ∀ v, Cubic.Matching.degree H v = H.degree v := by
    intro v
    unfold Cubic.Matching.degree
    have h' := SimpleGraph.card_neighborSet_eq_degree H v
    rw [Set.fintypeCard_eq_ncard] at h'
    exact h'
  have hfin : E(Graph.ofSimpleGraph H).Finite := Set.toFinite _
  constructor
  · rintro ⟨_, hcub⟩ v
    rw [hdeg v, ← degree_ofSimpleGraph]
    exact hcub v (by simp [toMultipole_internal])
  · intro h
    refine ⟨hfin, fun v _ => ?_⟩
    change (ofSimpleGraph H).degree v = 3
    rw [degree_ofSimpleGraph, ← hdeg v]
    exact h v

end Graph
