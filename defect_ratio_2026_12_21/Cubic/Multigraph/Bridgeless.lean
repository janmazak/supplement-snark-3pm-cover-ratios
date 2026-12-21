module

public import Cubic.Basic
public import Cubic.Multigraph.CyclicCut
public import Cubic.Multigraph.OfSimpleGraphView
public import Cubic.Multigraph.ShoreCycle

meta import Mathlib.Tactic.Set

@[expose] public section

/-!
# Bridgelessness of multigraphs

`IsBridgeless G`: every cut `S | V(G) \ S` with both shores nonempty has at least two edges.
Parallel edges count separately, so a cut through a digon counts both edges. For a finite edge set
`E(G)` this is `EdgeConnAtLeast 2`, which holds by definition. For a finite simple graph `H` with
finite `H.edgeSet`, the simple-graph view `Graph.ofSimpleGraph H` is bridgeless exactly when `H` is
connected and edge-guarded bridgeless (`SimpleGraph.IsBridgeless H`, `isBridgeless_ofSimpleGraph_iff`).

Batch 2 items C1 (`IsBridgeless`) and C2 (`isBridgeless_of_cubic_cyclic_two`). A cubic finite
multigraph that is cyclically 2-edge-connected is bridgeless: a cut with at most one boundary edge
has cycles on both shores (B4), so it is a cyclic cut with fewer than two edges.
-/

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- Every cut `S | V(G) \ S` with nonempty shores has at least two boundary edges.
Cuts are measured with `Set.ncard`, so an infinite boundary counts as `0` and the condition fails
on such a cut; the notion is meaningful for finite edge support. -/
def IsBridgeless (G : Graph α β) : Prop :=
  ∀ S : Set α, S ⊆ V(G) → S.Nonempty → (V(G) \ S).Nonempty → 2 ≤ (G.edgeBoundary S).ncard

/-- Bridgelessness is, by definition, edge-connectivity at least two. -/
theorem isBridgeless_iff_edgeConnAtLeast_two :
    G.IsBridgeless ↔ G.EdgeConnAtLeast 2 :=
  Iff.rfl

/-- The boundary of the vertex-complement of a shore is the boundary of the shore. -/
theorem edgeBoundary_diff_vertexSet (G : Graph α β) {S : Set α} (_hS : S ⊆ V(G)) :
    G.edgeBoundary (V(G) \ S) = G.edgeBoundary S := by
  ext e
  constructor
  · rintro ⟨x, hx, y, hy, hl⟩
    have hyS : y ∈ S := by
      by_contra h
      exact hy ⟨hl.right_mem, h⟩
    exact ⟨y, hyS, x, fun h => hx.2 h, hl.symm⟩
  · rintro ⟨x, hx, y, hy, hl⟩
    exact ⟨y, ⟨hl.right_mem, hy⟩, x, fun h => h.2 hx, hl.symm⟩

/-- A finite cubic multigraph that is cyclically 2-edge-connected is bridgeless (CCI
`isBridgeless_of_cubic_cyclic_two`, batch 2 item C2). -/
theorem isBridgeless_of_cubic_cyclic_two [Finite E(G)] (hV : V(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3) (h : G.CyclicEdgeConnAtLeast 2) :
    G.IsBridgeless := by
  intro S hS hSne hcompl
  by_contra hlt
  push Not at hlt
  have hE : E(G).Finite := Set.toFinite _
  have hbS : (G.edgeBoundary S).ncard ≤ 1 := by omega
  have hcycS : G.HasCycleOn S := hasCycleOn_of_cubic_small_boundary hE hV hC hS hSne hbS
  have hbC : (G.edgeBoundary (V(G) \ S)).ncard ≤ 1 := by
    rw [edgeBoundary_diff_vertexSet G hS]
    exact hbS
  have hcycC : G.HasCycleOn (V(G) \ S) :=
    hasCycleOn_of_cubic_small_boundary hE hV hC Set.sdiff_subset hcompl hbC
  have hcut : G.IsCyclicCut S := ⟨hS, hcycS, hcycC⟩
  have hlt2 : (G.edgeBoundary S).ncard < 2 := by omega
  exact not_cyclicEdgeConnAtLeast_of_isCyclicCut hcut hlt2 h

/-- For a simple graph with finite edge set, the simple-graph view `Graph.ofSimpleGraph H` is
bridgeless exactly when `H` is connected and edge-guarded bridgeless (`SimpleGraph.IsBridgeless H`).
Finiteness of the edge set is needed because the cut form counts boundaries with `Set.ncard`. -/
theorem isBridgeless_ofSimpleGraph_iff {V : Type*} (H : SimpleGraph V) [Finite H.edgeSet] :
    (ofSimpleGraph H).IsBridgeless ↔ H.Preconnected ∧ SimpleGraph.IsBridgeless H := by
  constructor
  · intro hb
    refine ⟨fun u v => ?_, fun e he hbr => ?_⟩
    · by_contra hr
      set S : Set V := {x | H.Reachable u x} with hSdef
      have hbd := hb S (Set.subset_univ _) ⟨u, SimpleGraph.Reachable.refl u⟩
        ⟨v, Set.mem_univ v, fun h => hr h⟩
      have hempty : (ofSimpleGraph H).edgeBoundary S = ∅ := by
        ext e
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨x, hx, y, hy, hl⟩
        obtain ⟨rfl, hE⟩ := (ofSimpleGraph_isLink_iff H e x y).1 hl
        have hx' : H.Reachable u x := hx
        exact hy (hx'.trans ((SimpleGraph.mem_edgeSet H).1 hE).reachable)
      rw [hempty, Set.ncard_empty] at hbd
      omega
    · obtain ⟨a, b, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
      have hbr' := (SimpleGraph.isBridge_iff).1 hbr
      set S : Set V := {x | (H.deleteEdges {s(a, b)}).Reachable a x} with hSdef
      have hbd := hb S (Set.subset_univ _) ⟨a, SimpleGraph.Reachable.refl a⟩
        ⟨b, Set.mem_univ b, fun h => hbr' h⟩
      have hsub : (ofSimpleGraph H).edgeBoundary S ⊆ {s(a, b)} := by
        rintro f ⟨x, hx, y, hy, hl⟩
        obtain ⟨rfl, hE⟩ := (ofSimpleGraph_isLink_iff H f x y).1 hl
        by_cases hxy : s(x, y) = s(a, b)
        · rw [hxy]
          exact Set.mem_singleton _
        · exfalso
          have hx' : (H.deleteEdges {s(a, b)}).Reachable a x := hx
          have hadj : (H.deleteEdges {s(a, b)}).Adj x y :=
            SimpleGraph.deleteEdges_adj.2
              ⟨(SimpleGraph.mem_edgeSet H).1 hE, fun hm => hxy (Set.mem_singleton_iff.mp hm)⟩
          exact hy (hx'.trans hadj.reachable)
      have hle := (Set.ncard_le_ncard hsub (Set.finite_singleton _))
      rw [Set.ncard_singleton] at hle
      omega
  · rintro ⟨hP, hB⟩ S _ hSne hcompl
    have hfin : (ofSimpleGraph H).edgeBoundary S |>.Finite :=
      Set.Finite.subset (Set.toFinite H.edgeSet) fun f hf => by
        obtain ⟨x, _, y, _, hl⟩ := hf
        exact ((ofSimpleGraph_isLink_iff H f x y).1 hl).2
    by_contra hlt
    have hle : ((ofSimpleGraph H).edgeBoundary S).ncard ≤ 1 := by omega
    obtain ⟨x, hxS⟩ := hSne
    obtain ⟨y, hyS⟩ := hcompl
    obtain ⟨p0⟩ := hP x y
    obtain ⟨d0, -, hd0a, hd0b⟩ := p0.exists_boundary_dart S hxS hyS.2
    have hmem0 : d0.edge ∈ (ofSimpleGraph H).edgeBoundary S :=
      ⟨d0.fst, hd0a, d0.snd, hd0b, (ofSimpleGraph_isLink_iff H _ _ _).2 ⟨rfl, d0.edge_mem⟩⟩
    have hsing : ∀ f ∈ (ofSimpleGraph H).edgeBoundary S,
        ∀ g ∈ (ofSimpleGraph H).edgeBoundary S, f = g :=
      fun f hf g hg => (Set.ncard_le_one_iff hfin).1 hle hf hg
    have hbr : H.IsBridge s(d0.fst, d0.snd) := by
      rw [SimpleGraph.isBridge_iff]
      intro hr
      obtain ⟨p, hp⟩ := (SimpleGraph.reachable_deleteEdges_iff_exists_walk).1 hr
      obtain ⟨d, hdmem, hda, hdb⟩ := p.exists_boundary_dart S hd0a hd0b
      have hmemd : d.edge ∈ (ofSimpleGraph H).edgeBoundary S :=
        ⟨d.fst, hda, d.snd, hdb, (ofSimpleGraph_isLink_iff H _ _ _).2 ⟨rfl, d.edge_mem⟩⟩
      have hde : d.edge = d0.edge := hsing _ hmemd _ hmem0
      apply hp
      rw [SimpleGraph.Walk.edges_eq_map_darts]
      have : s(d0.fst, d0.snd) = d.edge := hde.symm
      rw [this]
      exact List.mem_map_of_mem hdmem
    exact hB _ d0.edge_mem hbr

end Graph
