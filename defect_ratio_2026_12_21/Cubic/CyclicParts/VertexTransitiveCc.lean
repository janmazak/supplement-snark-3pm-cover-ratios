module
public import Cubic.CyclicParts.AtomDisjoint
public import Cubic.CyclicParts.CycleCountHelpers
public import Cubic.CyclicParts.SmallCyclicPart
public import Cubic.Multigraph.Connectivity
public import Cubic.Multigraph.CyclicConnectivity
public import Cubic.Multigraph.Multipole
public import Cubic.Multigraph.Regular
public import Cubic.Multigraph.SimpleEdgeCorrespondence
public import Cubic.Multigraph.SimpleView
public import Cubic.Multigraph.VertexTransitive

@[expose] public section

/-!
# Cyclic connectivity of vertex-transitive cubic graphs

For a finite simple connected cubic graph `G` whose girth is at least `g`, and whose automorphism
group is transitive on vertices, every cyclic cut has at least `g` edges.

The proof takes an atom `A` of size-`k` boundary with `k < g`. For `x, y ∈ A` an automorphism
`φ` with `φ x = y` maps `A` to an atom meeting `A`, hence to `A` itself (`disjoint_of_isAtom_lt_girth`).
So every vertex of `A` has the same number of neighbours inside `A` as `x`. The boundary of `A`
is independent, so `x` has exactly one neighbour outside `A`, and then every vertex of `A` does.
Counting gives `|A| = |δA| = k < g`. But `G[A]` contains a cycle, of length at most `|A|`,
which contradicts the girth bound.

The final section transfers this to the multigraph `Graph` form with the vertex-transitivity
predicate `Graph.IsVertexTransitive` and the girth predicate `Graph.GirthAtLeast`.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a cubic graph, a vertex set `D` splits its neighbours of each vertex into those inside
and those outside `D`; the two counts add up to the degree. -/
theorem card_filter_mem_add_card_filter_not_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (y : V) (A : Finset V) :
    ((G.neighborFinset y).filter (fun w => w ∈ A)).card +
      ((G.neighborFinset y).filter (fun w => w ∉ A)).card = 3 := by
  rw [Finset.card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree]
  exact hC y

/-- In a finite simple cubic connected graph, let `A` be an atom with boundary size `k`, and
`k < g` where `g` bounds the extended girth from below. If every vertex of `G` is carried to
every other by an automorphism, then `A` cannot exist. -/
theorem false_of_isAtom_vertexTransitive (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G)
    (hconn : G.Connected) (hvt : ∀ u v : V, ∃ φ : G ≃g G, φ u = v)
    {g k : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) (hkg : k < g)
    {A : Finset V} (hA : IsAtom G A) (hk : (edgeBoundary G A).card = k) : False := by
  obtain ⟨⟨x0, hx0⟩, ⟨b0, hb0⟩, -, -⟩ := hA.1.1
  obtain ⟨p⟩ := hconn.preconnected x0 b0
  obtain ⟨d, -, hdA, hdB⟩ := p.exists_boundary_dart (A : Set V) (Finset.mem_coe.2 hx0)
    (fun h => (Finset.mem_sdiff.1 hb0).2 (Finset.mem_coe.1 h))
  obtain ⟨x, b, hxA, hbA, hadj⟩ : ∃ x b, x ∈ A ∧ b ∉ A ∧ G.Adj x b :=
    ⟨d.fst, d.snd, Finset.mem_coe.1 hdA, fun h => hdB (Finset.mem_coe.2 h), d.adj⟩
  have hind := isAtom_independentEdges G hC hA
  -- the outside neighbour of `x` is unique: boundary edges are independent
  have hxuniq : ∀ w, w ∉ A → G.Adj x w → w = b := by
    intro w hw hadjw
    by_contra hne
    have h1 : s(x, w) ∈ edgeBoundary G A :=
      (mem_edgeBoundary_mk G A x w).2 ⟨hadjw, Or.inl ⟨hxA, hw⟩⟩
    have h2 : s(x, b) ∈ edgeBoundary G A :=
      (mem_edgeBoundary_mk G A x b).2 ⟨hadj, Or.inl ⟨hxA, hbA⟩⟩
    have hne' : s(x, w) ≠ s(x, b) := by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨-, h2⟩ | ⟨h1', -⟩
      · exact hne h2
      · exact hbA (h1' ▸ hxA)
    exact hind _ h1 _ h2 hne' x (Sym2.mem_mk_left x w) (Sym2.mem_mk_left x b)
  have hxout : ((G.neighborFinset x).filter (fun w => w ∉ A)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨b, ?_⟩
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hadjw, hw⟩
      exact hxuniq w hw hadjw
    · rintro rfl
      exact ⟨hadj, hbA⟩
  have hxin : ((G.neighborFinset x).filter (fun w => w ∈ A)).card = 2 := by
    have h3 := card_filter_mem_add_card_filter_not_mem G hC x A
    omega
  -- automorphisms mapping `x` into `A` preserve `A`
  have hAeq : ∀ φ : G ≃g G, φ x ∈ A → A.image φ = A := by
    intro φ hφ
    by_contra hne
    have hd := disjoint_of_isAtom_lt_girth G hC hg hkg hA (isAtom_image G φ hA) hk (Ne.symm hne)
    exact Finset.disjoint_left.1 hd hφ (Finset.mem_image_of_mem φ hxA)
  have hmemφ : ∀ φ : G ≃g G, A.image φ = A → ∀ w, φ w ∈ A ↔ w ∈ A := by
    intro φ hφA w
    have := mem_image_aut_iff G φ A (φ w)
    rw [hφA] at this
    simpa using this
  have hcardφ : ∀ φ : G ≃g G, (∀ w, φ w ∈ A ↔ w ∈ A) → ∀ y,
      ((G.neighborFinset (φ y)).filter (fun w => w ∈ A)).card =
        ((G.neighborFinset y).filter (fun w => w ∈ A)).card := by
    intro φ hφ y
    refine Finset.card_nbij' φ.symm φ ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨φ.map_adj_iff.1 (by simpa using hw.1), (hφ (φ.symm w)).1 (by simpa using hw.2)⟩
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨φ.map_adj_iff.2 hw.1, (hφ w).2 hw.2⟩
    · intro w _
      exact φ.apply_symm_apply w
    · intro w _
      exact φ.symm_apply_apply w
  -- every vertex of `A` has exactly one neighbour outside `A`
  have hunique : ∀ y ∈ A, ∃! w, w ∉ A ∧ G.Adj y w := by
    intro y hy
    obtain ⟨φ, hφ⟩ := hvt x y
    have hφx : φ x = y := hφ
    have hφA : A.image φ = A := hAeq φ (hφx ▸ hy)
    have h3 := card_filter_mem_add_card_filter_not_mem G hC y A
    have hc := hcardφ φ (hmemφ φ hφA) x
    rw [hφx, hxin] at hc
    exact exists_unique_outside_of_card G A y (by omega)
  have hcount : (edgeBoundary G A).card = A.card :=
    card_edgeBoundary_eq_card_of_unique_outside G A hunique
  have hcardA : A.card < g := by omega
  -- `G[A]` contains a cycle, and every cycle of `G` inside `A` is shorter than `g`
  have hcyc : ∃ v, ∃ c : (G.induce (A : Set V)).Walk v v, c.IsCycle := by
    have hcs := hA.1.1.2.2.1
    unfold cyclicShore IsAcyclic at hcs
    simp only [not_forall, not_not] at hcs
    exact hcs
  obtain ⟨v, c, hc⟩ := hcyc
  have hq : (c.map (SimpleGraph.Embedding.induce (G := G) (A : Set V)).toHom).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective
      (SimpleGraph.Embedding.induce (G := G) (A : Set V)).injective).2 hc
  have hS : ∀ w ∈ (c.map (SimpleGraph.Embedding.induce (G := G) (A : Set V)).toHom).support, w ∈ A := by
    intro w hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨z, -, rfl⟩ := hw
    exact Finset.mem_coe.1 z.2
  have hlen := length_le_card_of_isCycle_of_support_subset _ hq hS
  have hgq : g ≤ (c.map (SimpleGraph.Embedding.induce (G := G) (A : Set V)).toHom).length := by
    exact_mod_cast hg.trans hq.egirth_le_length
  exact absurd (lt_of_lt_of_le hcardA (hgq.trans hlen)) (lt_irrefl _)

/-- For a finite simple cubic connected graph with girth at least `g` and vertex-transitive
automorphism group, every cyclic cut has at least `g` edges. -/
theorem cyclicallyAtLeast_of_isVertexTransitive (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hconn : G.Connected) (hvt : ∀ u v : V, ∃ φ : G ≃g G, φ u = v)
    {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) : G.CyclicallyAtLeast g := by
  intro X hX
  by_contra hlt
  obtain ⟨A, hA⟩ := exists_isAtom G ⟨X, hX⟩
  have hAX : (edgeBoundary G A).card ≤ (edgeBoundary G X).card := hA.1.2 X hX
  exact false_of_isAtom_vertexTransitive G hC hconn hvt hg (k := (edgeBoundary G A).card)
    (by omega) hA rfl

end SimpleGraph

namespace Graph

variable {α β : Type*}

/-- Edge-identified automorphisms of a multigraph preserve adjacency of its simplification. -/
theorem adj_iff_of_iso {G : Graph α β} (f : Graph.Iso G G) (a b : α) :
    G.Adj (f.vertexEquiv a) (f.vertexEquiv b) ↔ G.Adj a b := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨f.edgeEquiv.symm e, (f.isLink_iff _ a b).2 (by simpa using he)⟩
  · rintro ⟨e, he⟩
    exact ⟨f.edgeEquiv e, (f.isLink_iff e a b).1 he⟩

/-- An automorphism of a loopless multigraph induces an automorphism of its simplification. -/
def Iso.simpleGraphAut {G : Graph α β} [G.Loopless] (f : Graph.Iso G G) :
    G.toSimpleGraph ≃g G.toSimpleGraph where
  toEquiv := Equiv.subtypeEquiv f.vertexEquiv (fun x => f.vertex_mem_iff x)
  map_rel_iff' := by
    intro a b
    rw [Graph.toSimpleGraph_adj_iff, Graph.toSimpleGraph_adj_iff]
    exact adj_iff_of_iso f a.1 b.1

/-- A multigraph with girth at least `3` is simple. -/
theorem simple_of_girthAtLeast_three {G : Graph α β} (h : G.GirthAtLeast 3) : G.Simple := by
  have hloop : G.Loopless :=
    ⟨fun _ _ he => not_girthAtLeast_two_of_loop he (h.mono (by decide : (2 : ℕ) ≤ 3))⟩
  have heq : ∀ ⦃e f : β⦄ ⦃x y : α⦄, G.IsLink e x y → G.IsLink f x y → e = f := by
    intro e f x y he hf
    by_contra hef
    exact not_girthAtLeast_three_of_parallel he hf hef he.ne h
  exact { toLoopless := hloop, eq_of_isLink := heq }

/-- A finite connected cubic multigraph with girth at least `g ≥ 3` and transitive automorphism
group has every cycle-separating cut of size at least `g`. -/
theorem cyclicEdgeConnAtLeast_of_isVertexTransitive (G : Graph α β)
    (hV : V(G).Finite) (hconn : G.Connected) (hcubic : (Graph.toMultipole G).IsCubic)
    (hvt : G.IsVertexTransitive) {g : ℕ} (hg3 : 3 ≤ g) (hgirth : G.GirthAtLeast g) :
    G.CyclicEdgeConnAtLeast g := by
  classical
  have hsimple : G.Simple := simple_of_girthAtLeast_three (hgirth.mono hg3)
  have : Fintype V(G) := hV.fintype
  obtain ⟨-, hdeg⟩ := hcubic
  have hC : G.toSimpleGraph.IsCubic := by
    refine fun v => ?_
    rw [← degree_eq_toSimpleGraph_degree (G := G) v]
    exact hdeg v.1 (by simp)
  have hvtH : ∀ u v : V(G), ∃ φ : G.toSimpleGraph ≃g G.toSimpleGraph, φ u = v := by
    intro u v
    obtain ⟨f, hf⟩ := hvt u.1 u.2 v.1 v.2
    exact ⟨f.simpleGraphAut, Subtype.ext hf⟩
  have hegirth : ((g : ℕ) : ℕ∞) ≤ G.toSimpleGraph.egirth := by
    refine SimpleGraph.le_egirth.2 (fun a w hw => ?_)
    obtain ⟨C, -, hlen, -⟩ := exists_cycle_of_simpleCycle w hw
    rw [← hlen]
    exact_mod_cast hgirth C
  rw [cyclicEdgeConnAtLeast_iff_simple]
  exact SimpleGraph.cyclicallyAtLeast_of_isVertexTransitive G.toSimpleGraph hC
    ((connected_iff_toSimpleGraph G).1 hconn) hvtH hegirth

/-- Cyclic 6-edge-connectivity of a finite connected cubic vertex-transitive multigraph of girth
at least `6`. -/
theorem cyclicEdgeConnAtLeast_six {α β : Type} (G : Graph α β)
    (hV : V(G).Finite) (_hE : E(G).Finite) (hconn : G.Connected)
    (hcubic : (Graph.toMultipole G).IsCubic)
    (hvt : ∀ u ∈ V(G), ∀ v ∈ V(G), ∃ f : Graph.Iso G G, f.vertexEquiv u = v)
    (hgirth : G.GirthAtLeast 6) :
    G.CyclicEdgeConnAtLeast 6 := by
  exact cyclicEdgeConnAtLeast_of_isVertexTransitive G hV hconn hcubic hvt (g := 6) (by decide) hgirth

end Graph
