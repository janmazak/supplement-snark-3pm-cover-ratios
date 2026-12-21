module

public import Cubic.Multigraph.CutIdentity
public import Cubic.Multigraph.CyclicConnectivity
public import Cubic.Multigraph.InducedCycle
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Forest counts and boundaries after vertex deletion

For a finite vertex set `S` of a multigraph without an elementary cycle inside `S` (no loop and no
parallel digon, and no longer cycle), the induced simple graph is a forest.

* `Graph.card_innerEdges_add_one_le`: `|inner S| + 1 ≤ |S|` for nonempty such `S` (the forest
  edge bound, applied to the induced simple graph through `Graph.hasCycleOn_of_not_isAcyclic_induce`);
* `Graph.card_add_two_le_edgeBoundary`: for cubic vertices, `|S| + 2 ≤ |δ S|`;
* `Graph.min_le_edgeBoundary_compl`: the boundary after vertex deletion. If `V \ U` carries a
  cycle, then `min (k, |U| + 2) ≤ |δ (V \ U)|` under `CyclicEdgeConnAtLeast k`.

The forest edge bound uses Mathlib's spanning-tree extension of an acyclic graph on a nonempty
finite vertex type.
-/

open Classical

namespace Graph

universe u v

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- The departure list of a walk has the length of the walk. -/
theorem tails_length {x y : α} (p : G.Walk x y) : p.tails.length = p.length := by
  induction p with
  | nil u => rfl
  | cons e h p ih => simp [Graph.Walk.tails, Graph.Walk.length, ih]

/-- Along a walk, each traversed edge has two endpoints: the start is a departure vertex and the
end is a visited vertex. -/
theorem walk_edge_ends {x y : α} (p : G.Walk x y) :
    ∀ e ∈ p.edges, ∃ a b, G.IsLink e a b ∧ a ∈ p.tails ∧ b ∈ p.vertices := by
  induction p with
  | nil u => intro e he; simp [Graph.Walk.edges] at he
  | @cons a b c f h q ih =>
      intro e he
      simp only [Graph.Walk.edges, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨a, b, h, by simp [Graph.Walk.tails], by simp [Graph.Walk.vertices]⟩
      · obtain ⟨a', b', hab, ha', hb'⟩ := ih e he'
        refine ⟨a', b', hab, ?_, ?_⟩
        · simp [Graph.Walk.tails, ha']
        · simp [Graph.Walk.vertices, hb']

/-- A loop at `x` is an elementary cycle with vertex support `{x}`. -/
theorem hasCycleOn_singleton_of_isLoop {e : β} {x : α} (hl : G.IsLink e x x) :
    G.HasCycleOn {x} := by
  refine ⟨Graph.loopCycle hl, ?_⟩
  intro z hz
  simpa [Graph.Walk.Cycle.vertexSupport_eq_tails, Graph.loopCycle, Graph.Walk.tails] using hz

/-- Two distinct parallel edges between `x ≠ y` form an elementary cycle with support `{x, y}`. -/
theorem hasCycleOn_pair_of_parallel {e f : β} {x y : α} (he : G.IsLink e x y)
    (hf : G.IsLink f x y) (hef : e ≠ f) (hxy : x ≠ y) : G.HasCycleOn {x, y} := by
  refine ⟨Graph.parallelDigonCycle he hf hef hxy, ?_⟩
  intro z hz
  simpa [Graph.Walk.Cycle.vertexSupport_eq_tails, Graph.parallelDigonCycle, Graph.Walk.tails] using hz

/-- A forest on a nonempty finite vertex type has at most `|V| - 1` edges. -/
theorem edgeSet_ncard_add_one_le_of_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    {H : SimpleGraph V} (hH : H.IsAcyclic) : H.edgeSet.ncard + 1 ≤ Nat.card V := by
  obtain ⟨F, hHF, -, hF⟩ :=
    (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hH
  have hT := (SimpleGraph.isTree_iff_connected_and_card.1 hF).2
  have hsub : H.edgeSet ⊆ F.edgeSet := fun e he => by
    induction e using Sym2.ind with
    | _ a b => exact (SimpleGraph.mem_edgeSet F).2 (hHF ((SimpleGraph.mem_edgeSet H).1 he))
  have hle : H.edgeSet.ncard ≤ F.edgeSet.ncard := Set.ncard_le_ncard hsub
  have hcard : F.edgeSet.ncard = Nat.card F.edgeSet := (Nat.card_coe_set_eq _).symm
  omega

/-- **Forest edge bound.** For a nonempty finite vertex set `S ⊆ V(G)` containing no elementary
cycle, the number of edges with both ends in `S` is less than `|S|`. -/
theorem card_innerEdges_add_one_le {S : Set α} (hSV : S ⊆ V(G))
    (hSf : S.Finite) (hne : S.Nonempty) (hnc : ¬ G.HasCycleOn S) :
    (G.innerEdges S).ncard + 1 ≤ S.ncard := by
  obtain ⟨x0, hx0⟩ := hne
  set W : Set V(G) := {x : V(G) | (x : α) ∈ S} with hW
  have hWf : W.Finite := hSf.preimage Subtype.val_injective.injOn
  have : Finite W := hWf.to_subtype
  have hw0 : ↥W := ⟨⟨x0, hSV hx0⟩, hx0⟩
  have : Nonempty ↥W := ⟨hw0⟩
  have hacyc : (G.toSimpleGraph.induce W).IsAcyclic := by
    by_contra h
    exact hnc (hasCycleOn_of_not_isAcyclic_induce G h)
  set H := G.toSimpleGraph.induce W with hHdef
  have hWS : Nat.card W = S.ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun s => ⟨⟨s.1, hSV s.2⟩, s.2⟩
        left_inv := fun x => rfl
        right_inv := fun s => rfl }
  have hforest := edgeSet_ncard_add_one_le_of_isAcyclic hacyc
  rw [hWS] at hforest
  -- no loop and no parallel pair inside `S`
  have hnoloop : ∀ {e : β} {x : α}, x ∈ S → ¬ G.IsLink e x x := by
    intro e x hx hl
    exact hnc (HasCycleOn.mono (hasCycleOn_singleton_of_isLoop G hl)
      (Set.singleton_subset_iff.2 hx))
  -- chosen endpoints of an inner edge, as a symmetric pair of vertices of `W`
  let pick : β → Sym2 ↥W := fun e =>
    if h : ∃ a b : W, G.IsLink e a.1 b.1 then s(h.choose, h.choose_spec.choose) else s(hw0, hw0)
  have pick_spec : ∀ {e : β}, e ∈ G.innerEdges S →
      ∃ a b : W, G.IsLink e a.1 b.1 ∧ pick e = s(a, b) := by
    intro e he
    obtain ⟨x, hx, y, hy, hxy⟩ := he
    have h : ∃ a b : W, G.IsLink e a.1 b.1 :=
      ⟨⟨⟨x, hSV hx⟩, hx⟩, ⟨⟨y, hSV hy⟩, hy⟩, hxy⟩
    refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, ?_⟩
    simp only [pick, dite_eq_left h]
  have hmaps : ∀ e ∈ G.innerEdges S, pick e ∈ H.edgeSet := by
    intro e he
    obtain ⟨a, b, hab, hp⟩ := pick_spec he
    rw [hp]
    rw [SimpleGraph.mem_edgeSet]
    have hne' : a.1 ≠ b.1 := by
      intro hEq
      have hEqα : (a.1 : α) = (b.1 : α) := congrArg Subtype.val hEq
      rw [← hEqα] at hab
      exact hnoloop (x := (a.1 : α)) a.2 hab
    simp only [hHdef, SimpleGraph.induce, SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
    exact ⟨hne', e, hab⟩
  have hinj : Set.InjOn pick (G.innerEdges S) := by
    intro e he e' he' heq
    obtain ⟨a, b, hab, hp⟩ := pick_spec he
    obtain ⟨a', b', hab', hp'⟩ := pick_spec he'
    rw [hp, hp'] at heq
    have hcase := Sym2.eq_iff.1 heq
    have hlink' : G.IsLink e' a.1 b.1 := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab'
      · exact isLink_comm.2 hab'
    by_contra hee
    by_cases hab_eq : a.1 = b.1
    · have hEqα : (a.1 : α) = (b.1 : α) := congrArg Subtype.val hab_eq
      rw [← hEqα] at hab
      exact hnoloop (x := (a.1 : α)) a.2 hab
    · have hcyc := hasCycleOn_pair_of_parallel G hab hlink' hee
        (fun h => hab_eq (Subtype.ext h))
      have hsub : ({(a.1 : α), (b.1 : α)} : Set α) ⊆ S := by
        intro z hz
        rcases hz with rfl | rfl
        · exact a.2
        · exact b.2
      exact hnc (HasCycleOn.mono hcyc hsub)
  have hcount : (G.innerEdges S).ncard ≤ H.edgeSet.ncard :=
    Set.ncard_le_ncard_of_injOn pick hmaps hinj (Set.toFinite _)
  omega

/-- **Forest boundary.** In a cubic multigraph, a nonempty finite vertex set `X ⊆ V(G)` without an
elementary cycle inside it has at least `|X| + 2` boundary edges. -/
theorem card_add_two_le_edgeBoundary (hE : E(G).Finite) {X : Set α} (hXV : X ⊆ V(G))
    (hXf : X.Finite) (hne : X.Nonempty) (hC : ∀ v ∈ X, G.degree v = 3)
    (hnc : ¬ G.HasCycleOn X) : X.ncard + 2 ≤ (G.edgeBoundary X).ncard := by
  have h := sum_degree_eq_two_mul_inner_add_boundary G hE hXf
  have hC' : ∀ v ∈ hXf.toFinset, G.degree v = 3 := fun v hv =>
    hC v ((Set.Finite.mem_toFinset hXf).1 hv)
  rw [Finset.sum_congr rfl hC', Finset.sum_const, smul_eq_mul] at h
  have hD := card_innerEdges_add_one_le G hXV hXf hne hnc
  have hc := Set.ncard_eq_toFinset_card X hXf
  omega

/-- The edge boundary depends only on the membership of the vertices of the graph. -/
theorem edgeBoundary_eq_of_mem_iff {S T : Set α} (h : ∀ x ∈ V(G), x ∈ S ↔ x ∈ T) :
    G.edgeBoundary S = G.edgeBoundary T := by
  ext e
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, (h x hxy.left_mem).1 hx, y,
      fun hyT => hy ((h y hxy.right_mem).2 hyT), hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, (h x hxy.left_mem).2 hx, y,
      fun hyS => hy ((h y hxy.right_mem).1 hyS), hxy⟩

/-- The boundary of the complement of `X` in the vertex set is the boundary of `X`. -/
theorem edgeBoundary_vertexSet_diff (X : Set α) :
    G.edgeBoundary (V(G) \ X) = G.edgeBoundary X := by
  rw [edgeBoundary_eq_of_mem_iff G (S := V(G) \ X) (T := Xᶜ)
    (fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩), edgeBoundary_compl]

/-- **Boundary after vertex deletion.** If the complement `V \ U` of a finite nonempty `U ⊆ V(G)`
contains a cycle, then `min (k, |U| + 2) ≤ |δ (V \ U)|` for every `k` with cyclic edge-connectivity
at least `k`. -/
theorem min_le_edgeBoundary_compl (hE : E(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3) {U : Set α} (hUV : U ⊆ V(G)) (hUf : U.Finite)
    (hne : U.Nonempty) (hside : G.HasCycleOn (V(G) \ U)) {k : ℕ}
    (hk : G.CyclicEdgeConnAtLeast k) :
    min k (U.ncard + 2) ≤ (G.edgeBoundary (V(G) \ U)).ncard := by
  rw [edgeBoundary_vertexSet_diff G U]
  by_cases hU : G.HasCycleOn U
  · exact (min_le_left _ _).trans (hk U hUV hU hside)
  · exact (min_le_right _ _).trans
      (card_add_two_le_edgeBoundary G hE hUV hUf hne (fun v hv => hC v (hUV hv)) hU)

end Graph
