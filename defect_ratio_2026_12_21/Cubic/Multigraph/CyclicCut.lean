module

public import Cubic.Multigraph.CyclicConnectivity

@[expose] public section

/-!
# Cyclic cuts

A cyclic cut of a multigraph is a vertex set `S ⊆ V(G)` such that both `S` and its complement in
`V(G)` contain an elementary cycle (`Graph.HasCycleOn`). Cut sizes are `Graph.edgeBoundary`, which
counts each parallel edge separately.

Batch 2 items B5 (`IsCyclicCut`, complement), B6 (cut-bound wrappers for
`CyclicEdgeConnAtLeast`) and B8 (walks in a deleted multigraph preserve a closed set).
-/

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- A cyclic cut of `G`: the shore `S` lies in `V(G)` and both `S` and its complement in `V(G)`
contain an elementary cycle. -/
def IsCyclicCut (G : Graph α β) (S : Set α) : Prop :=
  S ⊆ V(G) ∧ G.HasCycleOn S ∧ G.HasCycleOn (V(G) \ S)

/-- The complement of a cyclic cut in `V(G)` is a cyclic cut. -/
theorem isCyclicCut_compl {S : Set α} (h : G.IsCyclicCut S) :
    G.IsCyclicCut (V(G) \ S) := by
  obtain ⟨hS, hl, hr⟩ := h
  refine ⟨Set.sdiff_subset, hr, ?_⟩
  rw [Set.sdiff_sdiff_cancel_left hS]
  exact hl

/-- A cyclic cut bound for every cyclic cut gives cyclic `k`-edge-connectivity. -/
theorem cyclicEdgeConnAtLeast_of_isCyclicCut_bound {k : ℕ}
    (h : ∀ S : Set α, G.IsCyclicCut S → k ≤ (G.edgeBoundary S).ncard) :
    G.CyclicEdgeConnAtLeast k := by
  intro S hS hl hr
  exact h S ⟨hS, hl, hr⟩

/-- A cyclic cut with fewer than `k` boundary edges refutes cyclic `k`-edge-connectivity. -/
theorem not_cyclicEdgeConnAtLeast_of_isCyclicCut {k : ℕ} {S : Set α}
    (hS : G.IsCyclicCut S) (hlt : (G.edgeBoundary S).ncard < k) :
    ¬ G.CyclicEdgeConnAtLeast k := by
  intro h
  exact absurd (h S hS.1 hS.2.1 hS.2.2) (not_le.2 hlt)

/-- Walks of a multigraph with the edges `F` deleted cannot leave a vertex set `T` that is closed
under all links whose edge is outside `F`. The boundary version is `reachable_mem_of_boundary_deleted`
with `T` the shore and `F` its cut. -/
theorem reachable_mem_of_closed (G : Graph α β) {F : Set β} {T : Set α}
    (hT : ∀ a ∈ T, ∀ b e, G.IsLink e a b → e ∉ F → b ∈ T)
    {u v : V(G.deleteEdges F)} (hu : (u : α) ∈ T)
    (h : (G.deleteEdges F).toSimpleGraph.Reachable u v) : (v : α) ∈ T := by
  obtain ⟨p⟩ := h
  have preserve : ∀ {a b : V(G.deleteEdges F)},
      (G.deleteEdges F).toSimpleGraph.Walk a b → (a : α) ∈ T → (b : α) ∈ T := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab q ih =>
        intro ha
        obtain ⟨_, e, he⟩ := hab
        have he' : G.IsLink e a b ∧ e ∉ F := he
        exact ih (hT a ha b e he'.1 he'.2)
  exact preserve p hu

/-! ### Vertex parts of cuts -/

/-- The vertex part of a cut keeps its cycles. -/
theorem hasCycleOn_inter_vertexSet {S : Set α} (h : G.HasCycleOn S) :
    G.HasCycleOn (S ∩ V(G)) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun x hx => ⟨hC hx, C.vertexSupport_subset_vertexSet hx⟩⟩

/-- The complement of the vertex part of a cut keeps the cycles of the complement. -/
theorem hasCycleOn_compl_inter_vertexSet {S : Set α} (h : G.HasCycleOn Sᶜ) :
    G.HasCycleOn (S ∩ V(G))ᶜ :=
  h.mono (fun _ hx hxS => hx hxS.1)

/-- The edge boundary depends only on the vertex part of the shore. -/
theorem edgeBoundary_inter_vertexSet (S : Set α) :
    G.edgeBoundary (S ∩ V(G)) = G.edgeBoundary S := by
  ext e
  constructor
  · rintro ⟨x, hx, y, hy, hl⟩
    exact ⟨x, hx.1, y, fun h => hy ⟨h, hl.right_mem⟩, hl⟩
  · rintro ⟨x, hx, y, hy, hl⟩
    exact ⟨x, ⟨hx, hl.left_mem⟩, y, fun h => hy h.1, hl⟩

/-- Either a set `A` is empty or it contains all of `Vs`, once it does not split `Vs`. -/
theorem eq_empty_or_superset_of_not_split {U : Type*} (Vs A : Set U)
    (h : ¬ (A.Nonempty ∧ (Vs \ A).Nonempty)) : A = ∅ ∨ Vs ⊆ A := by
  by_cases hne : A.Nonempty
  · right
    intro x hx
    by_contra hxA
    exact h ⟨hne, x, hx, hxA⟩
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-! ### Independent edge sets and the two summands of a sum graph -/

/-- Edges of `F` are pairwise vertex-disjoint in `G`: no vertex is incident to two distinct members. -/
def IndependentEdgeSet (G : Graph α β) (F : Set β) : Prop :=
  ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ∀ x, G.Inc e x → ¬ G.Inc f x

section SumGraph

variable {V W : Type*}

theorem left_boundary_subset (G : Graph (V ⊕ W) β) (X : Set (V ⊕ W)) :
    (G.induce (Set.range Sum.inl)).edgeBoundary (X ∩ Set.range Sum.inl) ⊆
      G.edgeBoundary X := by
  rintro e ⟨x, ⟨hxX, _⟩, y, hy, h⟩
  rcases h with ⟨hl, _, hyL⟩
  exact ⟨x, hxX, y, fun hyX => hy ⟨hyX, hyL⟩, hl⟩

theorem right_boundary_subset (G : Graph (V ⊕ W) β) (X : Set (V ⊕ W)) :
    (G.induce (Set.range Sum.inr)).edgeBoundary (X ∩ Set.range Sum.inr) ⊆
      G.edgeBoundary X := by
  rintro e ⟨x, ⟨hxX, _⟩, y, hy, h⟩
  rcases h with ⟨hl, _, hyR⟩
  exact ⟨x, hxX, y, fun hyX => hy ⟨hyX, hyR⟩, hl⟩

theorem sum_boundary_disjoint (G : Graph (V ⊕ W) β) (S T : Set (V ⊕ W)) :
    Disjoint ((G.induce (Set.range Sum.inl)).edgeBoundary S)
      ((G.induce (Set.range Sum.inr)).edgeBoundary T) := by
  rw [Set.disjoint_left]
  rintro e ⟨x, _, y, _, h⟩ ⟨x', _, y', _, h'⟩
  rcases h with ⟨hl, hxL, _⟩
  obtain ⟨hl', hxR, hy'R⟩ := h'
  have key : ∀ z : V ⊕ W, z ∈ Set.range Sum.inl → z ∈ Set.range Sum.inr → False := by
    rintro z ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inr_ne_inl hb
  rcases hl.left_eq_or_eq hl' with hxx | hxy
  · exact key x hxL (by rw [hxx]; exact hxR)
  · exact key x hxL (by rw [hxy]; exact hy'R)

theorem sum_boundary_ncard_le (G : Graph (V ⊕ W) β) [Finite E(G)] (X : Set (V ⊕ W)) :
    ((G.induce (Set.range Sum.inl)).edgeBoundary (X ∩ Set.range Sum.inl)).ncard +
        ((G.induce (Set.range Sum.inr)).edgeBoundary (X ∩ Set.range Sum.inr)).ncard ≤
      (G.edgeBoundary X).ncard := by
  have hLfin : ((G.induce (Set.range Sum.inl)).edgeBoundary (X ∩ Set.range Sum.inl)).Finite :=
    (Set.toFinite _).subset (left_boundary_subset G X)
  have hRfin : ((G.induce (Set.range Sum.inr)).edgeBoundary (X ∩ Set.range Sum.inr)).Finite :=
    (Set.toFinite _).subset (right_boundary_subset G X)
  have hsub : ((G.induce (Set.range Sum.inl)).edgeBoundary (X ∩ Set.range Sum.inl) ∪
      (G.induce (Set.range Sum.inr)).edgeBoundary (X ∩ Set.range Sum.inr)) ⊆
      G.edgeBoundary X :=
    Set.union_subset (left_boundary_subset G X) (right_boundary_subset G X)
  rw [← Set.ncard_union_eq (sum_boundary_disjoint G _ _) hLfin hRfin]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

theorem sum_left_boundary_independent (G : Graph (V ⊕ W) β) (X : Set (V ⊕ W))
    (hI : IndependentEdgeSet G (G.edgeBoundary X)) :
    IndependentEdgeSet (G.induce (Set.range Sum.inl))
      ((G.induce (Set.range Sum.inl)).edgeBoundary (X ∩ Set.range Sum.inl)) := by
  intro e he f hf hef x hxe hxf
  obtain ⟨y, hy⟩ := hxe
  obtain ⟨y', hy'⟩ := hxf
  exact hI e (left_boundary_subset G X he) f (left_boundary_subset G X hf) hef x
    ⟨y, hy.1⟩ ⟨y', hy'.1⟩

theorem sum_right_boundary_independent (G : Graph (V ⊕ W) β) (X : Set (V ⊕ W))
    (hI : IndependentEdgeSet G (G.edgeBoundary X)) :
    IndependentEdgeSet (G.induce (Set.range Sum.inr))
      ((G.induce (Set.range Sum.inr)).edgeBoundary (X ∩ Set.range Sum.inr)) := by
  intro e he f hf hef x hxe hxf
  obtain ⟨y, hy⟩ := hxe
  obtain ⟨y', hy'⟩ := hxf
  exact hI e (right_boundary_subset G X he) f (right_boundary_subset G X hf) hef x
    ⟨y, hy.1⟩ ⟨y', hy'.1⟩

end SumGraph

/-- Core partition argument for a cyclic cut `S` (both `S` and its complement contain cycles) whose boundary is
independent. The sides `Vl ⊆ V` and `Vr ⊆ W` are the vertex sides of the two summands. -/
theorem cyclic_cut_bound_core {V W : Type*} {G : Graph (V ⊕ W) β} [Finite E(G)]
    {Vl : Set V} {Vr : Set W}
    (hVl : ∀ x : V, (Sum.inl x : V ⊕ W) ∈ V(G) ↔ x ∈ Vl)
    (hVr : ∀ y : W, (Sum.inr y : V ⊕ W) ∈ V(G) ↔ y ∈ Vr) {k rL rR : ℕ}
    (hleftCyclic : ∀ A : Set V, A ⊆ Vl → G.HasCycleOn (Sum.inl '' A) →
      k ≤ (G.edgeBoundary (Sum.inl '' A)).ncard)
    (hrightCyclic : ∀ B : Set W, B ⊆ Vr → G.HasCycleOn (Sum.inr '' B) →
      k ≤ (G.edgeBoundary (Sum.inr '' B)).ncard)
    (hleftIndependent : ∀ A : Set V, A ⊆ Vl → A.Nonempty → (Vl \ A).Nonempty →
      IndependentEdgeSet (G.induce (Set.range Sum.inl))
        ((G.induce (Set.range Sum.inl)).edgeBoundary (Sum.inl '' A)) →
      rL ≤ ((G.induce (Set.range Sum.inl)).edgeBoundary (Sum.inl '' A)).ncard)
    (hrightIndependent : ∀ B : Set W, B ⊆ Vr → B.Nonempty → (Vr \ B).Nonempty →
      IndependentEdgeSet (G.induce (Set.range Sum.inr))
        ((G.induce (Set.range Sum.inr)).edgeBoundary (Sum.inr '' B)) →
      rR ≤ ((G.induce (Set.range Sum.inr)).edgeBoundary (Sum.inr '' B)).ncard)
    (S : Set (V ⊕ W)) (hS1 : G.HasCycleOn S) (hS2 : G.HasCycleOn Sᶜ)
    (hind : IndependentEdgeSet G (G.edgeBoundary S)) :
    min k (rL + rR) ≤ (G.edgeBoundary S).ncard := by
  set T := S ∩ V(G) with hTdef
  have hT1 : G.HasCycleOn T := hasCycleOn_inter_vertexSet hS1
  have hT2 : G.HasCycleOn Tᶜ := hasCycleOn_compl_inter_vertexSet hS2
  have hbd : G.edgeBoundary T = G.edgeBoundary S := edgeBoundary_inter_vertexSet S
  have hindT : IndependentEdgeSet G (G.edgeBoundary T) := by rw [hbd]; exact hind
  rw [← hbd]
  have hTV : ∀ z ∈ T, z ∈ V(G) := fun z hz => hz.2
  set A : Set V := Sum.inl ⁻¹' T with hAdef
  set B : Set W := Sum.inr ⁻¹' T with hBdef
  have hA : A ⊆ Vl := fun x hx => (hVl x).1 (hTV _ hx)
  have hB : B ⊆ Vr := fun y hy => (hVr y).1 (hTV _ hy)
  have hAimg : Sum.inl '' A = T ∩ Set.range Sum.inl := Set.image_preimage_eq_inter_range
  have hBimg : Sum.inr '' B = T ∩ Set.range Sum.inr := Set.image_preimage_eq_inter_range
  by_cases hAs : A.Nonempty ∧ (Vl \ A).Nonempty
  · by_cases hBs : B.Nonempty ∧ (Vr \ B).Nonempty
    · have hA1 := hleftIndependent A hA hAs.1 hAs.2 (by
        rw [hAimg]
        exact sum_left_boundary_independent G T hindT)
      have hB1 := hrightIndependent B hB hBs.1 hBs.2 (by
        rw [hBimg]
        exact sum_right_boundary_independent G T hindT)
      rw [hAimg] at hA1
      rw [hBimg] at hB1
      have hsum := sum_boundary_ncard_le G T
      have hlt : rL + rR ≤ (G.edgeBoundary T).ncard := by omega
      exact (Nat.min_le_right _ _).trans hlt
    · rcases eq_empty_or_superset_of_not_split Vr B hBs with hBe | hBf
      · -- the cut lies in the left summand
        have hTA : T = Sum.inl '' A := by
          ext z
          rcases z with x | y
          · constructor
            · intro hz
              exact ⟨x, hz, rfl⟩
            · rintro ⟨x', hx', hx'z⟩
              have : x' = x := Sum.inl_injective hx'z
              subst this
              exact hx'
          · constructor
            · intro hz
              have hyB : y ∈ B := hz
              rw [hBe] at hyB
              exact absurd hyB (Set.notMem_empty y)
            · rintro ⟨x', -, hx'z⟩
              cases hx'z
        have hc := hleftCyclic A hA (by rw [← hTA]; exact hT1)
        rw [← hTA] at hc
        exact (Nat.min_le_left _ _).trans hc
      · -- the complement of `T` in `V(G)` lies in the left summand
        have hcyc : G.HasCycleOn (Sum.inl '' (Vl \ A)) := by
          obtain ⟨C, hC⟩ := hT2
          refine ⟨C, fun z hz => ?_⟩
          have hzC : z ∉ T := hC hz
          have hzV : z ∈ V(G) := C.vertexSupport_subset_vertexSet hz
          rcases z with x | y
          · exact ⟨x, ⟨(hVl x).1 hzV, fun hxA => hzC hxA⟩, rfl⟩
          · exact (hzC (hBf ((hVr y).1 hzV))).elim
        have hset : Sum.inl '' (Vl \ A) = Tᶜ ∩ V(G) := by
          ext z
          rcases z with x | y
          · constructor
            · rintro ⟨x', ⟨hx'Vl, hx'A⟩, hx'z⟩
              have hxx : x' = x := Sum.inl_injective hx'z
              subst hxx
              exact ⟨fun h => hx'A h, (hVl x').2 hx'Vl⟩
            · rintro ⟨hzT, hzV⟩
              exact ⟨x, ⟨(hVl x).1 hzV, fun h => hzT h⟩, rfl⟩
          · constructor
            · rintro ⟨x', -, hx'⟩
              cases hx'
            · rintro ⟨hzT, hzV⟩
              exact (hzT (hBf ((hVr y).1 hzV))).elim
        have hc := hleftCyclic (Vl \ A) Set.sdiff_subset hcyc
        rw [hset, edgeBoundary_inter_vertexSet, edgeBoundary_compl] at hc
        exact (Nat.min_le_left _ _).trans hc
  · rcases eq_empty_or_superset_of_not_split Vl A hAs with hAe | hAf
    · -- the cut lies in the right summand
      have hTB : T = Sum.inr '' B := by
        ext z
        rcases z with x | y
        · constructor
          · intro hz
            have hxA : x ∈ A := hz
            rw [hAe] at hxA
            exact absurd hxA (Set.notMem_empty x)
          · rintro ⟨x', -, hx'z⟩
            cases hx'z
        · constructor
          · intro hz
            exact ⟨y, hz, rfl⟩
          · rintro ⟨y', hy', hy'z⟩
            have : y' = y := Sum.inr_injective hy'z
            subst this
            exact hy'
      have hc := hrightCyclic B hB (by rw [← hTB]; exact hT1)
      rw [← hTB] at hc
      exact (Nat.min_le_left _ _).trans hc
    · -- the complement of `T` in `V(G)` lies in the right summand
      have hcyc : G.HasCycleOn (Sum.inr '' (Vr \ B)) := by
        obtain ⟨C, hC⟩ := hT2
        refine ⟨C, fun z hz => ?_⟩
        have hzC : z ∉ T := hC hz
        have hzV : z ∈ V(G) := C.vertexSupport_subset_vertexSet hz
        rcases z with x | y
        · exact (hzC (hAf ((hVl x).1 hzV))).elim
        · exact ⟨y, ⟨(hVr y).1 hzV, fun hyB => hzC hyB⟩, rfl⟩
      have hset : Sum.inr '' (Vr \ B) = Tᶜ ∩ V(G) := by
        ext z
        rcases z with x | y
        · constructor
          · rintro ⟨y', -, hy'⟩
            cases hy'
          · rintro ⟨hzT, hzV⟩
            exact (hzT (hAf ((hVl x).1 hzV))).elim
        · constructor
          · rintro ⟨y', ⟨hy'Vr, hy'B⟩, hy'z⟩
            have hyy : y' = y := Sum.inr_injective hy'z
            subst hyy
            exact ⟨fun h => hy'B h, (hVr y').2 hy'Vr⟩
          · rintro ⟨hzT, hzV⟩
            exact ⟨y, ⟨(hVr y).1 hzV, fun h => hzT h⟩, rfl⟩
      have hc := hrightCyclic (Vr \ B) Set.sdiff_subset hcyc
      rw [hset, edgeBoundary_inter_vertexSet, edgeBoundary_compl] at hc
      exact (Nat.min_le_left _ _).trans hc

end Graph
