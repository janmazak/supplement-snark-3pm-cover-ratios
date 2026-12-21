module
public import Cubic.Multigraph.CyclicConnectivity
public import Cubic.Multigraph.SimpleEdgeCorrespondence
public import Cubic.Multigraph.CycleIncidence
public import Cubic.Basic
meta import Mathlib.Tactic.Set

@[expose] public section

/-!
# Simple-graph correspondence for cyclic edge-connectivity

For a finite simple multigraph `G`, cyclic `k`-edge-connectivity (`Graph.CyclicEdgeConnAtLeast`,
over elementary edge-identified cycles) is equivalent to the simple-graph notion
`SimpleGraph.CyclicallyAtLeast G.toSimpleGraph k` (cyclic shores are non-acyclic induced subgraphs).
-/

universe u v

namespace SimpleGraph

variable {V : Type u}

/-- The inclusion of an induced subgraph into its host graph. -/
def inclInduce {H : SimpleGraph V} (S : Set V) : H.induce S →g H :=
  ⟨Subtype.val, fun h => h⟩

theorem inclInduce_injective {H : SimpleGraph V} (S : Set V) :
    Function.Injective (inclInduce (H := H) S) :=
  fun _ _ h => Subtype.ext h

/-- Lift a walk of `H` whose vertices all lie in `S` to a walk of the induced subgraph. -/
noncomputable def liftInduce {H : SimpleGraph V} (S : Set V) :
    {u v : V} → (p : H.Walk u v) → (hu : u ∈ S) → (hv : v ∈ S) →
      (∀ w ∈ p.support, w ∈ S) → (H.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _, _ => Walk.nil
  | _, _, @Walk.cons _ _ x y _ h q, hu, hv, hp =>
      have hy : y ∈ S := hp y (by
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ q.start_mem_support)
      Walk.cons (show (H.induce S).Adj ⟨x, hu⟩ ⟨y, hy⟩ from h)
        (liftInduce S q hy hv (fun w hw => hp w (by
          rw [Walk.support_cons]
          exact List.mem_cons_of_mem _ hw)))

/-- Membership in the support of a mapped walk. -/
theorem mem_support_map_iff' {X Y : Type*} {G : SimpleGraph X} {G' : SimpleGraph Y}
    (f : G →g G') {u v : X} (p : G.Walk u v) (w : Y) :
    w ∈ (p.map f).support ↔ ∃ x ∈ p.support, f x = w := by
  induction p with
  | nil => simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton, exists_eq_left]; exact eq_comm
  | @cons a b c h q ih =>
      rw [Walk.map_cons, Walk.support_cons, List.mem_cons, ih]
      constructor
      · rintro (hw | ⟨x, hx, hxw⟩)
        · exact ⟨a, by simp, hw.symm⟩
        · exact ⟨x, List.mem_cons_of_mem _ hx, hxw⟩
      · rintro ⟨x, hx, hxw⟩
        rcases List.mem_cons.1 hx with hxa | hx
        · rw [hxa] at hxw
          exact Or.inl hxw.symm
        · exact Or.inr ⟨x, hx, hxw⟩

/-- Mapping the lifted walk back into `H` recovers the original walk. -/
theorem map_liftInduce {H : SimpleGraph V} (S : Set V) {u v : V} (p : H.Walk u v) :
    ∀ (hu : u ∈ S) (hv : v ∈ S) (hp : ∀ w ∈ p.support, w ∈ S),
      (liftInduce S p hu hv hp).map (inclInduce S) = p := by
  induction p with
  | nil => intro hu hv hp; rfl
  | cons h q ih =>
      intro hu hv hp
      simp only [liftInduce, Walk.map_cons]
      rw [ih]
      rfl

/-- A shore `S` contains a cycle of `H` exactly when the induced subgraph on `S` is not acyclic. -/
theorem not_isAcyclic_induce_iff {H : SimpleGraph V} (S : Set V) :
    ¬ (H.induce S).IsAcyclic ↔
      ∃ v : V, ∃ c : H.Walk v v, c.IsCycle ∧ ∀ w ∈ c.support, w ∈ S := by
  constructor
  · intro h
    unfold IsAcyclic at h
    simp only [not_forall, not_not] at h
    obtain ⟨v, c, hc⟩ := h
    refine ⟨v.1, c.map (inclInduce S), (Walk.isCycle_map_iff_of_injective
      (inclInduce_injective S)).2 hc, ?_⟩
    intro w hw
    obtain ⟨x, -, hx⟩ := (mem_support_map_iff' _ c w).1 hw
    rw [← hx]
    exact x.2
  · rintro ⟨v, c, hc, hS⟩ hacyc
    have hv : v ∈ S := hS v c.start_mem_support
    have hcyc : (liftInduce S c hv hv hS).IsCycle := by
      apply (Walk.isCycle_map_iff_of_injective (inclInduce_injective S)).1
      rw [map_liftInduce S c hv hv hS]
      exact hc
    unfold IsAcyclic at hacyc
    exact hacyc _ hcyc

end SimpleGraph

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β}

theorem vertex_ne_of_isLink [G.Loopless] {e : β} {x y : α} (h : G.IsLink e x y)
    (hx : x ∈ G.vertexSet) (hy : y ∈ G.vertexSet) : (⟨x, hx⟩ : G.vertexSet) ≠ ⟨y, hy⟩ := by
  intro heq
  have hxy : x = y := congrArg Subtype.val heq
  subst hxy
  exact (G.not_isLoopAt e x) h

/-- Equality of edge sets over the subtype of vertices, from equality over `α`. -/
theorem sym2_subtype_eq {a b c d : G.vertexSet}
    (h : s((a : α), (b : α)) = s((c : α), (d : α))) : s(a, b) = s(c, d) := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Subtype.ext h1, Subtype.ext h2]
  · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]

/-- Simplification of a multigraph walk whose endpoints are vertices of `G`. -/
noncomputable def toSimpleWalk [G.Loopless] :
    {x y : α} → (p : G.Walk x y) → (hx : x ∈ G.vertexSet) → (hy : y ∈ G.vertexSet) →
      G.toSimpleGraph.Walk ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .nil _, _, _ => SimpleGraph.Walk.nil
  | _, _, .cons e h p, hx, hy =>
      SimpleGraph.Walk.cons ((G.toSimpleGraph_adj_iff ⟨_, hx⟩ ⟨_, h.right_mem⟩).2 ⟨e, h⟩)
        (toSimpleWalk p h.right_mem hy)

/-- The simplification walk has the same length as the multigraph walk. -/
theorem toSimpleWalk_length [G.Loopless] {x y : α} (p : G.Walk x y)
    (hx : x ∈ G.vertexSet) (hy : y ∈ G.vertexSet) :
    (toSimpleWalk p hx hy).length = p.length := by
  induction p with
  | nil _ => rfl
  | @cons a b c e h p ih =>
      simp only [toSimpleWalk, Graph.Walk.length, SimpleGraph.Walk.length_cons]
      rw [ih h.right_mem hy]

/-- The vertices of the simplification walk are the vertices of the multigraph walk. -/
theorem toSimpleWalk_support_map [G.Loopless] {x y : α} (p : G.Walk x y)
    (hx : x ∈ G.vertexSet) (hy : y ∈ G.vertexSet) :
    ((toSimpleWalk p hx hy).support).map Subtype.val = p.vertices := by
  induction p with
  | nil _ => simp [toSimpleWalk, Graph.Walk.vertices]
  | @cons a b c e h p ih =>
      simp only [toSimpleWalk, Graph.Walk.vertices, SimpleGraph.Walk.support_cons, List.map_cons]
      rw [ih h.right_mem hy]

/-- Every edge of the simplification walk comes from an edge of the multigraph walk. -/
theorem mem_edges_toSimpleWalk [G.Loopless] {x y : α} (p : G.Walk x y)
    (hx : x ∈ G.vertexSet) (hy : y ∈ G.vertexSet) :
    ∀ z ∈ (toSimpleWalk p hx hy).edges, ∃ e ∈ p.edges, ∃ (a b : α)
      (ha : a ∈ G.vertexSet) (hb : b ∈ G.vertexSet),
      G.IsLink e a b ∧ s(⟨a, ha⟩, ⟨b, hb⟩) = z := by
  induction p with
  | nil _ =>
      intro z hz
      simp [toSimpleWalk] at hz
  | @cons a b c e h p ih =>
      intro z hz
      simp only [toSimpleWalk, SimpleGraph.Walk.edges_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨e, List.mem_cons_self, a, b, hx, h.right_mem, h, rfl⟩
      · obtain ⟨e', he', a', b', ha', hb', hl, hs⟩ := ih h.right_mem hy z hz
        exact ⟨e', List.mem_cons_of_mem _ he', a', b', ha', hb', hl, hs⟩

/-- A trail of a simple multigraph simplifies to a trail (edges stay distinct). -/
theorem edges_nodup_toSimpleWalk [G.Simple] {x y : α} (p : G.Walk x y)
    (hx : x ∈ G.vertexSet) (hy : y ∈ G.vertexSet) (hp : p.edges.Nodup) :
    (toSimpleWalk p hx hy).edges.Nodup := by
  induction p with
  | nil _ => simp [toSimpleWalk]
  | @cons a b c e h p ih =>
      obtain ⟨hnot, hq⟩ := List.nodup_cons.1 hp
      simp only [toSimpleWalk, SimpleGraph.Walk.edges_cons]
      refine List.nodup_cons.2 ⟨?_, ih h.right_mem hy hq⟩
      intro hmem
      obtain ⟨f, hf, a', b', ha', hb', hl, hs⟩ :=
        mem_edges_toSimpleWalk p h.right_mem hy _ hmem
      have hs' : s(a', b') = s(a, b) := by
        simpa using congrArg (Sym2.map (Subtype.val : G.vertexSet → α)) hs
      have hlink : G.IsLink f a b := (hl.isLink_iff_sym2_eq).2 hs'
      have hef : e = f := Simple.eq_of_isLink h hlink
      exact hnot (hef ▸ hf)

/-- The start vertex of a walk of positive length is a vertex of the graph. -/
theorem mem_vertexSet_of_length_pos {x y : α} (p : G.Walk x y) (hp : 0 < p.length) :
    x ∈ G.vertexSet := by
  cases p with
  | nil _ => simp [Graph.Walk.length] at hp
  | cons e h p => exact h.left_mem

/-- Duplicate-freeness of `L` and of its tail `X` agree when `L ++ [b] = b :: X`. -/
theorem nodup_iff_of_append_singleton (L : List α) (b : α) (X : List α)
    (h : L ++ [b] = b :: X) : L.Nodup ↔ X.Nodup := by
  cases L with
  | nil =>
      have hX : X = [] := by simpa using h.symm
      subst hX
      simp
  | cons a L' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hX⟩ := h
      subst hX
      rw [List.nodup_cons, List.nodup_append]
      constructor
      · rintro ⟨hn, hL⟩
        exact ⟨hL, List.nodup_singleton _, fun x hx y hy => by
          rw [List.mem_singleton] at hy
          subst hy
          exact fun h => hn (h ▸ hx)⟩
      · rintro ⟨hL, -, hd⟩
        exact ⟨fun hmem => hd _ hmem _ (List.mem_singleton_self _) rfl, hL⟩

/-- A closed multigraph cycle in a simple graph gives a simple-graph cycle of the same length. -/
theorem exists_simpleCycle_of_cycle [G.Simple] (C : Graph.Walk.Cycle (G := G))
    (hb : C.base ∈ G.vertexSet) :
    ∃ c : G.toSimpleGraph.Walk ⟨C.base, hb⟩ ⟨C.base, hb⟩,
      c.IsCycle ∧ c.length = C.walk.length ∧ ∀ w ∈ c.support, w.1 ∈ C.walk.vertices := by
  have hspec : ∀ w ∈ (toSimpleWalk C.walk hb hb).support, w.1 ∈ C.walk.vertices := by
    intro w hw
    rw [← toSimpleWalk_support_map C.walk hb hb]
    exact List.mem_map.2 ⟨w, hw, rfl⟩
  refine ⟨toSimpleWalk C.walk hb hb, ?_, toSimpleWalk_length C.walk hb hb, hspec⟩
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def]
    exact edges_nodup_toSimpleWalk C.walk hb hb C.trail
  · intro hnil
    have hl := toSimpleWalk_length C.walk hb hb
    simp only [hnil, SimpleGraph.Walk.length_nil] at hl
    have := C.nonempty
    omega
  · have hsc := (SimpleGraph.Walk.cons_tail_support (toSimpleWalk C.walk hb hb)).symm
    have hm := toSimpleWalk_support_map C.walk hb hb
    rw [hsc, List.map_cons, vertices_eq_tails_append] at hm
    have key := (nodup_iff_of_append_singleton C.walk.tails C.base _ hm.symm).1 C.simple
    exact List.Nodup.of_map Subtype.val key

/-- The walk obtained from a simple-graph walk has the same length. -/
theorem length_ofSimpleGraphWalk {u v : V(G)} (q : G.toSimpleGraph.Walk u v) :
    (Graph.Walk.ofSimpleGraphWalk q).length = q.length := by
  induction q with
  | nil => rfl
  | cons h p ih =>
      simp only [Graph.Walk.ofSimpleGraphWalk, Graph.Walk.length, SimpleGraph.Walk.length_cons]
      rw [ih]

/-- Each edge of the lifted walk comes from a link between vertices of a simple-graph edge of the walk. -/
theorem mem_edges_ofSimpleGraphWalk {u v : V(G)} (q : G.toSimpleGraph.Walk u v) :
    ∀ f ∈ (Graph.Walk.ofSimpleGraphWalk q).edges,
      ∃ a b : V(G), G.IsLink f a b ∧ s(a, b) ∈ q.edges := by
  induction q with
  | nil => intro f hf; simp [Graph.Walk.ofSimpleGraphWalk] at hf
  | cons h p ih =>
      intro f hf
      simp only [Graph.Walk.ofSimpleGraphWalk, Graph.Walk.edges, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨_, _, Graph.Walk.chooseAdjacentEdge_isLink h, List.mem_cons_self⟩
      · obtain ⟨a, b, hl, hm⟩ := ih f hf
        exact ⟨a, b, hl, List.mem_cons_of_mem _ hm⟩

/-- Lifting a simple-graph trail to an edge-identified walk keeps the edges distinct. -/
theorem edges_nodup_ofSimpleGraphWalk {u v : V(G)} (q : G.toSimpleGraph.Walk u v)
    (hq : q.edges.Nodup) : (Graph.Walk.ofSimpleGraphWalk q).edges.Nodup := by
  induction q with
  | nil => simp [Graph.Walk.ofSimpleGraphWalk]
  | @cons a b c h p ih =>
      obtain ⟨hnot, hp⟩ := List.nodup_cons.1 hq
      simp only [Graph.Walk.ofSimpleGraphWalk, Graph.Walk.edges]
      refine List.nodup_cons.2 ⟨?_, ih hp⟩
      intro hf
      obtain ⟨a', b', hl, hm⟩ := mem_edges_ofSimpleGraphWalk p _ hf
      have hs : s(a', b') = s(a, b) :=
        sym2_subtype_eq (hl.isLink_iff_sym2_eq.1 (Graph.Walk.chooseAdjacentEdge_isLink h))
      rw [hs] at hm
      exact hnot hm

/-- The tails of the lifted walk, followed by its end, are the support of the simple-graph walk. -/
theorem tails_append_ofSimpleGraphWalk {u v : V(G)} (q : G.toSimpleGraph.Walk u v) :
    (Graph.Walk.ofSimpleGraphWalk q).tails ++ [(v : α)] = q.support.map Subtype.val := by
  induction q with
  | nil => simp [Graph.Walk.ofSimpleGraphWalk, Graph.Walk.tails]
  | cons h p ih =>
      simp only [Graph.Walk.ofSimpleGraphWalk, Graph.Walk.tails, SimpleGraph.Walk.support_cons,
        List.map_cons, List.cons_append]
      rw [ih]

/-- A simple-graph cycle lifts to an edge-identified cycle of the same length. -/
theorem exists_cycle_of_simpleCycle {v : V(G)} (c : G.toSimpleGraph.Walk v v)
    (hc : c.IsCycle) :
    ∃ C : Graph.Walk.Cycle (G := G), C.base = (v : α) ∧ C.walk.length = c.length ∧
      ∀ x ∈ C.walk.tails, ∃ w ∈ c.support, (w : α) = x := by
  have hcyc := (SimpleGraph.Walk.isCycle_def c).1 hc
  have hpos : 0 < c.length := hc.three_le_length |> fun h => by omega
  refine ⟨⟨⟨(v : α), Graph.Walk.ofSimpleGraphWalk c, ?_, ?_⟩, ?_⟩, rfl, ?_, ?_⟩
  · rw [length_ofSimpleGraphWalk]
    exact hpos
  · exact edges_nodup_ofSimpleGraphWalk c hcyc.1.edges_nodup
  · have hsc := (SimpleGraph.Walk.cons_tail_support c).symm
    have hm := tails_append_ofSimpleGraphWalk c
    rw [hsc, List.map_cons] at hm
    have hX : ((c.support.tail).map Subtype.val).Nodup :=
      List.Nodup.map Subtype.val_injective hcyc.2.2
    exact (nodup_iff_of_append_singleton _ (v : α) _ hm).2 hX
  · exact length_ofSimpleGraphWalk c
  · intro x hx
    have hm := tails_append_ofSimpleGraphWalk c
    have hx' : x ∈ (Graph.Walk.ofSimpleGraphWalk c).tails ++ [(v : α)] :=
      List.mem_append_left _ hx
    rw [hm] at hx'
    obtain ⟨w, hw, hwx⟩ := List.mem_map.1 hx'
    exact ⟨w, hw, hwx⟩


end Graph

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- A closed walk of positive length visits only vertices that occur as tails. -/
theorem vertices_mem_tails {x : α} (p : G.Walk x x) (hp : 0 < p.length) {w : α}
    (hw : w ∈ p.vertices) : w ∈ p.tails := by
  rw [vertices_eq_tails_append] at hw
  rcases List.mem_append.1 hw with h | h
  · exact h
  · rw [List.mem_singleton] at h
    subst h
    cases p with
    | nil _ => simp [Graph.Walk.length] at hp
    | cons e hl q => simp [Graph.Walk.tails]

/-- A cycle of a simple graph has a lift to an edge-identified cycle with the same vertex
support, through `G.toSimpleGraph`. -/
theorem hasCycleOn_iff_simpleCycle [G.Simple] (S : Set α) :
    G.HasCycleOn S ↔
      ∃ v : G.vertexSet, ∃ c : G.toSimpleGraph.Walk v v, c.IsCycle ∧
        ∀ w ∈ c.support, w.1 ∈ S := by
  constructor
  · rintro ⟨C, hC⟩
    have hb : C.base ∈ G.vertexSet := mem_vertexSet_of_length_pos C.walk C.nonempty
    have hex := exists_simpleCycle_of_cycle C hb
    refine ⟨⟨C.base, hb⟩, hex.choose, And.left hex.choose_spec, ?_⟩
    intro w hw
    exact hC (And.right (And.right hex.choose_spec) w hw)
  · rintro ⟨v, c, hc, hS⟩
    have hex := exists_cycle_of_simpleCycle c hc
    refine ⟨hex.choose, ?_⟩
    intro x hx
    rw [Graph.Walk.Cycle.vertexSupport_eq_tails] at hx
    obtain ⟨w, hw, hwx⟩ := And.right (And.right hex.choose_spec) x hx
    rw [← hwx]
    exact hS w hw

end Graph

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- The simple-graph edge of an actual link is the unordered pair of its endpoints. -/
theorem edgeEquiv_val [G.Simple] {e : β} {x y : α} (hE : e ∈ G.edgeSet) (hl : G.IsLink e x y) :
    (G.edgeEquivSimpleGraph ⟨e, hE⟩).1 = s(⟨x, hl.left_mem⟩, ⟨y, hl.right_mem⟩) :=
  congrArg Subtype.val (G.edgeEquivSimpleGraph_apply_of_isLink hl)

/-- The cut of a vertex set `S` in a simple multigraph, counted by actual edges, equals the
cut of the corresponding finset of vertices in the simplification. -/
theorem ncard_edgeBoundary_image [G.Simple] [Fintype G.vertexSet] [DecidableEq G.vertexSet]
    [DecidableRel G.toSimpleGraph.Adj] (X : Finset G.vertexSet) :
    (G.edgeBoundary {a | ∃ x ∈ X, x.1 = a}).ncard = (G.toSimpleGraph.edgeBoundary X).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr
    (fun e he => (G.edgeEquivSimpleGraph ⟨e, G.edgeBoundary_subset _ he⟩).1) ?_ ?_ ?_
  · intro e he
    obtain ⟨a, ha, b, hb, hl⟩ := he
    obtain ⟨x, hx, rfl⟩ := ha
    rw [edgeEquiv_val _ hl, Finset.mem_coe, SimpleGraph.edgeBoundary, Finset.mem_filter]
    exact ⟨(SimpleGraph.mem_edgeFinset).2 ((SimpleGraph.mem_edgeSet _).2
      ((G.toSimpleGraph_adj_iff ⟨x.1, hl.left_mem⟩ ⟨b, hl.right_mem⟩).2 ⟨e, hl⟩)),
      x, hx, ⟨b, hl.right_mem⟩, fun hw => hb ⟨⟨b, hl.right_mem⟩, hw, rfl⟩, rfl⟩
  · intro a b ha hb hab
    exact congrArg Subtype.val (G.edgeEquivSimpleGraph.injective (Subtype.ext hab))
  · intro t ht
    rw [Finset.mem_coe, SimpleGraph.edgeBoundary, Finset.mem_filter] at ht
    obtain ⟨htE, u, hu, w, hw, rfl⟩ := ht
    obtain ⟨⟨e, he⟩, he'⟩ :=
      G.edgeEquivSimpleGraph.surjective ⟨s(u, w), SimpleGraph.mem_edgeFinset.1 htE⟩
    obtain ⟨x, y, hl⟩ := (G.edge_mem_iff_exists_isLink e).1 he
    have hs : s(⟨x, hl.left_mem⟩, ⟨y, hl.right_mem⟩) = s(u, w) := by
      rw [← edgeEquiv_val he hl]
      exact congrArg Subtype.val he'
    rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hl' : G.IsLink e u.1 w.1 := by
        have hx : x = u.1 := congrArg Subtype.val h1
        have hy : y = w.1 := congrArg Subtype.val h2
        rw [← hx, ← hy]
        exact hl
      refine ⟨e, ⟨u.1, ⟨u, hu, rfl⟩, w.1, fun ⟨z, hz, hzw⟩ => hw (Subtype.ext hzw ▸ hz), hl'⟩, ?_⟩
      exact congrArg Subtype.val he'
    · have hl' : G.IsLink e u.1 w.1 := by
        have hx : x = w.1 := congrArg Subtype.val h1
        have hy : y = u.1 := congrArg Subtype.val h2
        rw [hx, hy] at hl
        exact hl.symm
      refine ⟨e, ⟨u.1, ⟨u, hu, rfl⟩, w.1, fun ⟨z, hz, hzw⟩ => hw (Subtype.ext hzw ▸ hz), hl'⟩, ?_⟩
      exact congrArg Subtype.val he'

/-- For a simple multigraph, the Graph cyclic edge-connectivity bound is equivalent to the
simple-graph cyclic bound on its simplification. -/
theorem cyclicEdgeConnAtLeast_iff_simple [G.Simple] [Fintype G.vertexSet]
    [DecidableEq G.vertexSet] [DecidableRel G.toSimpleGraph.Adj] (k : ℕ) :
    G.CyclicEdgeConnAtLeast k ↔ G.toSimpleGraph.CyclicallyAtLeast k := by
  constructor
  · intro h X hX
    obtain ⟨-, -, hsh, hshc⟩ := hX
    obtain ⟨v1, c1, hc1, hsub1⟩ :=
      (SimpleGraph.not_isAcyclic_induce_iff (X : Set G.vertexSet)).1 hsh
    obtain ⟨v2, c2, hc2, hsub2⟩ :=
      (SimpleGraph.not_isAcyclic_induce_iff
        ((Finset.univ \ X : Finset G.vertexSet) : Set G.vertexSet)).1 hshc
    set S : Set α := {a | ∃ x ∈ X, x.1 = a} with hS
    have hSV : S ⊆ G.vertexSet := by
      rintro a ⟨x, -, rfl⟩
      exact x.2
    have hcyc1 : G.HasCycleOn S := (hasCycleOn_iff_simpleCycle S).2
      ⟨v1, c1, hc1, fun w hw => ⟨w, Finset.mem_coe.1 (hsub1 w hw), rfl⟩⟩
    have hout : ∀ w ∈ c2.support, w.1 ∈ G.vertexSet \ S := by
      intro w hw
      refine ⟨w.2, ?_⟩
      rintro ⟨x, hx, hxw⟩
      have hwX := Finset.mem_coe.1 (hsub2 w hw)
      rw [Finset.mem_sdiff] at hwX
      exact hwX.2 (Subtype.ext hxw ▸ hx)
    have hcyc2 : G.HasCycleOn (G.vertexSet \ S) :=
      (hasCycleOn_iff_simpleCycle _).2 ⟨v2, c2, hc2, hout⟩
    have key := h S hSV hcyc1 hcyc2
    rw [hS, ncard_edgeBoundary_image X] at key
    exact key
  · intro h S hSV hS1 hS2
    classical
    set X : Finset G.vertexSet := Finset.univ.filter (fun x => x.1 ∈ S) with hX
    have hSX : {a | ∃ x ∈ X, x.1 = a} = S := by
      ext a
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.1 hx).2
      · intro ha
        exact ⟨⟨a, hSV ha⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩
    obtain ⟨v1, c1, hc1, hsup1⟩ := (hasCycleOn_iff_simpleCycle S).1 hS1
    obtain ⟨v2, c2, hc2, hsup2⟩ := (hasCycleOn_iff_simpleCycle (G.vertexSet \ S)).1 hS2
    have hmemX : ∀ w ∈ c1.support, w ∈ X := fun w hw =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hsup1 w hw⟩
    have hnotX : ∀ w ∈ c2.support, w ∉ X := fun w hw hwX =>
      (hsup2 w hw).2 (Finset.mem_filter.1 hwX).2
    have hcut : G.toSimpleGraph.IsCyclicCut X := by
      refine ⟨⟨v1, hmemX v1 c1.start_mem_support⟩,
        ⟨v2, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnotX v2 c2.start_mem_support⟩⟩, ?_, ?_⟩
      · exact (SimpleGraph.not_isAcyclic_induce_iff (X : Set G.vertexSet)).2
          ⟨v1, c1, hc1, fun w hw => Finset.mem_coe.2 (hmemX w hw)⟩
      · exact (SimpleGraph.not_isAcyclic_induce_iff
          ((Finset.univ \ X : Finset G.vertexSet) : Set G.vertexSet)).2
          ⟨v2, c2, hc2, fun w hw => Finset.mem_coe.2
            (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnotX w hw⟩)⟩
    rw [← hSX, ncard_edgeBoundary_image X]
    exact h X hcut

end Graph
