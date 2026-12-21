module

public import Cubic.Multigraph.Simple
public import Cubic.Multigraph.Degree
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Tutte

@[expose] public section

/-!
# Perfect matchings of multigraphs and Tutte's theorem

Multigraphs are Mathlib's `Graph α β` (loops and parallel edges allowed). A perfect matching is a
set of non-loop edges that meets every vertex exactly once. Whether one exists depends only on the
underlying simple graph `G.toSimpleGraph` (two distinct vertices are adjacent when some edge links
them), so Mathlib's Tutte theorem for `SimpleGraph` applies to every finite multigraph directly.
-/

namespace Graph

variable {α β : Type*} (G : Graph α β)

/-- A perfect matching of a multigraph: a set of edges of `G`, none of them a loop, such that every
vertex of `G` is incident with exactly one of them. -/
def IsPerfectMatching (M : Set β) : Prop :=
  M ⊆ E(G) ∧ (∀ e ∈ M, ∀ x, ¬ G.IsLoopAt e x) ∧ ∀ x ∈ V(G), ∃! e, e ∈ M ∧ G.Inc e x

variable {G}

/-- The ends of an edge that is not a loop are distinct. -/
lemma IsLink.ne_of_not_isLoopAt {e : β} {x y : α} (h : G.IsLink e x y)
    (hloop : ∀ z, ¬ G.IsLoopAt e z) : x ≠ y := by
  rintro rfl
  exact hloop x h

/-- An edge linking two distinct vertices is not a loop. -/
lemma IsLink.not_isLoopAt_of_ne {e : β} {x y : α} (h : G.IsLink e x y) (hxy : x ≠ y) (z : α) :
    ¬ G.IsLoopAt e z := by
  intro hz
  have hx : z = x := hz.eq_of_inc h.inc_left
  have hy : z = y := hz.eq_of_inc h.inc_right
  exact hxy (hx.symm.trans hy)

variable (G)

/-- The subgraph of the underlying simple graph formed by the edges of a set `M`. -/
def edgeSubgraph (M : Set β) : G.toSimpleGraph.Subgraph where
  verts := Set.univ
  Adj u v := (u : α) ≠ v ∧ ∃ e ∈ M, G.IsLink e u v
  adj_sub := by
    rintro u v ⟨hne, e, -, he⟩
    exact ⟨fun h => hne (congrArg Subtype.val h), e, he⟩
  edge_vert := by simp
  symm := ⟨fun _ _ ⟨hne, e, heM, he⟩ => ⟨fun h => hne h.symm, e, heM, he.symm⟩⟩

/-- A chosen edge linking `u` and `v` (`none` when they are not adjacent); it does not depend on
the order of `u` and `v`. Choosing into `Option β` needs no `Nonempty β`. -/
noncomputable def pickEdge (u v : α) : Option β :=
  Classical.epsilon fun o => ∃ e, o = some e ∧ G.IsLink e u v

lemma pickEdge_comm (u v : α) : G.pickEdge u v = G.pickEdge v u := by
  unfold pickEdge
  congr 1
  funext o
  exact propext (exists_congr fun e => and_congr_right fun _ => isLink_comm)

lemma pickEdge_spec {u v : α} (h : G.Adj u v) :
    ∃ e, G.pickEdge u v = some e ∧ G.IsLink e u v := by
  obtain ⟨e, he⟩ := h
  exact Classical.epsilon_spec (p := fun o => ∃ e, o = some e ∧ G.IsLink e u v) ⟨some e, e, rfl, he⟩

/-- A perfect matching of `G` exists iff the underlying simple graph has one. -/
theorem exists_isPerfectMatching_iff :
    (∃ M, G.IsPerfectMatching M) ↔ ∃ S : G.toSimpleGraph.Subgraph, S.IsPerfectMatching := by
  constructor
  · rintro ⟨M, hsub, hloop, hcover⟩
    refine ⟨G.edgeSubgraph M, ?_⟩
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨e, ⟨heM, hinc⟩, huniq⟩ := hcover v v.2
    have hlink := hinc.isLink_other
    have hne : (v : α) ≠ hinc.other := hlink.ne_of_not_isLoopAt (hloop e heM)
    refine ⟨⟨hinc.other, hlink.right_mem⟩, ⟨hne, e, heM, hlink⟩, ?_⟩
    rintro w ⟨-, f, hfM, hf⟩
    have hfe : f = e := huniq f ⟨hfM, hf.inc_left⟩
    subst hfe
    exact Subtype.ext (hf.right_unique hlink)
  · rintro ⟨S, hS⟩
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hS
    refine ⟨{e | ∃ u v : V(G), S.Adj u v ∧ G.pickEdge u v = some e}, ?_, ?_, ?_⟩
    · rintro e ⟨u, v, huv, hp⟩
      obtain ⟨f, hf, hlink⟩ := G.pickEdge_spec (S.adj_sub huv).2
      rw [hf, Option.some_inj] at hp
      exact hp ▸ hlink.edge_mem
    · rintro e ⟨u, v, huv, hp⟩ z
      have hne : (u : α) ≠ v := fun h => (S.adj_sub huv).1 (Subtype.ext h)
      obtain ⟨f, hf, hlink⟩ := G.pickEdge_spec (S.adj_sub huv).2
      rw [hf, Option.some_inj] at hp
      exact hp ▸ hlink.not_isLoopAt_of_ne hne z
    · intro x hx
      obtain ⟨w, hw, hwuniq⟩ := hS ⟨x, hx⟩
      obtain ⟨e₀, he₀, hlink₀⟩ := G.pickEdge_spec (S.adj_sub hw).2
      refine ⟨e₀, ⟨⟨⟨x, hx⟩, w, hw, he₀⟩, hlink₀.inc_left⟩, ?_⟩
      rintro f ⟨⟨u, v, huv, hp⟩, hinc⟩
      obtain ⟨g, hg, hlink⟩ := G.pickEdge_spec (S.adj_sub huv).2
      rw [hg, Option.some_inj] at hp
      subst hp
      rcases hinc.eq_or_eq_of_isLink hlink with hxu | hxv
      · have hu : u = ⟨x, hx⟩ := Subtype.ext hxu.symm
        subst hu
        rw [hwuniq v huv, he₀, Option.some_inj] at hg
        exact hg.symm
      · have hv : v = ⟨x, hx⟩ := Subtype.ext hxv.symm
        subst hv
        rw [G.pickEdge_comm, hwuniq u huv.symm, he₀, Option.some_inj] at hg
        exact hg.symm

/-- Tutte's theorem for finite multigraphs (loops and parallel edges allowed): `G` has a perfect
matching iff no vertex set is a Tutte violator in the underlying simple graph. -/
theorem tutte [Finite V(G)] :
    (∃ M, G.IsPerfectMatching M) ↔ ∀ u, ¬ G.toSimpleGraph.IsTutteViolator u :=
  G.exists_isPerfectMatching_iff.trans SimpleGraph.tutte

private theorem finite_selected_incidence {S : Set β}
    (hfinite : S.Finite) (x : α) :
    Finite {e : β // G.Inc e x ∧ e ∈ S} := by
  let hS : Finite {e : β // e ∈ S} := Set.finite_coe_iff.mpr hfinite
  exact @Finite.of_injective _ _ hS
    (fun e : {e : β // G.Inc e x ∧ e ∈ S} => ⟨e.1, e.2.2⟩)
    (fun e f h => Subtype.ext
      (congrArg (fun z : {e : β // e ∈ S} => z.1) h))

private theorem finite_selected_loops {S : Set β}
    (hfinite : S.Finite) (x : α) :
    Finite {e : β // G.IsLoopAt e x ∧ e ∈ S} := by
  let hS : Finite {e : β // e ∈ S} := Set.finite_coe_iff.mpr hfinite
  exact @Finite.of_injective _ _ hS
    (fun e : {e : β // G.IsLoopAt e x ∧ e ∈ S} => ⟨e.1, e.2.2⟩)
    (fun e f h => Subtype.ext
      (congrArg (fun z : {e : β // e ∈ S} => z.1) h))

/-- A selected edge set is a perfect matching exactly when it has selected
degree one at every vertex.  Finiteness is on the actual selected set, not the
ambient edge type. -/
theorem isPerfectMatching_iff_selectedDegree_eq_one {S : Set β} (hS : S ⊆ E(G))
    (hfinite : S.Finite) :
    G.IsPerfectMatching S ↔ ∀ x ∈ V(G), G.selectedDegree S x = 1 := by
  classical
  constructor
  · rintro ⟨_, hloop, hcover⟩ x hx
    let I := {e : β // G.Inc e x ∧ e ∈ S}
    let L := {e : β // G.IsLoopAt e x ∧ e ∈ S}
    have hI : Finite I := finite_selected_incidence G hfinite x
    have hL : Finite L := finite_selected_loops G hfinite x
    have hi : Nat.card I = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      obtain ⟨e, he, heuniq⟩ := hcover x hx
      refine ⟨⟨e, he.2, he.1⟩, ?_⟩
      intro f
      apply Subtype.ext
      exact heuniq f.1 ⟨f.2.2, f.2.1⟩
    have hl : Nat.card L = 0 := by
      exact (@Finite.card_eq_zero_iff L hL).mpr
        ⟨fun e => hloop e.1 e.2.2 x e.2.1⟩
    change Nat.card I + Nat.card L = 1
    rw [hi, hl]
  · intro hdegree
    refine ⟨hS, ?_, ?_⟩
    · intro e he x hEx
      let L := {f : β // G.IsLoopAt f x ∧ f ∈ S}
      have hL : Finite L := finite_selected_loops G hfinite x
      have hmem : L := ⟨e, ⟨hEx, he⟩⟩
      have hpos : 0 < Nat.card L :=
        (Nat.card_pos_iff).mpr ⟨⟨hmem⟩, hL⟩
      let I := {f : β // G.Inc f x ∧ f ∈ S}
      have hI : Finite I := finite_selected_incidence G hfinite x
      have hposI : 0 < Nat.card I :=
        (Nat.card_pos_iff).mpr ⟨⟨⟨e, ⟨x, hEx⟩, he⟩⟩, hI⟩
      have : 2 ≤ G.selectedDegree S x := by
        change 2 ≤ Nat.card I + Nat.card L
        omega
      rw [hdegree x (G.left_mem_of_isLink hEx)] at this
      omega
    · intro x hx
      let I := {e : β // G.Inc e x ∧ e ∈ S}
      let L := {e : β // G.IsLoopAt e x ∧ e ∈ S}
      have hI : Finite I := finite_selected_incidence G hfinite x
      have hL : Finite L := finite_selected_loops G hfinite x
      have hsum : Nat.card I + Nat.card L = 1 := by
        simpa [selectedDegree, I, L] using hdegree x hx
      have hnoLoop : ∀ e ∈ S, ∀ v, ¬ G.IsLoopAt e v := by
        intro e he v hv
        let Lv := {f : β // G.IsLoopAt f v ∧ f ∈ S}
        let Iv := {f : β // G.Inc f v ∧ f ∈ S}
        have hLv : Finite Lv := finite_selected_loops G hfinite v
        have hIv : Finite Iv := finite_selected_incidence G hfinite v
        have hposL : 0 < Nat.card Lv :=
          (Nat.card_pos_iff).mpr ⟨⟨⟨e, ⟨hv, he⟩⟩⟩, hLv⟩
        have hposI : 0 < Nat.card Iv :=
          (Nat.card_pos_iff).mpr ⟨⟨⟨e, ⟨v, hv⟩, he⟩⟩, hIv⟩
        have hdegree_ge_two : 2 ≤ G.selectedDegree S v := by
          change 2 ≤ Nat.card Iv + Nat.card Lv
          omega
        have hvV : v ∈ V(G) := G.left_mem_of_isLink hv
        rw [hdegree v hvV] at hdegree_ge_two
        omega
      have hl : Nat.card L = 0 :=
        @Nat.card_of_isEmpty L ⟨fun l => hnoLoop l.1 l.2.2 x l.2.1⟩
      have hi : Nat.card I = 1 := by omega
      obtain ⟨e, heuniq⟩ := Nat.card_eq_one_iff_exists.mp hi
      refine ⟨e.1, ⟨e.2.2, e.2.1⟩, ?_⟩
      intro f hf
      have hf' : (⟨f, hf.2, hf.1⟩ : I) = e := heuniq ⟨f, hf.2, hf.1⟩
      exact congrArg Subtype.val hf'

end Graph

namespace Graph

/-- A finite edge set of a simple graph meets every vertex exactly once if and only if it is a
perfect matching of the simple-graph view. -/
theorem isPerfectMatching_ofSimpleGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    (M ⊆ G.edgeFinset ∧ ∀ v : V, (M.filter (fun e => v ∈ e)).card = 1) ↔
      (ofSimpleGraph G).IsPerfectMatching (M : Set (Sym2 V)) := by
  classical
  constructor
  · rintro ⟨hsub, hcard⟩
    have hmem : ∀ e ∈ M, e ∈ G.edgeSet := fun e he => by
      simpa using SimpleGraph.mem_edgeFinset.mp (hsub he)
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simpa using hmem e (Finset.mem_coe.mp he)
    · intro e _ x hl
      exact ofSimpleGraph_not_isLoopAt G e x hl
    · intro x _
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hcard x)
      have haF : a ∈ M.filter (fun e => x ∈ e) := by
        rw [ha]; exact Finset.mem_singleton_self a
      rw [Finset.mem_filter] at haF
      refine ⟨a, ⟨Finset.mem_coe.mpr haF.1, (ofSimpleGraph_inc G).mpr
        ⟨hmem a haF.1, haF.2⟩⟩, ?_⟩
      rintro e ⟨he, hinc⟩
      have heF : e ∈ M.filter (fun e => x ∈ e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_coe.mp he, ((ofSimpleGraph_inc G).mp hinc).2⟩
      rw [ha, Finset.mem_singleton] at heF
      exact heF
  · rintro ⟨hsub, _, hex⟩
    have hsubF : ∀ e ∈ M, e ∈ G.edgeSet := fun e he => by
      have := hsub (Finset.mem_coe.mpr he)
      simpa using this
    refine ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr (hsubF e he), fun x => ?_⟩
    obtain ⟨a, ha, huniq⟩ := hex x (Set.mem_univ x)
    rw [Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hxe⟩
      exact huniq e ⟨Finset.mem_coe.mpr he, (ofSimpleGraph_inc G).mpr ⟨hsubF e he, hxe⟩⟩
    · rintro rfl
      exact ⟨Finset.mem_coe.mp ha.1, ((ofSimpleGraph_inc G).mp ha.2).2⟩

end Graph
