module
public import Cubic.Multigraph.Multipole
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Denumerable
@[expose] public section

/-!
# Relabeling and incidence transport for multigraphs

`Graph.map` changes only vertex names and can identify vertices. This file provides explicit maps
on both vertices and edges. Embeddings preserve and reflect the incidence relation on mapped
edges; isomorphisms additionally relabel the whole vertex and edge types bijectively.
-/

namespace Graph

variable {α β α' β' α'' β'' : Type*}

/-- An injective incidence-preserving map of multigraphs. `vertex_mem` allows an embedding into a
larger graph, while `isLink_iff` rules out extra incidences on the image of each mapped edge. -/
structure Embedding (G : Graph α β) (H : Graph α' β') where
  vertexMap : α → α'
  edgeMap : β → β'
  vertexMap_injective : Function.Injective vertexMap
  edgeMap_injective : Function.Injective edgeMap
  vertex_mem : ∀ ⦃x⦄, x ∈ V(G) → vertexMap x ∈ V(H)
  edge_mem_iff : ∀ e, e ∈ E(G) ↔ edgeMap e ∈ E(H)
  isLink_iff : ∀ e x y, G.IsLink e x y ↔ H.IsLink (edgeMap e) (vertexMap x) (vertexMap y)

namespace Embedding

variable {G : Graph α β} {H : Graph α' β'} {K : Graph α'' β''}

@[simp] theorem map_isLink (f : Embedding G H) (e : β) (x y : α) :
    H.IsLink (f.edgeMap e) (f.vertexMap x) (f.vertexMap y) ↔ G.IsLink e x y :=
  (f.isLink_iff e x y).symm

theorem map_inc (f : Embedding G H) {e : β} {x : α} (h : G.Inc e x) :
    H.Inc (f.edgeMap e) (f.vertexMap x) := by
  obtain ⟨y, hy⟩ := h
  exact (f.isLink_iff e x y).mp hy |>.inc_left

theorem inc_iff (f : Embedding G H) (e : β) (x : α) :
    H.Inc (f.edgeMap e) (f.vertexMap x) ↔ G.Inc e x := by
  constructor
  · rintro ⟨y, hy⟩
    have he : e ∈ E(G) := (f.edge_mem_iff e).2 (Graph.Inc.edge_mem ⟨y, hy⟩)
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
    have hmap := (f.isLink_iff e u v).mp huv
    rcases hy.left_eq_or_eq hmap with hxu | hxv
    · exact (f.vertexMap_injective hxu).symm ▸ huv.inc_left
    · exact (f.vertexMap_injective hxv).symm ▸ huv.inc_right
  · exact f.map_inc

theorem map_loop (f : Embedding G H) {e : β} {x : α} (h : G.IsLoopAt e x) :
    H.IsLoopAt (f.edgeMap e) (f.vertexMap x) :=
  (f.isLink_iff e x x).mp h

def refl (G : Graph α β) : Embedding G G where
  vertexMap := id
  edgeMap := id
  vertexMap_injective := Function.injective_id
  edgeMap_injective := Function.injective_id
  vertex_mem := by intro x hx; exact hx
  edge_mem_iff := by intros; rfl
  isLink_iff := by intros; rfl

def trans (f : Embedding G H) (g : Embedding H K) : Embedding G K where
  vertexMap := g.vertexMap ∘ f.vertexMap
  edgeMap := g.edgeMap ∘ f.edgeMap
  vertexMap_injective := g.vertexMap_injective.comp f.vertexMap_injective
  edgeMap_injective := g.edgeMap_injective.comp f.edgeMap_injective
  vertex_mem := by intro x hx; exact g.vertex_mem (f.vertex_mem hx)
  edge_mem_iff := fun e => (f.edge_mem_iff e).trans (g.edge_mem_iff (f.edgeMap e))
  isLink_iff := by
    intro e x y
    exact (f.isLink_iff e x y).trans
      (g.isLink_iff (f.edgeMap e) (f.vertexMap x) (f.vertexMap y))

end Embedding

/-- The map on actual vertices induced by an embedding. -/
def Embedding.vertexSubtypeMap {G : Graph α β} {H : Graph α' β'} (f : Embedding G H) :
    V(G) → V(H) :=
  fun x => ⟨f.vertexMap x.1, f.vertex_mem x.2⟩

/-- An embedding that is onto the vertices and edges of its target is an isomorphism of the underlying simple graphs.
Loops and parallel edges play no role. -/
noncomputable def Embedding.toSimpleIso {G : Graph α β} {H : Graph α' β'} (f : Embedding G H)
    (hv : ∀ y ∈ V(H), ∃ x ∈ V(G), f.vertexMap x = y)
    (he : ∀ g ∈ E(H), ∃ e, f.edgeMap e = g) :
    G.toSimpleGraph ≃g H.toSimpleGraph where
  toEquiv := Equiv.ofBijective f.vertexSubtypeMap
    ⟨fun x y h => Subtype.ext (f.vertexMap_injective (congrArg Subtype.val h)),
      fun y => by
        obtain ⟨x, hx, hxy⟩ := hv y.1 y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  map_rel_iff' := by
    intro x y
    show (f.vertexSubtypeMap x ≠ f.vertexSubtypeMap y ∧ H.Adj (f.vertexMap x.1) (f.vertexMap y.1)) ↔
      (x ≠ y ∧ G.Adj x.1 y.1)
    constructor
    · rintro ⟨hne, g, hg⟩
      obtain ⟨e, rfl⟩ := he g hg.edge_mem
      exact ⟨fun h => hne (congrArg f.vertexSubtypeMap h), e, (f.isLink_iff e x.1 y.1).mpr hg⟩
    · rintro ⟨hne, e, he'⟩
      exact ⟨fun h => hne (Subtype.ext (f.vertexMap_injective (congrArg Subtype.val h))),
        f.edgeMap e, (f.isLink_iff e x.1 y.1).mp he'⟩

/-- Incidence transfers along a bijection of actual vertices and edges that preserves the link relation between
actual vertices (the data of a `Graph.Multipole.IncBijection`). -/
theorem inc_iff_of_isLink_iff {G : Graph α β} {H : Graph α' β'}
    (ve : V(G) ≃ V(H)) (ee : E(G) ≃ E(H))
    (hl : ∀ (e : E(G)) (x y : V(G)), G.IsLink e.1 x.1 y.1 ↔ H.IsLink (ee e).1 (ve x).1 (ve y).1)
    (e : E(G)) (x : V(G)) : G.Inc e.1 x.1 ↔ H.Inc (ee e).1 (ve x).1 := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(ve ⟨y, hy.right_mem⟩).1, (hl e x ⟨y, hy.right_mem⟩).1 hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨(ve.symm ⟨y, hy.right_mem⟩).1, (hl e x (ve.symm ⟨y, hy.right_mem⟩)).2 ?_⟩
    simpa using hy

/-- A vertex and edge relabeling of an entire multigraph. -/
@[ext]
structure Iso (G : Graph α β) (H : Graph α' β') where
  vertexEquiv : α ≃ α'
  edgeEquiv : β ≃ β'
  vertex_mem_iff : ∀ x, x ∈ V(G) ↔ vertexEquiv x ∈ V(H)
  edge_mem_iff : ∀ e, e ∈ E(G) ↔ edgeEquiv e ∈ E(H)
  isLink_iff : ∀ e x y,
    G.IsLink e x y ↔ H.IsLink (edgeEquiv e) (vertexEquiv x) (vertexEquiv y)

namespace Iso

variable {G : Graph α β} {H : Graph α' β'} {K : Graph α'' β''}

def refl (G : Graph α β) : Iso G G where
  vertexEquiv := Equiv.refl α
  edgeEquiv := Equiv.refl β
  vertex_mem_iff := by intros; rfl
  edge_mem_iff := by intros; rfl
  isLink_iff := by intros; rfl

def trans (f : Iso G H) (g : Iso H K) : Iso G K where
  vertexEquiv := f.vertexEquiv.trans g.vertexEquiv
  edgeEquiv := f.edgeEquiv.trans g.edgeEquiv
  vertex_mem_iff x := (f.vertex_mem_iff x).trans (g.vertex_mem_iff (f.vertexEquiv x))
  edge_mem_iff e := (f.edge_mem_iff e).trans (g.edge_mem_iff (f.edgeEquiv e))
  isLink_iff e x y := (f.isLink_iff e x y).trans
    (g.isLink_iff (f.edgeEquiv e) (f.vertexEquiv x) (f.vertexEquiv y))

def symm (f : Iso G H) : Iso H G where
  vertexEquiv := f.vertexEquiv.symm
  edgeEquiv := f.edgeEquiv.symm
  vertex_mem_iff x := by
    simpa using (f.vertex_mem_iff (f.vertexEquiv.symm x)).symm
  edge_mem_iff e := by
    simpa using (f.edge_mem_iff (f.edgeEquiv.symm e)).symm
  isLink_iff e x y := by
    simpa using (f.isLink_iff (f.edgeEquiv.symm e)
      (f.vertexEquiv.symm x) (f.vertexEquiv.symm y)).symm

def toEmbedding (f : Iso G H) : Embedding G H where
  vertexMap := f.vertexEquiv
  edgeMap := f.edgeEquiv
  vertexMap_injective := f.vertexEquiv.injective
  edgeMap_injective := f.edgeEquiv.injective
  vertex_mem := by intro x hx; exact (f.vertex_mem_iff x).mp hx
  edge_mem_iff := f.edge_mem_iff
  isLink_iff := f.isLink_iff

end Iso

/-- Relabel both ambient types of `G`. Unused ambient names remain unused under the equivalences. -/
def relabel (G : Graph α β) (vertexEquiv : α ≃ α') (edgeEquiv : β ≃ β') : Graph α' β' where
  vertexSet := vertexEquiv '' V(G)
  edgeSet := edgeEquiv '' E(G)
  IsLink e x y := Relation.Map (G.IsLink (edgeEquiv.symm e)) vertexEquiv vertexEquiv x y
  isLink_symm := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := he
    have hs : Std.Symm (G.IsLink e₀) := G.isLink_symm he₀
    simpa using hs.map vertexEquiv
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h h'
    rcases Relation.map_apply.mp h with ⟨x₁, y₁, h₁, hx₁, hy₁⟩
    rcases Relation.map_apply.mp h' with ⟨x₂, y₂, h₂, hx₂, hy₂⟩
    rcases G.eq_or_eq_of_isLink_of_isLink h₁ h₂ with hxy | hxy
    · exact Or.inl (hx₁.symm.trans ((congrArg vertexEquiv hxy).trans hx₂))
    · exact Or.inr (hx₁.symm.trans ((congrArg vertexEquiv hxy).trans hy₂))
  edge_mem_iff_exists_isLink := by
    intro e
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he₀
      exact ⟨vertexEquiv x, vertexEquiv y, Relation.map_apply.mpr
        ⟨x, y, by simpa, rfl, rfl⟩⟩
    · rintro ⟨x, y, hxy⟩
      obtain ⟨x₀, y₀, hxy₀, rfl, rfl⟩ := Relation.map_apply.mp hxy
      exact ⟨edgeEquiv.symm e, hxy₀.edge_mem, by simp⟩
  left_mem_of_isLink := by
    intro e x y h
    obtain ⟨x₀, y₀, h₀, hx₀, _⟩ := Relation.map_apply.mp h
    exact ⟨x₀, h₀.left_mem, hx₀⟩

@[simp] theorem relabel_vertex_mem (G : Graph α β) (v : α ≃ α') (e : β ≃ β') (x : α) :
    v x ∈ V(G.relabel v e) ↔ x ∈ V(G) := by
  simp [relabel]

@[simp] theorem relabel_isLink (G : Graph α β) (v : α ≃ α') (e : β ≃ β')
    (f : β') (x y : α') :
    (G.relabel v e).IsLink f x y ↔
      G.IsLink (e.symm f) (v.symm x) (v.symm y) := by
  constructor
  · change (∃ a b, G.IsLink (e.symm f) a b ∧ v a = x ∧ v b = y) → _
    rintro ⟨a, b, hab, ha, hb⟩
    have ha' : a = v.symm x := v.injective (ha.trans (v.apply_symm_apply x).symm)
    have hb' : b = v.symm y := v.injective (hb.trans (v.apply_symm_apply y).symm)
    simpa [ha', hb'] using hab
  · intro h
    exact ⟨v.symm x, v.symm y, h, v.apply_symm_apply x, v.apply_symm_apply y⟩

/-- The canonical isomorphism from a graph to its relabeling. -/
def relabelIso (G : Graph α β) (v : α ≃ α') (e : β ≃ β') : Iso G (G.relabel v e) where
  vertexEquiv := v
  edgeEquiv := e
  vertex_mem_iff := by intro x; simp
  edge_mem_iff := by
    intro f
    constructor
    · intro hf
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet hf
      have hxy' : (G.relabel v e).IsLink (e f) (v x) (v y) := by
        apply (relabel_isLink G v e (e f) (v x) (v y)).2
        simpa using hxy
      exact hxy'.edge_mem
    · intro hf
      obtain ⟨x, y, hxy⟩ := (G.relabel v e).exists_isLink_of_mem_edgeSet hf
      have hxy' : G.IsLink (e.symm (e f)) (v.symm x) (v.symm y) :=
        (relabel_isLink G v e (e f) x y).mp hxy
      have he : e.symm (e f) ∈ E(G) := hxy'.edge_mem
      simpa using he
  isLink_iff := by intro f x y; simp


/-! ### Isomorphisms from partial maps

A bijection between two subsets of countable types whose complements are infinite extends to an equivalence of
the whole types. Injective vertex and edge maps that are onto the vertex and edge sets of two multigraphs, and
preserve links, therefore give an isomorphism (`iso_of_maps`). The finite-set variant (`iso_of_partial`) is a
corollary, and the simple-graph variant (`iso_of_simple_maps`) constructs its edge map from the vertex map. -/

section PartialMaps

/-- An injection on `A` with image `B` extends to an equivalence of countable types whose complements of `A` and
`B` are infinite; the equivalence agrees with `f` on `A` and maps `A` onto `B`. -/
theorem exists_equiv_extend {α β : Type*} [Countable α] [Countable β] {A : Set α} {B : Set β}
    (f : α → β) (hinj : Set.InjOn f A) (hsurj : f '' A = B) (hAc : Aᶜ.Infinite) (hBc : Bᶜ.Infinite) :
    ∃ e : α ≃ β, (∀ x ∈ A, e x = f x) ∧ ∀ x, x ∈ A ↔ e x ∈ B := by
  classical
  let eA : A ≃ B := Equiv.ofBijective
    (fun a : A => (⟨f a.1, by rw [← hsurj]; exact ⟨a.1, a.2, rfl⟩⟩ : B))
    ⟨fun a b h => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val h)), fun b => by
      obtain ⟨x, hx, hfx⟩ : b.1 ∈ f '' A := by rw [hsurj]; exact b.2
      exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
  have := hAc.to_subtype
  have := hBc.to_subtype
  obtain ⟨eC⟩ : Nonempty (↥(Aᶜ : Set α) ≃ ↥(Bᶜ : Set β)) := nonempty_equiv_of_countable
  refine ⟨(Equiv.Set.sumCompl A).symm.trans ((eA.sumCongr eC).trans (Equiv.Set.sumCompl B)), ?_, ?_⟩
  · intro x hx
    simp only [Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hx, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.Set.sumCompl_apply_inl]
    rfl
  · intro x
    by_cases hx : x ∈ A
    · have hB : (Equiv.Set.sumCompl A).symm.trans ((eA.sumCongr eC).trans (Equiv.Set.sumCompl B)) x ∈ B := by
        simp only [Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hx, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.Set.sumCompl_apply_inl]
        exact (eA ⟨x, hx⟩).2
      exact ⟨fun _ => hB, fun _ => hx⟩
    · have hB : ¬ ((Equiv.Set.sumCompl A).symm.trans ((eA.sumCongr eC).trans (Equiv.Set.sumCompl B)) x ∈ B) := by
        simp only [Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hx, Equiv.sumCongr_apply,
          Sum.map_inr, Equiv.Set.sumCompl_apply_inr]
        exact (eC ⟨x, hx⟩).2
      exact ⟨fun h => absurd h hx, fun h => absurd h hB⟩

/-- A graph isomorphism from vertex and edge maps `fV`, `fE` on countable types that are injective on `V(G)` and
`E(G)` with images `V(G')` and `E(G')`, preserve links on vertices of `G`, and have infinite complements. -/
theorem iso_of_maps {α β α' β' : Type*} [Countable α] [Countable β] [Countable α'] [Countable β']
    {G : Graph α β} {G' : Graph α' β'} (fV : α → α') (fE : β → β')
    (hV : Set.InjOn fV V(G)) (hVs : fV '' V(G) = V(G')) (hE : Set.InjOn fE E(G)) (hEs : fE '' E(G) = E(G'))
    (hVc : V(G)ᶜ.Infinite) (hVc' : V(G')ᶜ.Infinite) (hEc : E(G)ᶜ.Infinite) (hEc' : E(G')ᶜ.Infinite)
    (hlink : ∀ k x y, k ∈ E(G) → x ∈ V(G) → y ∈ V(G) → (G.IsLink k x y ↔ G'.IsLink (fE k) (fV x) (fV y))) :
    Nonempty (Graph.Iso G G') := by
  obtain ⟨eV, hVext, hVmem⟩ := exists_equiv_extend fV hV hVs hVc hVc'
  obtain ⟨eE, hEext, hEmem⟩ := exists_equiv_extend fE hE hEs hEc hEc'
  refine ⟨⟨eV, eE, fun x => hVmem x, fun e => hEmem e, fun e x y => ?_⟩⟩
  constructor
  · intro h
    have hx : x ∈ V(G) := h.left_mem
    have hy : y ∈ V(G) := h.right_mem
    rw [hVext x hx, hVext y hy, hEext e h.edge_mem]
    exact (hlink e x y h.edge_mem hx hy).1 h
  · intro h
    have hx : x ∈ V(G) := (hVmem x).2 h.left_mem
    have hy : y ∈ V(G) := (hVmem y).2 h.right_mem
    have he : e ∈ E(G) := (hEmem e).2 h.edge_mem
    rw [hVext x hx, hVext y hy, hEext e he] at h
    exact (hlink e x y he hx hy).2 h

/-- Injective vertex and edge maps on countable infinite types, onto the vertex and edge sets of two multigraphs
with finite vertex and edge sets, that preserve all links, give a `Graph.Iso`. -/
theorem iso_of_partial {α β α' β' : Type*} [Countable α] [Countable β] [Countable α'] [Countable β']
    [Infinite α] [Infinite β] [Infinite α'] [Infinite β'] {G : Graph α β} {G' : Graph α' β'}
    (hV : V(G).Finite) (hE : E(G).Finite) {fV : α → α'} {fE : β → β'}
    (hfV : Function.Injective fV) (hfE : Function.Injective fE)
    (hVs : fV '' V(G) = V(G')) (hEs : fE '' E(G) = E(G'))
    (hl : ∀ k x y, G.IsLink k x y ↔ G'.IsLink (fE k) (fV x) (fV y)) :
    Nonempty (Graph.Iso G G') :=
  iso_of_maps fV fE hfV.injOn hVs hfE.injOn hEs hV.infinite_compl (hVs ▸ hV.image fV).infinite_compl
    hE.infinite_compl (hEs ▸ hE.image fE).infinite_compl (fun k x y _ _ _ => hl k x y)

/-- The two ends of a link of a loopless multigraph are determined up to order. -/
theorem ends_of_isLink {α β : Type*} {G : Graph α β} [G.Loopless] {f : β} {u v u' v' : α}
    (h : G.IsLink f u v) (h' : G.IsLink f u' v') : (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rcases h.left_eq_or_eq h' with h1 | h1 <;> rcases h.symm.left_eq_or_eq h' with h2 | h2
  · exfalso
    have hv : v = u := h2.trans h1.symm
    rw [hv] at h
    exact (Graph.not_isLoopAt G f u) h
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exfalso
    have hv : v = u := h2.trans h1.symm
    rw [hv] at h
    exact (Graph.not_isLoopAt G f u) h

/-- Simple finite multigraphs whose vertices and adjacencies are matched by a bijection `φ` are isomorphic. The
edge map is built from the ends: an edge of `H` goes to an edge of `L` joining the images of its ends. -/
theorem iso_of_simple_maps {α β α' β' : Type*} [Countable α] [Countable β] [Countable α'] [Countable β']
    [Infinite α] [Infinite β] [Infinite α'] [Infinite β'] [Nonempty β']
    {H : Graph α β} {L : Graph α' β'} [H.Simple] [L.Simple]
    (hVH : V(H).Finite) (hEH : E(H).Finite) (hVL : V(L).Finite) (hEL : E(L).Finite)
    {φ : α → α'} (hφ : Function.Bijective φ)
    (hV : ∀ x, x ∈ V(H) ↔ φ x ∈ V(L))
    (hadj : ∀ x y, (∃ k, H.IsLink k x y) ↔ ∃ k, L.IsLink k (φ x) (φ y)) :
    Nonempty (Graph.Iso H L) := by
  classical
  obtain ⟨fE, hfE⟩ : ∃ fE : β → β', ∀ e, (∃ x y, H.IsLink e x y) →
      ∃ x y, H.IsLink e x y ∧ L.IsLink (fE e) (φ x) (φ y) := by
    refine ⟨fun e => Classical.epsilon (fun g => ∃ x y, H.IsLink e x y ∧ L.IsLink g (φ x) (φ y)), ?_⟩
    rintro e ⟨x, y, hxy⟩
    obtain ⟨f, hf⟩ := (hadj x y).mp ⟨e, hxy⟩
    have hex : ∃ g, ∃ x' y', H.IsLink e x' y' ∧ L.IsLink g (φ x') (φ y') := ⟨f, x, y, hxy, hf⟩
    exact Classical.epsilon_spec hex
  -- the image of an `H`-link is the `L`-link of the images of its ends
  have hlinkE : ∀ e x y, H.IsLink e x y → L.IsLink (fE e) (φ x) (φ y) := by
    intro e x y hxy
    obtain ⟨x', y', hxy', hL⟩ := hfE e ⟨x, y, hxy⟩
    rcases ends_of_isLink hxy hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hL
    · rw [h1, h2]; exact hL.symm
  have hinjE : Set.InjOn fE E(H) := by
    intro e he e' he' heq
    obtain ⟨x, y, hxy⟩ := (H.edge_mem_iff_exists_isLink e).mp he
    obtain ⟨x', y', hxy'⟩ := (H.edge_mem_iff_exists_isLink e').mp he'
    have h1 := hlinkE e x y hxy
    have h2 := hlinkE e' x' y' hxy'
    rw [heq] at h1
    have key : H.IsLink e' x y := by
      rcases ends_of_isLink h1 h2 with ⟨a, b⟩ | ⟨a, b⟩
      · rw [hφ.1 a, hφ.1 b]; exact hxy'
      · rw [hφ.1 a, hφ.1 b]; exact hxy'.symm
    exact hxy.eq key
  have himgE : fE '' E(H) = E(L) := by
    ext f
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, y, hxy⟩ := (H.edge_mem_iff_exists_isLink e).mp he
      exact (hlinkE e x y hxy).edge_mem
    · intro hf
      obtain ⟨u, v, huv⟩ := (L.edge_mem_iff_exists_isLink f).mp hf
      obtain ⟨x, rfl⟩ := hφ.2 u
      obtain ⟨y, rfl⟩ := hφ.2 v
      obtain ⟨k, hk⟩ := (hadj x y).mpr ⟨f, huv⟩
      have hl := hlinkE k x y hk
      exact ⟨k, (H.edge_mem_iff_exists_isLink k).mpr ⟨x, y, hk⟩, hl.eq huv⟩
  have himgV : φ '' V(H) = V(L) := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hV x).mp hx
    · intro hu
      obtain ⟨x, rfl⟩ := hφ.2 u
      exact ⟨x, (hV x).mpr hu, rfl⟩
  obtain ⟨eV, hVe, hVmem⟩ := exists_equiv_extend φ (fun a _ b _ h => hφ.1 h) himgV
    hVH.infinite_compl hVL.infinite_compl
  obtain ⟨eE, hEe, hEmem⟩ := exists_equiv_extend fE hinjE himgE hEH.infinite_compl hEL.infinite_compl
  refine ⟨⟨eV, eE, fun x => hVmem x, fun e => hEmem e, fun e x y => ?_⟩⟩
  constructor
  · intro hxy
    have he : e ∈ E(H) := hxy.edge_mem
    rw [hEe e he, hVe x hxy.left_mem, hVe y hxy.right_mem]
    exact hlinkE e x y hxy
  · intro hl
    have he : e ∈ E(H) := (hEmem e).mpr hl.edge_mem
    have hx : x ∈ V(H) := (hVmem x).mpr hl.left_mem
    have hy : y ∈ V(H) := (hVmem y).mpr hl.right_mem
    rw [hEe e he, hVe x hx, hVe y hy] at hl
    obtain ⟨x', y', hxy'⟩ := (H.edge_mem_iff_exists_isLink e).mp he
    have h2 := hlinkE e x' y' hxy'
    have key : H.IsLink e x y := by
      rcases ends_of_isLink hl h2 with ⟨a, b⟩ | ⟨a, b⟩
      · rw [hφ.1 a, hφ.1 b]; exact hxy'
      · rw [hφ.1 a, hφ.1 b]; exact hxy'.symm
    exact key

/-- Simple graphs on `ℕ` with finite vertex and edge sets are isomorphic as soon as a partial vertex map `f`,
injective on `V(H)` with image `V(L)`, preserves adjacency between vertices of `V(H)`. No edge map is needed: for
simple graphs the edge map is built from the vertex map (`iso_of_simple_maps`). The vertex map is first extended
to an equivalence of `ℕ` (`exists_equiv_extend`; the complements of the finite vertex sets are infinite). -/
theorem iso_of_simple_partial {H L : Graph ℕ ℕ} [H.Simple] [L.Simple] (hVH : V(H).Finite) (hEH : E(H).Finite)
    (hVL : V(L).Finite) (hEL : E(L).Finite) {f : ℕ → ℕ} (hinj : Set.InjOn f V(H)) (hsurj : f '' V(H) = V(L))
    (hadj : ∀ x y, x ∈ V(H) → y ∈ V(H) → ((∃ k, H.IsLink k x y) ↔ ∃ k, L.IsLink k (f x) (f y))) :
    Nonempty (Graph.Iso H L) := by
  classical
  obtain ⟨e, hef, hiff⟩ := exists_equiv_extend f hinj hsurj hVH.infinite_compl hVL.infinite_compl
  refine iso_of_simple_maps hVH hEH hVL hEL (φ := e) e.bijective (fun x => hiff x) ?_
  intro x y
  by_cases hx : x ∈ V(H)
  · by_cases hy : y ∈ V(H)
    · rw [hef x hx, hef y hy]
      exact hadj x y hx hy
    · constructor
      · rintro ⟨k, hk⟩
        exact absurd (H.left_mem_of_isLink hk.symm) (fun h => hy h)
      · rintro ⟨k, hk⟩
        exact absurd ((hiff y).2 (L.left_mem_of_isLink hk.symm)) hy
  · constructor
    · rintro ⟨k, hk⟩
      exact absurd (H.left_mem_of_isLink hk) hx
    · rintro ⟨k, hk⟩
      exact absurd ((hiff x).2 (L.left_mem_of_isLink hk)) hx

end PartialMaps

end Graph

namespace Graph.Multipole

variable {α β α' β' κ : Type*} {M : Graph.Multipole α β} {N : Graph.Multipole α' β'}

/-- An incidence embedding of multipoles that preserves terminal status on actual source
vertices. -/
structure Embedding (M : Graph.Multipole α β) (N : Graph.Multipole α' β') where
  graphEmbedding : Graph.Embedding M.graph N.graph
  terminal_iff : ∀ x, x ∈ V(M.graph) →
    (x ∈ M.terminals ↔ graphEmbedding.vertexMap x ∈ N.terminals)

namespace Embedding

theorem internal_iff (f : Embedding M N) {x : α} (hx : x ∈ V(M.graph)) :
    x ∈ M.internal ↔ f.graphEmbedding.vertexMap x ∈ N.internal := by
  change (x ∈ V(M.graph) ∧ x ∉ M.terminals) ↔
    (f.graphEmbedding.vertexMap x ∈ V(N.graph) ∧
      f.graphEmbedding.vertexMap x ∉ N.terminals)
  constructor
  · rintro ⟨_, hterm⟩
    exact ⟨f.graphEmbedding.vertex_mem hx,
      fun ht => hterm ((f.terminal_iff x hx).mpr ht)⟩
  · rintro ⟨_, hterm⟩
    exact ⟨hx, fun ht => hterm ((f.terminal_iff x hx).mp ht)⟩

/-- A proper colouring restricts along a multipole embedding by pulling edge colours back. -/
theorem isProperColouring_preimage (f : Embedding M N) (c : β' → κ)
    (hc : N.IsProperColouring c) : M.IsProperColouring (c ∘ f.graphEmbedding.edgeMap) := by
  intro x hx
  have hxV : x ∈ V(M.graph) := hx.1
  have hx' : f.graphEmbedding.vertexMap x ∈ N.internal := (f.internal_iff hxV).mp hx
  obtain ⟨hloop, hdistinct⟩ := hc _ hx'
  refine ⟨fun e he => ?_, fun e₁ e₂ h₁ h₂ hcol => ?_⟩
  · apply hloop (f.graphEmbedding.edgeMap e)
    exact (f.graphEmbedding.isLink_iff e x x).mp he
  · have h₁' := f.graphEmbedding.map_inc h₁
    have h₂' := f.graphEmbedding.map_inc h₂
    have hcol' : c (f.graphEmbedding.edgeMap e₁) = c (f.graphEmbedding.edgeMap e₂) := hcol
    exact f.graphEmbedding.edgeMap_injective (hdistinct _ _ h₁' h₂' hcol')

end Embedding

/-- An isomorphism of multipoles also preserves the terminal set. -/
@[ext]
structure Iso (M : Graph.Multipole α β) (N : Graph.Multipole α' β') where
  graphIso : Graph.Iso M.graph N.graph
  terminal_iff : ∀ x, x ∈ M.terminals ↔ graphIso.vertexEquiv x ∈ N.terminals

namespace Iso

def toEmbedding (f : Iso M N) : Embedding M N where
  graphEmbedding := f.graphIso.toEmbedding
  terminal_iff := by intro x _; exact f.terminal_iff x

theorem internal_iff (f : Iso M N) (x : α) :
    x ∈ M.internal ↔ f.graphIso.vertexEquiv x ∈ N.internal := by
  simp only [Multipole.internal, Set.mem_sdiff, f.graphIso.vertex_mem_iff,
    f.terminal_iff]

end Iso

end Graph.Multipole
