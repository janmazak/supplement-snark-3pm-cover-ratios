module
public import Cubic.Multigraph.ThreeEdgeColouring
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

/-!
# Vertex deletion and one-vertex boundary parity (graph case)

Graph case (no terminals) of the one-vertex part of `rr:vertex-deletion-boundary-parity`.

* `Graph.avoidEdges G S`: the edges of `G` with no end in `S`, i.e. the edge set of `G - S`.
* `Graph.IsDelColouring G S c`: `c` is a proper three-edge-colouring of `G - S`.
* `Graph.card_missing_odd`: for a loopless cubic multigraph, a vertex `v`, and a proper colouring
  of `G - v`, each colour `k` is missing at an odd number of vertices `x ≠ v`
  (a vertex misses `k` when no colour-`k` edge of `G - v` meets it).
* `Graph.sum_card_missing`: the three colour classes miss three vertex-colour pairs in total.
* `Graph.delColourable_of_singleton`: if `G - v` is three-edge-colourable, so is `G`.

No simplicity or connectivity hypothesis is used.
-/

namespace Graph

section Defs

variable {α β : Type*}

/-- The edges of `G` with no end in `S`: the edge set of `G` minus `S` and its incident edges. -/
def avoidEdges (G : Graph α β) (S : Set α) : Set β :=
  {e | e ∈ E(G) ∧ ∀ x ∈ S, ¬ G.Inc e x}

/-- `c` properly three-edge-colours `G - S`: at each vertex outside `S` there is no remaining loop,
and distinct remaining edges at that vertex have distinct colours. -/
def IsDelColouring (G : Graph α β) (S : Set α) (c : β → Fin 3) : Prop :=
  ∀ x ∈ V(G), x ∉ S → (∀ e ∈ G.avoidEdges S, ¬ G.IsLoopAt e x) ∧
    ∀ e ∈ G.avoidEdges S, ∀ f ∈ G.avoidEdges S, G.Inc e x → G.Inc f x → c e = c f → e = f

/-- `G - S` is three-edge-colourable. For `S = ∅` this is three-edge-colourability of `G`. -/
def DelColourable (G : Graph α β) (S : Set α) : Prop :=
  ∃ c : β → Fin 3, G.IsDelColouring S c

theorem mem_avoidEdges_singleton {G : Graph α β} {v : α} {e : β} :
    e ∈ G.avoidEdges {v} ↔ e ∈ E(G) ∧ ¬ G.Inc e v := by
  simp [avoidEdges]

theorem mem_avoidEdges_empty {G : Graph α β} {e : β} : e ∈ G.avoidEdges ∅ ↔ e ∈ E(G) := by
  simp [avoidEdges]

end Defs

section Parity

open scoped Classical

variable {α β : Type*} {G : Graph α β}

/-- Selected degree of a finite edge set, as a count of its edges meeting `x`. -/
theorem selectedDegree_eq_card [G.Loopless] {S : Set β} (hS : S.Finite) (x : α) :
    G.selectedDegree S x = (hS.toFinset.filter (fun e => G.Inc e x)).card := by
  have h := natCard_subtype_eq_card_finset_filter hS.toFinset (fun e => G.Inc e x ∧ e ∈ S)
    (fun e he => (Set.Finite.mem_toFinset hS).2 he.2)
  unfold selectedDegree
  have hL : Nat.card {e : β // G.IsLoopAt e x ∧ e ∈ S} = 0 :=
    @Nat.card_of_isEmpty _ ⟨fun e => G.not_isLoopAt e.1 x e.2.1⟩
  rw [hL, add_zero, h]
  congr 1
  ext e
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  tauto

/-- A finset of pairwise equal elements has cardinality given by its non-emptiness. -/
theorem card_eq_ite_of_subsingleton {s : Finset β} (hs : ∀ e ∈ s, ∀ f ∈ s, e = f) :
    s.card = if s.Nonempty then 1 else 0 := by
  by_cases h : s.Nonempty
  · rw [ite_eq_left h]
    have h1 : s.card ≤ 1 := Finset.card_le_one.2 hs
    have h2 : 0 < s.card := Finset.card_pos.2 h
    omega
  · rw [ite_eq_right h, Finset.not_nonempty_iff_eq_empty.1 h, Finset.card_empty]

/-- The selected degree at `x ∉ S` of one colour class of `G - S` is the indicator of the
existence of an edge of that colour at `x`. -/
theorem selectedDegree_colour_eq_ite [G.Loopless] {c : β → Fin 3} {S : Set α}
    (hc : G.IsDelColouring S c) {x : α} (hx : x ∈ V(G)) (hxS : x ∉ S) (k : Fin 3)
    (hK : {e | e ∈ G.avoidEdges S ∧ c e = k}.Finite) :
    G.selectedDegree {e | e ∈ G.avoidEdges S ∧ c e = k} x =
      if ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges S ∧ c e = k then 1 else 0 := by
  rw [selectedDegree_eq_card hK x]
  have hs : ∀ e ∈ hK.toFinset.filter (fun e => G.Inc e x), ∀ f ∈ hK.toFinset.filter
      (fun e => G.Inc e x), e = f := by
    intro e he f hf
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at he hf
    exact (hc x hx hxS).2 e he.1.1 f hf.1.1 he.2 hf.2 (he.1.2.trans hf.1.2.symm)
  rw [card_eq_ite_of_subsingleton hs]
  have hne : (hK.toFinset.filter (fun e => G.Inc e x)).Nonempty ↔
      ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges S ∧ c e = k := by
    constructor
    · rintro ⟨e, he⟩
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at he
      exact ⟨e, he.2, he.1.1, he.1.2⟩
    · rintro ⟨e, h1, h2, h3⟩
      exact ⟨e, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset hK).2 ⟨h2, h3⟩, h1⟩⟩
  by_cases h : (hK.toFinset.filter (fun e => G.Inc e x)).Nonempty
  · rw [ite_eq_left h, ite_eq_left (hne.1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hne.2 h'))]

/-- The total selected degree of the vertices of a finite vertex set, for a cubic loopless graph,
is `3` times its size, and this total is twice the number of edges: the vertex count is even. -/
theorem card_vertices_even (hfin : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3) (FV : Finset α) (hFV : ∀ x, x ∈ FV ↔ x ∈ V(G)) :
    Even FV.card := by
  have hsum := sum_selectedDegree_of_endpoints (G := G) (S := E(G)) subset_rfl hfin FV
    (fun e _ x hx => (hFV x).2 hx.vertex_mem)
  have hsum' : ∑ x ∈ FV, G.selectedDegree E(G) x = ∑ x ∈ FV, 3 := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [selectedDegree_edgeSet, hcub x ((hFV x).1 hx)]
  rw [hsum', Finset.sum_const, smul_eq_mul] at hsum
  rw [Nat.even_iff]
  omega

/-- Each colour is missing at an odd number of vertices `x ≠ v`: the vertices of `G - v` meeting
colour `k` form a matching, covering an even number of the odd set `FV \ {v}`. -/
theorem card_missing_odd [G.Loopless] (hfin : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3) (FV : Finset α) (hFV : ∀ x, x ∈ FV ↔ x ∈ V(G))
    {v : α} (hv : v ∈ V(G)) {c : β → Fin 3} (hc : G.IsDelColouring {v} c) (k : Fin 3) :
    ((FV.erase v).filter (fun x => ¬ ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k)).card
      % 2 = 1 := by
  set K : Set β := {e | e ∈ G.avoidEdges {v} ∧ c e = k} with hKdef
  have hK : K.Finite := hfin.subset (fun e he => he.1.1)
  have hsum1 := sum_selectedDegree_of_endpoints (G := G) (S := K)
    (fun e he => he.1.1) hK (FV.erase v) (by
      intro e he x hx
      refine Finset.mem_erase.2 ⟨fun hxv => he.1.2 v (Set.mem_singleton v) (hxv ▸ hx), ?_⟩
      exact (hFV x).2 hx.vertex_mem)
  have hsum2 : ∑ x ∈ FV.erase v, G.selectedDegree K x =
      ((FV.erase v).filter (fun x => ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hxv, hxFV⟩ := Finset.mem_erase.1 hx
    exact selectedDegree_colour_eq_ite hc ((hFV x).1 hxFV) (by simpa using hxv) k hK
  have hpart := Finset.card_filter_add_card_filter_not (s := FV.erase v)
    (p := fun x => ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k)
  have hF : (FV.erase v).card + 1 = FV.card := Finset.card_erase_add_one ((hFV v).2 hv)
  have hev := card_vertices_even hfin hcub FV hFV
  rw [Nat.even_iff] at hev
  omega

/-- A colour class of a finite edge set meeting `x`: its count is the indicator of an edge of
that colour, given that colours are distinct at `x`. -/
theorem card_filter_colour_ite {s : Finset β} {c : β → Fin 3}
    (hs : ∀ e ∈ s, ∀ f ∈ s, c e = c f → e = f) (k : Fin 3) :
    (s.filter (fun e => c e = k)).card = if ∃ e ∈ s, c e = k then 1 else 0 := by
  have hsub : ∀ e ∈ s.filter (fun e => c e = k), ∀ f ∈ s.filter (fun e => c e = k), e = f := by
    intro e he f hf
    simp only [Finset.mem_filter] at he hf
    exact hs e he.1 f hf.1 (he.2.trans hf.2.symm)
  by_cases h : ∃ e ∈ s, c e = k
  · obtain ⟨e, he, hck⟩ := h
    rw [card_eq_ite_of_subsingleton hsub, ite_eq_left ⟨e, Finset.mem_filter.2 ⟨he, hck⟩⟩,
      ite_eq_left ⟨e, he, hck⟩]
  · rw [card_eq_ite_of_subsingleton hsub, ite_eq_right, ite_eq_right h]
    rintro ⟨e, he⟩
    exact h ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩

/-- At a vertex `x ≠ v` of a cubic loopless graph, the colour classes of the edges avoiding `v`
meet `x` in at most one edge each. Summing their indicators over the three colours and adding the
edges at `x` that meet `v` gives three. -/
theorem sum_colour_avoid_eq [G.Loopless] (hfin : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3) {v x : α} (hx : x ∈ V(G)) (hxv : x ≠ v)
    {c : β → Fin 3} (hc : G.IsDelColouring {v} c) :
    ∑ k : Fin 3, (if ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k then 1 else 0) +
      (hfin.toFinset.filter (fun e => G.Inc e x ∧ G.Inc e v)).card = 3 := by
  have hEx3 : (hfin.toFinset.filter (fun e => G.Inc e x)).card = 3 := by
    have h := natCard_subtype_eq_card_finset_filter hfin.toFinset (fun e => G.Inc e x)
      (fun e h => (Set.Finite.mem_toFinset hfin).2 h.edge_mem)
    rw [← h, ← degree_eq_incidence_card]
    exact hcub x hx
  have hpart : (hfin.toFinset.filter (fun e => G.Inc e x ∧ ¬ G.Inc e v)).card +
      (hfin.toFinset.filter (fun e => G.Inc e x ∧ G.Inc e v)).card = 3 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := hfin.toFinset.filter (fun e => G.Inc e x)) (p := fun e => G.Inc e v)
    rw [hEx3, Finset.filter_filter, Finset.filter_filter] at h
    omega
  have hPk : ∀ k : Fin 3, (if ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k then 1 else 0) =
      ((hfin.toFinset.filter (fun e => G.Inc e x ∧ ¬ G.Inc e v)).filter (fun e => c e = k)).card := by
    intro k
    have hs : ∀ e ∈ hfin.toFinset.filter (fun e => G.Inc e x ∧ ¬ G.Inc e v),
        ∀ f ∈ hfin.toFinset.filter (fun e => G.Inc e x ∧ ¬ G.Inc e v), c e = c f → e = f := by
      intro e he f hf hcef
      rw [Finset.mem_filter] at he hf
      exact (hc x hx (by simpa using hxv)).2 e
        (mem_avoidEdges_singleton.2 ⟨(Set.Finite.mem_toFinset hfin).1 he.1, he.2.2⟩) f
        (mem_avoidEdges_singleton.2 ⟨(Set.Finite.mem_toFinset hfin).1 hf.1, hf.2.2⟩)
        he.2.1 hf.2.1 hcef
    rw [card_filter_colour_ite hs k]
    have hiff : (∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k) ↔
        ∃ e ∈ hfin.toFinset.filter (fun e => G.Inc e x ∧ ¬ G.Inc e v), c e = k := by
      constructor
      · rintro ⟨e, hi, ha, hck⟩
        obtain ⟨he1, he2⟩ := mem_avoidEdges_singleton.1 ha
        exact ⟨e, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset hfin).2 he1, hi, he2⟩, hck⟩
      · rintro ⟨e, he, hck⟩
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 he
        exact ⟨e, h2, mem_avoidEdges_singleton.2 ⟨(Set.Finite.mem_toFinset hfin).1 h1, h3⟩, hck⟩
    by_cases h : ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h'))]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := c)
    (s := hfin.toFinset.filter (fun e => G.Inc e x ∧ ¬ G.Inc e v)) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simp only [hPk]
  omega

/-- The number of colours missing at `x ≠ v` equals the number of edges joining `x` to `v`. -/
theorem sum_missing_eq [G.Loopless] (hfin : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3) {v x : α} (hx : x ∈ V(G)) (hxv : x ≠ v)
    {c : β → Fin 3} (hc : G.IsDelColouring {v} c) :
    ∑ k : Fin 3, (if ¬ ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k then 1 else 0) =
      (hfin.toFinset.filter (fun e => G.Inc e x ∧ G.Inc e v)).card := by
  have h := sum_colour_avoid_eq hfin hcub hx hxv hc
  have hi : ∀ k : Fin 3, (if ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k then 1 else 0) +
      (if ¬ ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k then 1 else 0) = 1 := by
    intro k
    by_cases hk : ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k <;> simp [hk]
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  simp only [Fin.sum_univ_three] at h ⊢
  omega

/-- Summed over the three colours, the vertices of `FV \ {v}` missing a colour of `G - v` number
three: each of the three edges joining `v` to a vertex misses one colour there. -/
theorem sum_card_missing [G.Loopless] (hfin : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3) (FV : Finset α) (hFV : ∀ x, x ∈ FV ↔ x ∈ V(G))
    {v : α} (hv : v ∈ V(G)) {c : β → Fin 3} (hc : G.IsDelColouring {v} c) :
    ∑ k : Fin 3, ((FV.erase v).filter
      (fun x => ¬ ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k)).card = 3 := by
  have hEv3 : (hfin.toFinset.filter (fun e => G.Inc e v)).card = 3 := by
    have h := natCard_subtype_eq_card_finset_filter hfin.toFinset (fun e => G.Inc e v)
      (fun e h => (Set.Finite.mem_toFinset hfin).2 h.edge_mem)
    rw [← h, ← degree_eq_incidence_card]
    exact hcub v hv
  have hS : {e | G.Inc e v}.Finite := hfin.subset (fun e he => he.edge_mem)
  have hSeq : hS.toFinset = hfin.toFinset.filter (fun e => G.Inc e v) := by
    ext e
    rw [Set.Finite.mem_toFinset, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨(show G.Inc e v from h).edge_mem, show G.Inc e v from h⟩, fun h => h.2⟩
  have hsel_v : G.selectedDegree {e | G.Inc e v} v = 3 := by
    rw [selectedDegree_eq_card hS v, Finset.filter_true_of_mem
      (fun e he => (show G.Inc e v from (Set.Finite.mem_toFinset hS).1 he)), hSeq, hEv3]
  have hcardS : hS.toFinset.card = 3 := by rw [hSeq, hEv3]
  have hsum := sum_selectedDegree_of_endpoints (G := G) (S := {e | G.Inc e v})
    (fun e he => he.edge_mem) hS FV (fun e _ x hx => (hFV x).2 hx.vertex_mem)
  rw [hcardS] at hsum
  have hsplit := Finset.add_sum_erase FV (fun x => G.selectedDegree {e | G.Inc e v} x)
    ((hFV v).2 hv)
  rw [hsel_v, hsum] at hsplit
  have hmsum : ∑ x ∈ FV.erase v, G.selectedDegree {e | G.Inc e v} x = 3 := by
    omega
  have hselx : ∀ x, G.selectedDegree {e | G.Inc e v} x =
      (hfin.toFinset.filter (fun e => G.Inc e x ∧ G.Inc e v)).card := by
    intro x
    rw [selectedDegree_eq_card hS x, hSeq, Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr (fun e _ => and_comm))
  calc ∑ k : Fin 3, ((FV.erase v).filter
        (fun x => ¬ ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k)).card
      = ∑ k : Fin 3, ∑ x ∈ FV.erase v,
          (if ¬ ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.card_filter]
    _ = ∑ x ∈ FV.erase v, ∑ k : Fin 3,
          (if ¬ ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ x ∈ FV.erase v, G.selectedDegree {e | G.Inc e v} x := by
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨hxv, hxFV⟩ := Finset.mem_erase.1 hx
        rw [hselx x]
        exact sum_missing_eq hfin hcub ((hFV x).1 hxFV) hxv hc
    _ = 3 := hmsum

end Parity

section Extension

open scoped Classical

variable {α β : Type*} {G : Graph α β}

/-- **One-vertex extension.** If `G - v` is three-edge-colourable for a loopless cubic multigraph
`G` and a vertex `v`, then `G` is three-edge-colourable. The colours missing at the vertices of
`G - v` are forced by counting (`sum_card_missing`); the three edges at `v` receive them by a
fibrewise bijection. -/
theorem delColourable_of_singleton [G.Loopless] (hfin : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3) (FV : Finset α) (hFV : ∀ x, x ∈ FV ↔ x ∈ V(G))
    {v : α} (hv : v ∈ V(G)) (hG : G.DelColourable {v}) : G.DelColourable ∅ := by
  obtain ⟨c, hc⟩ := hG
  have hodd := card_missing_odd hfin hcub FV hFV hv hc
  have hsum := sum_card_missing hfin hcub FV hFV hv hc
  simp only [Fin.sum_univ_three] at hsum
  have h0 := hodd 0
  have h1 := hodd 1
  have h2 := hodd 2
  have hone : ∀ k : Fin 3, ((FV.erase v).filter
      (fun x => ¬ ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k)).card = 1 := by
    intro k
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl <;> omega
  choose g hg using fun k => Finset.card_eq_one.1 (hone k)
  have hmiss : ∀ k x, x ∈ FV.erase v →
      ((¬ ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k) ↔ x = g k) := by
    intro k x hx
    constructor
    · intro h
      have hmem : x ∈ (FV.erase v).filter
          (fun x => ¬ ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k) :=
        Finset.mem_filter.2 ⟨hx, h⟩
      rw [hg k, Finset.mem_singleton] at hmem
      exact hmem
    · intro h
      subst h
      have hmem : g k ∈ (FV.erase v).filter
          (fun x => ¬ ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k) := by
        rw [hg k]
        exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.1 hmem).2
  have hgF : ∀ k, g k ∈ FV.erase v := by
    intro k
    have hmem : g k ∈ (FV.erase v).filter
        (fun x => ¬ ∃ e, G.Inc e x ∧ e ∈ G.avoidEdges {v} ∧ c e = k) := by
      rw [hg k]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.1 hmem).1
  -- the edges at `v`, and the other end of each
  set Sv : Finset β := hfin.toFinset.filter (fun e => G.Inc e v) with hSv
  have hSv_mem : ∀ e, e ∈ Sv ↔ G.Inc e v := by
    intro e
    rw [hSv, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.edge_mem, h⟩⟩
  let xe : β → α := fun e => if h : G.Inc e v then Classical.choose (show ∃ y, G.IsLink e v y from h) else v
  have hxe : ∀ e, G.Inc e v → G.IsLink e v (xe e) := by
    intro e h
    simp only [xe, dite_eq_left h]
    exact Classical.choose_spec (show ∃ y, G.IsLink e v y from h)
  have hxe_ne : ∀ e, G.Inc e v → xe e ≠ v := by
    intro e h heq
    have := hxe e h
    rw [heq] at this
    exact G.not_isLoopAt e v this
  have hxe_F : ∀ e, G.Inc e v → xe e ∈ FV.erase v := fun e h =>
    Finset.mem_erase.2 ⟨hxe_ne e h, (hFV _).2 (hxe e h).inc_right.vertex_mem⟩
  have hxe_unique : ∀ e y, G.Inc e v → G.Inc e y → y ≠ v → y = xe e := by
    intro e y h1 h2 hyv
    rcases h2.eq_or_eq_of_isLink (hxe e h1) with h | h
    · exact absurd h hyv
    · exact h
  -- fibre cardinalities over the colour classes
  have hcard : ∀ y, Nat.card {e : ↥Sv // xe e.1 = y} = Nat.card {k : Fin 3 // g k = y} := by
    intro y
    by_cases hy : y ∈ FV.erase v
    · have hyv : y ≠ v := (Finset.mem_erase.1 hy).1
      have hyV : y ∈ V(G) := (hFV y).1 (Finset.mem_erase.1 hy).2
      have hL : Nat.card {e : ↥Sv // xe e.1 = y} = (hfin.toFinset.filter
          (fun e => G.Inc e y ∧ G.Inc e v)).card := by
        rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun e => e ∈ Sv)
          (fun e => xe e = y))]
        rw [natCard_subtype_eq_card_finset_filter Sv (fun x => x ∈ Sv ∧ xe x = y)
          (fun x h => h.1)]
        congr 1
        ext e
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hSv_mem]
        constructor
        · rintro ⟨hiv, _, h2⟩
          have hl := hxe e hiv
          rw [h2] at hl
          exact ⟨hiv.edge_mem, hl.inc_right, hiv⟩
        · rintro ⟨_, hiy, hiv⟩
          exact ⟨hiv, hiv, (hxe_unique e y hiv hiy hyv).symm⟩
      have hR : Nat.card {k : Fin 3 // g k = y} = ∑ k : Fin 3,
          (if ¬ ∃ e, G.Inc e y ∧ e ∈ G.avoidEdges {v} ∧ c e = k then 1 else 0) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : ¬ ∃ e, G.Inc e y ∧ e ∈ G.avoidEdges {v} ∧ c e = k
        · rw [ite_eq_left h, ite_eq_left ((hmiss k y hy).1 h).symm]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hmiss k y hy).2 h'.symm))]
      rw [hL, hR, sum_missing_eq hfin hcub hyV hyv hc]
    · have e1 : IsEmpty {e : ↥Sv // xe e.1 = y} := ⟨fun e => by
        have h := hxe_F e.1.1 ((hSv_mem e.1.1).1 e.1.2)
        rw [e.2] at h
        exact hy h⟩
      have e2 : IsEmpty {k : Fin 3 // g k = y} := ⟨fun k => by
        have h := hgF k.1
        rw [k.2] at h
        exact hy h⟩
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  have hequiv : ∀ y, {e : ↥Sv // xe e.1 = y} ≃ {k : Fin 3 // g k = y} :=
    fun y => (Finite.card_eq.1 (hcard y)).some
  let ψ : ↥Sv ≃ Fin 3 := Equiv.ofFiberEquiv (f := fun e : ↥Sv => xe e.1) (g := g) hequiv
  have hψ : ∀ e : ↥Sv, g (ψ e) = xe e.1 := fun e => Equiv.ofFiberEquiv_map hequiv e
  refine ⟨fun e => if h : G.Inc e v then ψ ⟨e, (hSv_mem e).2 h⟩ else c e, ?_⟩
  intro x hx _
  refine ⟨fun e _ => G.not_isLoopAt e x, ?_⟩
  intro e he f hf hie hif hcef
  have hfe := mem_avoidEdges_empty.1 hf
  by_cases hev : G.Inc e v <;> by_cases hfv : G.Inc f v
  · simp only [dite_eq_left hev, dite_eq_left hfv] at hcef
    exact congrArg Subtype.val (ψ.injective hcef)
  · exfalso
    have hxv : x ≠ v := fun h => hfv (h ▸ hif)
    have hxF : x ∈ FV.erase v := Finset.mem_erase.2 ⟨hxv, (hFV x).2 hx⟩
    have hxe' : x = xe e := hxe_unique e x hev hie hxv
    simp only [dite_eq_left hev, dite_eq_right hfv] at hcef
    have hgk : g (c f) = x := by
      rw [← hcef, hψ]
      exact hxe'.symm
    exact (hmiss (c f) x hxF).2 hgk.symm ⟨f, hif, mem_avoidEdges_singleton.2 ⟨hfe, hfv⟩, rfl⟩
  · exfalso
    have hxv : x ≠ v := fun h => hev (h ▸ hie)
    have hxF : x ∈ FV.erase v := Finset.mem_erase.2 ⟨hxv, (hFV x).2 hx⟩
    have hxf' : x = xe f := hxe_unique f x hfv hif hxv
    simp only [dite_eq_right hev, dite_eq_left hfv] at hcef
    have hgk : g (c e) = x := by
      rw [hcef, hψ]
      exact hxf'.symm
    exact (hmiss (c e) x hxF).2 hgk.symm ⟨e, hie, mem_avoidEdges_singleton.2 ⟨mem_avoidEdges_empty.1 he, hev⟩, rfl⟩
  · have hxv : x ≠ v := fun h => hev (h ▸ hie)
    simp only [dite_eq_right hev, dite_eq_right hfv] at hcef
    exact (hc x hx (by simpa using hxv)).2 e (mem_avoidEdges_singleton.2 ⟨mem_avoidEdges_empty.1 he, hev⟩)
      f (mem_avoidEdges_singleton.2 ⟨hfe, hfv⟩) hie hif hcef

end Extension

end Graph
