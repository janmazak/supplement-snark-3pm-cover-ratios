module

public import Cubic.EdgeConnectivity

@[expose] public section

/-! Cubic shore counting and equality of connectivity thresholds up to three.

The forest edge bound uses Mathlib's extension of a forest to a spanning tree. -/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Counting the endpoints of an edge `e` in `X` gives two if `e` is internal to `X`, one if
`e` is a boundary edge of `X`, and zero otherwise. -/
lemma edge_endpoints_in_set (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (he : e ∈ G.edgeFinset) (X : Finset V) :
    (∑ v ∈ X, (if v ∈ e then 1 else 0)) =
      (if e ∈ internalEdges G X then 2 else if e ∈ edgeBoundary G X then 1 else 0) := by
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | h x y =>
    have hxy : x ≠ y := by
      intro h_eq
      subst h_eq
      exact he.ne rfl
    have h_filt : (X.filter (fun v => v ∈ s(x, y))) = ({x, y} : Finset V) ∩ X := by
      ext v
      simp only [mem_filter, mem_inter, mem_insert, mem_singleton, Sym2.mem_iff]
      tauto
    have h_sum_boole : (∑ v ∈ X, (if v ∈ s(x, y) then 1 else 0)) = (({x, y} : Finset V) ∩ X).card := by
      rw [← Finset.card_filter (fun v => v ∈ s(x, y)) X, h_filt]
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    · -- both in X: internal
      have h_int : s(x, y) ∈ internalEdges G X := by
        simp only [internalEdges, mem_filter, SimpleGraph.mem_edgeFinset, he, true_and]
        intro u hu
        simp only [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl <;> assumption
      have h_card : (({x, y} : Finset V) ∩ X) = {x, y} := by
        ext v
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hx⟩
          · exact ⟨Or.inr rfl, hy⟩
      rw [ite_eq_left h_int, h_sum_boole, h_card, card_pair hxy]
    · -- x in X, y not in X: edgeBoundary
      have h_not_int : s(x, y) ∉ internalEdges G X := by
        intro h
        simp only [internalEdges, mem_filter] at h
        have := h.2 y (by simp)
        exact hy this
      have h_bnd : s(x, y) ∈ edgeBoundary G X := by
        simp only [edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset, he, true_and]
        exact ⟨x, hx, y, hy, rfl⟩
      have h_card : (({x, y} : Finset V) ∩ X) = {x} := by
        ext v
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hvX⟩
          · exact rfl
          · contradiction
        · rintro rfl
          exact ⟨Or.inl rfl, hx⟩
      rw [ite_eq_right h_not_int, ite_eq_left h_bnd, h_sum_boole, h_card, card_singleton]
    · -- x not in X, y in X: edgeBoundary
      have h_not_int : s(x, y) ∉ internalEdges G X := by
        intro h
        simp only [internalEdges, mem_filter] at h
        have := h.2 x (by simp)
        exact hx this
      have h_bnd : s(x, y) ∈ edgeBoundary G X := by
        simp only [edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset, he, true_and]
        exact ⟨y, hy, x, hx, by rw [Sym2.eq_swap]⟩
      have h_card : (({x, y} : Finset V) ∩ X) = {y} := by
        ext v
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hvX⟩
          · contradiction
          · exact rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hy⟩
      rw [ite_eq_right h_not_int, ite_eq_left h_bnd, h_sum_boole, h_card, card_singleton]
    · -- neither in X
      have h_not_int : s(x, y) ∉ internalEdges G X := by
        intro h
        simp only [internalEdges, mem_filter] at h
        have := h.2 x (by simp)
        exact hx this
      have h_not_bnd : s(x, y) ∉ edgeBoundary G X := by
        intro h
        simp only [edgeBoundary, mem_filter] at h
        rcases h.2 with ⟨u, hu, w, hw, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx hu
        · exact hy hu
      have h_card : (({x, y} : Finset V) ∩ X) = ∅ := by
        ext v
        simp only [mem_inter, mem_insert, mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hv⟩ <;> contradiction
      rw [ite_eq_right h_not_int, ite_eq_right h_not_bnd, h_sum_boole, h_card, card_empty]

/-- Internal and boundary edges of a shore are disjoint. -/
lemma disjoint_internal_boundary (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Disjoint (internalEdges G X) (edgeBoundary G X) := by
  classical
  rw [Finset.disjoint_left]
  intro e he_int he_bnd
  simp only [internalEdges, mem_filter] at he_int
  simp only [edgeBoundary, mem_filter] at he_bnd
  rcases he_bnd.2 with ⟨u, hu, w, hw, rfl⟩
  have hw_in := he_int.2 w (by simp)
  exact hw hw_in

/-- Counting edge ends in a shore of a cubic graph: `3|X| = 2 e(X) + |∂X|`. -/
lemma cubic_degree_sum (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (X : Finset V) :
    3 * X.card = 2 * (internalEdges G X).card + (edgeBoundary G X).card := by
  classical
  have h_sum : ∑ v ∈ X, (G.edgeFinset.filter (fun e => v ∈ e)).card = 3 * X.card := by
    have h_each : ∀ v ∈ X, (G.edgeFinset.filter (fun e => v ∈ e)).card = 3 := by
      intro v hv
      change (incident G v).card = 3
      rw [incident_card_eq_degree G v]
      exact hC v
    rw [Finset.sum_congr rfl h_each, Finset.sum_const, smul_eq_mul, mul_comm]
  have h_rew : (∑ v ∈ X, (G.edgeFinset.filter (fun e => v ∈ e)).card) =
      ∑ v ∈ X, ∑ e ∈ G.edgeFinset, (if v ∈ e then 1 else 0) := by
    exact Finset.sum_congr rfl (fun v _ => Finset.card_filter (fun e => v ∈ e) G.edgeFinset)
  have h_comm : (∑ v ∈ X, ∑ e ∈ G.edgeFinset, (if v ∈ e then 1 else 0)) =
      ∑ e ∈ G.edgeFinset, ∑ v ∈ X, (if v ∈ e then 1 else 0) := Finset.sum_comm
  have h_each_edge : ∀ e ∈ G.edgeFinset, (∑ v ∈ X, (if v ∈ e then 1 else 0)) =
      (if e ∈ internalEdges G X then 2 else if e ∈ edgeBoundary G X then 1 else 0) := by
    intro e he
    exact edge_endpoints_in_set G e he X
  have h_eq : 3 * X.card = ∑ e ∈ G.edgeFinset,
      (if e ∈ internalEdges G X then 2 else if e ∈ edgeBoundary G X then 1 else 0) := by
    rw [← h_sum, h_rew, h_comm]
    exact Finset.sum_congr rfl h_each_edge
  have h_split : (∑ e ∈ G.edgeFinset, (if e ∈ internalEdges G X then 2 else if e ∈ edgeBoundary G X then 1 else 0)) =
      2 * (internalEdges G X).card + (edgeBoundary G X).card := by
    have h_disj := disjoint_internal_boundary G X
    have h_sum1 : ∑ e ∈ G.edgeFinset, (if e ∈ internalEdges G X then 2 else if e ∈ edgeBoundary G X then 1 else 0) =
        (∑ e ∈ internalEdges G X, 2) + (∑ e ∈ edgeBoundary G X, 1) +
        (∑ e ∈ G.edgeFinset \ (internalEdges G X ∪ edgeBoundary G X), 0) := by
      have h_part : G.edgeFinset = (internalEdges G X) ∪ (edgeBoundary G X) ∪
          (G.edgeFinset \ (internalEdges G X ∪ edgeBoundary G X)) := by
        ext e
        simp only [mem_union, mem_sdiff]
        constructor
        · intro he; by_cases h : e ∈ internalEdges G X; exact Or.inl (Or.inl h); by_cases h' : e ∈ edgeBoundary G X; exact Or.inl (Or.inr h'); exact Or.inr ⟨he, not_or.mpr ⟨h, h'⟩⟩
        · rintro ((he | he) | ⟨he, _⟩)
          · exact (mem_filter.mp he).1
          · exact (mem_filter.mp he).1
          · exact he
      nth_rw 1 [h_part]
      rw [Finset.sum_union, Finset.sum_union]
      · congr 1
        · congr 1
          · apply Finset.sum_congr rfl
            intro e he
            rw [ite_eq_left he]
          · apply Finset.sum_congr rfl
            intro e he
            have h_not_int : e ∉ internalEdges G X := fun h =>
              (Finset.disjoint_left.mp h_disj) h he
            rw [ite_eq_right h_not_int, ite_eq_left he]
        · apply Finset.sum_congr rfl
          intro e he
          simp only [mem_sdiff, mem_union, not_or] at he
          rw [ite_eq_right he.2.1, ite_eq_right he.2.2]
      · rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.disjoint_left.mp h_disj) he1 he2
      · rw [Finset.disjoint_left]
        intro e he1 he2
        have he2_not : e ∉ internalEdges G X ∪ edgeBoundary G X := (mem_sdiff.mp he2).2
        rw [mem_union, not_or] at he2_not
        rw [mem_union] at he1
        rcases he1 with he1 | he1
        · exact he2_not.1 he1
        · exact he2_not.2 he1
    rw [h_sum1, Finset.sum_const, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
      smul_eq_mul, mul_one, mul_comm]
  rw [h_eq, h_split]

/-- Internal edges of `X` are the edges of the induced subgraph on `X`. -/
lemma internalEdges_card_eq_induce_edgeFinset_card (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ X)).card = (G.induce (X : Set V)).edgeFinset.card := by
  classical
  let W := {x : V // x ∈ X}
  let H := G.induce (X : Set V)
  let g : Sym2 W → Sym2 V := Sym2.map Subtype.val
  have h_inj : Function.Injective g := Sym2.map.injective Subtype.val_injective
  have h_bij : (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ X)) = H.edgeFinset.image g := by
    ext e
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_image]
    induction e using Sym2.ind with
    | _ x y =>
      simp only [g, SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨hadj, hx, hy⟩
        exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hadj, rfl⟩
      · rintro ⟨eH, heH, heq⟩
        induction eH using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨heH, a.2, b.2⟩
          · exact ⟨heH.symm, b.2, a.2⟩
  rw [h_bij, Finset.card_image_of_injective _ h_inj]


/-- A finite acyclic graph on a nonempty vertex type has fewer edges than vertices. -/
theorem card_edgeFinset_lt_card_of_isAcyclic
    {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.IsAcyclic) :
    H.edgeFinset.card < Fintype.card W := by
  classical
  obtain ⟨T, hHT, _, hT⟩ :=
    (connected_top (V := W)).exists_isTree_le_of_le_of_isAcyclic le_top hH
  have hle := Finset.card_le_card (edgeFinset_mono hHT)
  have hcard := hT.card_edgeFinset
  omega

/-- A nonempty forest shore of a cubic graph has at least three boundary edges. -/
theorem card_edgeBoundary_ge_of_isAcyclic_of_cubic
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsCubic G)
    (X : Finset V) (hX : X.Nonempty) (hforest : (G.induce (X : Set V)).IsAcyclic) :
    X.card + 2 ≤ (edgeBoundary G X).card := by
  classical
  let : Nonempty (X : Set V) := ⟨⟨hX.choose, hX.choose_spec⟩⟩
  have hlt := card_edgeFinset_lt_card_of_isAcyclic (G.induce (X : Set V)) hforest
  have hcard : Fintype.card (X : Set V) = X.card := Fintype.card_coe X
  rw [hcard, ← internalEdges_card_eq_induce_edgeFinset_card G X] at hlt
  have hsum := cubic_degree_sum G hG X
  change (internalEdges G X).card < X.card at hlt
  omega

/-- For thresholds up to three, edge-boundary bounds and cyclic bounds agree in cubic graphs. -/
theorem edgeBoundaryAtLeast_iff_cyclicallyAtLeast_of_le_three
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsCubic G)
    (k : ℕ) (hk : k ≤ 3) :
    EdgeBoundaryAtLeast G k ↔ CyclicallyAtLeast G k := by
  classical
  constructor
  · intro h X hX
    exact h X hX.1 hX.2.1
  · intro h X hX hXc
    by_contra! hsmall
    have cyclic (Y : Finset V) (hY : Y.Nonempty)
        (hboundary : (edgeBoundary G Y).card < k) : cyclicShore G Y := by
      intro hforest
      have hbound := card_edgeBoundary_ge_of_isAcyclic_of_cubic G hG Y hY hforest
      have hpos := Finset.card_pos.mpr hY
      omega
    have hcX := cyclic X hX hsmall
    have hcXc := cyclic (univ \ X) hXc (by simpa [edgeBoundary_compl] using hsmall)
    exact (Nat.not_lt_of_ge (h X ⟨hX, hXc, hcX, hcXc⟩)) hsmall

/-- Up to threshold three, ordinary and cyclic edge connectivity agree in cubic graphs. -/
theorem isEdgeConnected_iff_cyclicallyAtLeast_of_le_three
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsCubic G)
    (k : ℕ) (hk : k ≤ 3) :
    G.IsEdgeConnected k ↔ CyclicallyAtLeast G k := by
  rw [← edgeBoundaryAtLeast_iff_isEdgeConnected]
  exact edgeBoundaryAtLeast_iff_cyclicallyAtLeast_of_le_three G hG k hk

/-- A witnessed cyclic edge-connectivity value at most three is also the
ordinary edge-connectivity value: connectivity holds at k and fails at k+1.
The witness avoids a convention for graphs admitting no cyclic cut. -/
theorem CyclicallyExactly.isEdgeConnected_exact_of_le_three
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsCubic G)
    {k : ℕ} (hk : k ≤ 3) (h : CyclicallyExactly G k) :
    G.IsEdgeConnected k ∧ ¬ G.IsEdgeConnected (k + 1) := by
  refine ⟨(isEdgeConnected_iff_cyclicallyAtLeast_of_le_three G hG k hk).2 h.1, ?_⟩
  intro he
  obtain ⟨X, hX, hcard⟩ := h.2
  have hbound := (edgeBoundaryAtLeast_iff_isEdgeConnected G (k + 1)).2 he X hX.1 hX.2.1
  omega

/-- Boundary edges incident with a vertex in a set correspond to its neighbors
outside that set. -/
lemma incident_boundary_card_eq_neighbors_outside
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V)
    (hv : v ∈ X) :
    ((edgeBoundary G X).filter (fun e => v ∈ e)).card =
      (G.neighborFinset v \ X).card := by
  classical
  let f : V → Sym2 V := fun w => s(v, w)
  let N := G.neighborFinset v \ X
  have hinj : Set.InjOn f (↑N : Set V) := by
    intro a ha b hb hab
    have h := Sym2.eq_iff.mp hab
    rcases h with ⟨_, hEq⟩ | ⟨hEq, hEq'⟩
    · exact hEq
    · have haAdj : G.Adj v a := (SimpleGraph.mem_neighborFinset G v a).mp
        (Finset.mem_sdiff.mp ha).1
      exact (G.ne_of_adj haAdj hEq'.symm).elim
  have hset : (edgeBoundary G X).filter (fun e => v ∈ e) = N.image f := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp [edgeBoundary, f, N, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_neighborFinset,
        Sym2.mem_iff]
      constructor
      · rintro ⟨⟨hadj, ⟨u, huX, w, hwout, heq⟩⟩, hvab⟩
        rcases hvab with hva | hvb
        · subst a
          rcases heq with ⟨hua, hwb⟩ | ⟨hwa, hub⟩
          · subst u
            subst w
            exact ⟨b, ⟨hadj, hwout⟩, Or.inl ⟨rfl, rfl⟩⟩
          · subst w
            exact False.elim (hwout hv)
        · subst b
          rcases heq with ⟨hua, hwa⟩ | ⟨hwa, hua⟩
          · subst u
            subst w
            exact False.elim (hwout hv)
          · subst u
            subst w
            exact ⟨a, ⟨(G.adj_comm a v).mp hadj, hwout⟩, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨w, ⟨hadj, hwout⟩, hp⟩
        rcases hp with ⟨hva, hwb⟩ | ⟨hvb, hwa⟩
        · subst a
          subst b
          exact ⟨⟨hadj, v, hv, w, hwout, Or.inl ⟨rfl, rfl⟩⟩,
            Or.inl rfl⟩
        · subst b
          subst a
          exact ⟨⟨(G.adj_comm v w).mp hadj, v, hv, w, hwout, Or.inr ⟨rfl, rfl⟩⟩,
            Or.inr rfl⟩
  rw [hset, Finset.card_image_of_injOn hinj]

/-- Incident boundary edges and neighbors retained in a set partition all
neighbors of a vertex in that set. -/
lemma boundary_incident_add_internal_neighbors
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V)
    (hv : v ∈ X) :
    let d := ((edgeBoundary G X).filter (fun e => v ∈ e)).card
    d + (G.neighborFinset v ∩ X).card = G.degree v := by
  rw [incident_boundary_card_eq_neighbors_outside G X v hv]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_sdiff_add_card_inter (G.neighborFinset v) X

private theorem boundary_edge_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (X : Finset V) {a b : V} (hab : G.Adj a b) :
    s(a, b) ∈ edgeBoundary G X ↔ (a ∈ X ∧ b ∉ X) ∨ (b ∈ X ∧ a ∉ X) := by
  simp only [edgeBoundary, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨_, ⟨u, hu, w, hw, heq⟩⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hw⟩
    · exact Or.inr ⟨hu, hw⟩
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨hab, ⟨a, ha, b, hb, rfl⟩⟩
    · exact ⟨hab, ⟨b, hb, a, ha, Sym2.eq_swap⟩⟩

private theorem boundary_erase_toggle
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V)
    (hv : v ∈ X) :
    edgeBoundary G (X.erase v) =
      (edgeBoundary G X \ incident G v) ∪ (incident G v \ edgeBoundary G X) := by
  classical
  let A := edgeBoundary G X
  let I := incident G v
  ext e
  obtain ⟨a, b, rfl⟩ := sym2_exists e
  by_cases he : s(a, b) ∈ G.edgeFinset
  · have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
    have hne : a ≠ b := hab.ne
    have hOld := boundary_edge_iff (G := G) X hab
    have hNew := boundary_edge_iff (G := G) (X.erase v) hab
    simp only [Finset.mem_union, Finset.mem_sdiff, incident,
      Finset.mem_filter, he, true_and]
    by_cases hav : a = v
    · subst a
      have hbv : b ≠ v := by intro h; exact hne h.symm
      rw [hNew, hOld]
      simp [hv, hbv, Finset.mem_erase, Sym2.mem_iff]
    · by_cases hbv : b = v
      · subst b
        have hav' : a ≠ v := hav
        rw [hNew, hOld]
        simp [hv, hav', Finset.mem_erase, Sym2.mem_iff]
      · rw [hNew, hOld]
        have hva : v ≠ a := Ne.symm hav
        have hvb : v ≠ b := Ne.symm hbv
        simp [hav, hbv, hva, hvb, Finset.mem_erase, Sym2.mem_iff]
  · simp [edgeBoundary, incident, he]

/-- Deleting a vertex from a vertex set toggles the boundary status of exactly
its incident edges; this identity counts the resulting boundary. -/
theorem edgeBoundary_erase_count
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V)
    (hv : v ∈ X) :
    (edgeBoundary G (X.erase v)).card +
        2 * ((edgeBoundary G X).filter (fun e => v ∈ e)).card =
      (edgeBoundary G X).card + G.degree v := by
  classical
  let A := edgeBoundary G X
  let I := incident G v
  have htoggle := boundary_erase_toggle G X v hv
  have hdisj : Disjoint (A \ I) (I \ A) := by
    apply Finset.disjoint_left.mpr
    intro e heA heI
    exact (Finset.mem_sdiff.mp heA).2 (Finset.mem_sdiff.mp heI).1
  have hcard : (edgeBoundary G (X.erase v)).card = (A \ I).card + (I \ A).card := by
    rw [htoggle, Finset.card_union_of_disjoint hdisj]
  have hA := Finset.card_sdiff_add_card_inter A I
  have hI := Finset.card_sdiff_add_card_inter I A
  have hset : A ∩ I = A.filter (fun e => v ∈ e) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_filter, A, I, incident, edgeBoundary]
    constructor
    · rintro ⟨ha, hedge, hv⟩
      exact ⟨ha, hv⟩
    · rintro ⟨ha, hv⟩
      exact ⟨ha, ha.1, hv⟩
  have hinter : (A ∩ I).card = (A.filter (fun e => v ∈ e)).card :=
    congrArg Finset.card hset
  have hinter' : (I ∩ A).card = (A.filter (fun e => v ∈ e)).card := by
    rw [Finset.inter_comm, hinter]
  have hdegree : I.card = G.degree v := incident_card_eq_degree G v
  have hA' : (A \ I).card + (A.filter (fun e => v ∈ e)).card =
      (edgeBoundary G X).card := by
    calc
      _ = (A \ I).card + (A ∩ I).card := by rw [← hinter]
      _ = A.card := hA
      _ = (edgeBoundary G X).card := by rfl
  have hI' : (I \ A).card + (A.filter (fun e => v ∈ e)).card =
      G.degree v := by
    calc
      _ = (I \ A).card + (I ∩ A).card := by rw [← hinter']
      _ = I.card := hI
      _ = G.degree v := hdegree
  simp only [A] at hA' hI'
  rw [hcard]
  simp only [A]
  omega

end SimpleGraph
