module

public import Cubic.Multigraph.Multipole
public import Cubic.Multigraph.Simple
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

/-!
# Degrees in Mathlib multigraphs

Degree counts ends, so a loop contributes two.  `selectedDegree` applies the same
convention to a selected set of edge names.  The definitions use `Nat.card` so
they do not require a finiteness instance on the ambient edge type. Each
infinite incidence subtype has `Nat.card` zero. These natural-valued degrees
therefore count incidences only when the relevant incidence sets are finite;
regularity and selected-degree state interfaces require finite actual edges.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- The natural-valued degree of `x`, counting each of the two ends of a loop.
An infinite incidence subtype contributes zero by the `Nat.card` convention. -/
noncomputable def degree (x : α) : ℕ :=
  Nat.card {e : β // G.Inc e x} + Nat.card {e : β // G.IsLoopAt e x}

/-- The natural-valued degree at `x` contributed by edges whose names lie in `S`.
An infinite selected incidence subtype contributes zero. -/
noncomputable def selectedDegree (S : Set β) (x : α) : ℕ :=
  Nat.card {e : β // G.Inc e x ∧ e ∈ S} +
    Nat.card {e : β // G.IsLoopAt e x ∧ e ∈ S}

private def inc_edgeSet_equiv (x : α) :
    {e : β // G.Inc e x ∧ e ∈ E(G)} ≃ {e : β // G.Inc e x} where
  toFun e := ⟨e.1, e.2.1⟩
  invFun e := ⟨e.1, e.2, e.2.edge_mem⟩
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

private def loop_edgeSet_equiv (x : α) :
    {e : β // G.IsLoopAt e x ∧ e ∈ E(G)} ≃ {e : β // G.IsLoopAt e x} where
  toFun e := ⟨e.1, e.2.1⟩
  invFun e := ⟨e.1, e.2, e.2.edge_mem⟩
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

/-- Selecting every ambient edge name recovers the degree. -/
@[simp] theorem selectedDegree_univ (x : α) :
    G.selectedDegree Set.univ x = G.degree x := by
  unfold selectedDegree degree
  let incEquiv : {e : β // G.Inc e x ∧ e ∈ Set.univ} ≃ {e : β // G.Inc e x} :=
    { toFun := fun e => ⟨e.1, e.2.1⟩
      invFun := fun e => ⟨e.1, e.2, Set.mem_univ _⟩
      left_inv := by intro e; cases e; rfl
      right_inv := by intro e; cases e; rfl }
  let loopEquiv : {e : β // G.IsLoopAt e x ∧ e ∈ Set.univ} ≃
      {e : β // G.IsLoopAt e x} :=
    { toFun := fun e => ⟨e.1, e.2.1⟩
      invFun := fun e => ⟨e.1, e.2, Set.mem_univ _⟩
      left_inv := by intro e; cases e; rfl
      right_inv := by intro e; cases e; rfl }
  rw [Nat.card_congr incEquiv, Nat.card_congr loopEquiv]

/-- An edge is incident to exactly the vertices named by its two ends. -/
theorem inc_iff_of_isLink {e : β} {a b x : α} (h : G.IsLink e a b) :
    G.Inc e x ↔ x = a ∨ x = b := by
  constructor
  · intro hx
    exact hx.eq_or_eq_of_isLink h
  · rintro (rfl | rfl)
    · exact h.inc_left
    · exact h.inc_right

/-- An edge is a loop at a vertex when both ends name that vertex. -/
theorem isLoopAt_iff_of_isLink {e : β} {a b x : α} (h : G.IsLink e a b) :
    G.IsLoopAt e x ↔ x = a ∧ x = b := by
  constructor
  · intro hx
    rcases hx.eq_and_eq_or_eq_and_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    have hab : b = a := h2.symm.trans h1
    unfold IsLoopAt
    rw [h1]
    rw [hab] at h
    exact h

/-- A selected loop contributes two to selected degree. -/
theorem selectedDegree_singleton_loop {e : β} {x : α}
    (he : G.IsLoopAt e x) : G.selectedDegree {e} x = 2 := by
  classical
  let I := {f : β // G.Inc f x ∧ f ∈ ({e} : Set β)}
  let L := {f : β // G.IsLoopAt f x ∧ f ∈ ({e} : Set β)}
  have hi : Nat.card I = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨e, ⟨⟨x, he⟩, Set.mem_singleton _⟩⟩, ?_⟩
    intro f
    apply Subtype.ext
    exact Set.mem_singleton_iff.mp f.2.2
  have hl : Nat.card L = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨e, ⟨he, Set.mem_singleton _⟩⟩, ?_⟩
    intro f
    apply Subtype.ext
    exact Set.mem_singleton_iff.mp f.2.2
  change Nat.card I + Nat.card L = 2
  rw [hi, hl]

/-- Two distinct parallel edge names both contribute to selected degree. -/
theorem selectedDegree_two_parallel_edges {e f : β} {x : α}
    (hne : e ≠ f) (he : G.Inc e x) (hf : G.Inc f x)
    (hloopE : ¬ G.IsLoopAt e x) (hloopF : ¬ G.IsLoopAt f x) :
    G.selectedDegree {e, f} x = 2 := by
  classical
  let I := {g : β // G.Inc g x ∧ g ∈ ({e, f} : Set β)}
  let L := {g : β // G.IsLoopAt g x ∧ g ∈ ({e, f} : Set β)}
  let pairEquiv : I ≃ Bool := {
    toFun g := decide (g.1 = e)
    invFun b := if b then ⟨e, he, by simp⟩ else ⟨f, hf, by simp⟩
    left_inv := by
      intro g
      apply Subtype.ext
      have hmem : g.1 = e ∨ g.1 = f := by simpa using g.2.2
      rcases hmem with hg | hg
      · simp [hg]
      · have hfe : f ≠ e := Ne.symm hne
        simp [hg, hfe]
    right_inv := by
      intro b
      have hfe : f ≠ e := Ne.symm hne
      cases b
      · change decide (f = e) = false
        exact decide_eq_false_iff_not.mpr hfe
      · simp }
  have hloop : IsEmpty L := ⟨by
    intro g
    have hmem : g.1 = e ∨ g.1 = f := by simpa using g.2.2
    rcases hmem with hg | hg
    · exact hloopE (hg ▸ g.2.1)
    · exact hloopF (hg ▸ g.2.1)⟩
  change Nat.card I + Nat.card L = 2
  rw [Nat.card_congr pairEquiv]
  simp [Nat.card_of_isEmpty]

/-- Selecting all graph edges recovers the degree. -/
theorem selectedDegree_edgeSet (x : α) :
    G.selectedDegree E(G) x = G.degree x := by
  unfold selectedDegree degree
  rw [Nat.card_congr (inc_edgeSet_equiv G x),
    Nat.card_congr (loop_edgeSet_equiv G x)]

/-- If the incidences at `x` are indexed by `ι`, selected degree is the number of selected
incidence slots. Parallel edges remain distinct slots. A loopless hypothesis at `x` ensures each
incident edge contributes exactly one slot. -/
theorem selectedDegree_eq_card_incidenceSlots {ι : Type*} (S : Set β) (x : α)
    (hnl : ∀ e, ¬ G.IsLoopAt e x)
    (incidenceSlots : ι ≃ {e : β // G.Inc e x}) :
    G.selectedDegree S x = Nat.card {i : ι // (incidenceSlots i).1 ∈ S} := by
  let selectedSlotEquiv : {i : ι // (incidenceSlots i).1 ∈ S} ≃
      {e : β // G.Inc e x ∧ e ∈ S} := {
    toFun := fun i => ⟨(incidenceSlots i.1).1, (incidenceSlots i.1).2, i.2⟩
    invFun := fun e => ⟨incidenceSlots.symm ⟨e.1, e.2.1⟩, by simpa using e.2.2⟩
    left_inv := by
      intro i
      apply Subtype.ext
      exact incidenceSlots.symm_apply_apply i.1
    right_inv := by
      intro e
      apply Subtype.ext
      change (incidenceSlots (incidenceSlots.symm ⟨e.1, e.2.1⟩)).1 = e.1
      exact congrArg Subtype.val (incidenceSlots.apply_symm_apply ⟨e.1, e.2.1⟩)
  }
  have hloops : IsEmpty {e : β // G.IsLoopAt e x ∧ e ∈ S} :=
    ⟨fun e => hnl e.1 e.2.1⟩
  unfold selectedDegree
  rw [← Nat.card_congr selectedSlotEquiv,
    @Nat.card_of_isEmpty _ hloops, Nat.add_zero]

/-- A loopless vertex of degree three has an incident edge other than two given distinct incident
edges. -/
theorem exists_third_inc_of_degree_eq_three {x : α}
    (hdeg : G.degree x = 3)
    (hloop : ∀ e : β, ¬ G.IsLoopAt e x) {e f : β} (he : G.Inc e x) (hf : G.Inc f x)
    (hef : e ≠ f) : ∃ w : β, G.Inc w x ∧ w ≠ e ∧ w ≠ f := by
  have hloopCard : Nat.card {g : β // G.IsLoopAt g x} = 0 := by
    have hEmpty : IsEmpty {g : β // G.IsLoopAt g x} := ⟨fun g => hloop g.1 g.2⟩
    exact @Nat.card_of_isEmpty _ hEmpty
  have hcard : Set.ncard {g : β | G.Inc g x} = 3 := by
    have h := hdeg
    unfold Graph.degree at h
    rw [hloopCard, Nat.add_zero] at h
    rw [← Nat.card_coe_set_eq]
    exact h
  obtain ⟨p, q, s, hpq, hps, hqs, hset⟩ := Set.ncard_eq_three.mp hcard
  have hmem : ∀ g, G.Inc g x ↔ g = p ∨ g = q ∨ g = s := by
    intro g
    have hg : g ∈ {g : β | G.Inc g x} ↔ g ∈ ({p, q, s} : Set β) := by
      rw [hset]
    simpa only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using hg
  rcases (hmem e).mp he with hep | heq | hes
  · subst e
    rcases (hmem f).mp hf with hfp | hfq | hfs
    · subst f
      exact (hef rfl).elim
    · subst f
      exact ⟨s, (hmem s).2 (Or.inr (Or.inr rfl)), (Ne.symm hps), (Ne.symm hqs)⟩
    · subst f
      exact ⟨q, (hmem q).2 (Or.inr (Or.inl rfl)), (Ne.symm hpq), hqs⟩
  · subst e
    rcases (hmem f).mp hf with hfp | hfq | hfs
    · subst f
      exact ⟨s, (hmem s).2 (Or.inr (Or.inr rfl)), (Ne.symm hqs), (Ne.symm hps)⟩
    · subst f
      exact (hef rfl).elim
    · subst f
      exact ⟨p, (hmem p).2 (Or.inl rfl), hpq, hps⟩
  · subst e
    rcases (hmem f).mp hf with hfp | hfq | hfs
    · subst f
      exact ⟨q, (hmem q).2 (Or.inr (Or.inl rfl)), hqs, (Ne.symm hpq)⟩
    · subst f
      exact ⟨p, (hmem p).2 (Or.inl rfl), hps, hpq⟩
    · subst f
      exact (hef rfl).elim

private def inc_restrict_equiv (S : Set β) (x : α) :
    {e : β // (G.restrict S).Inc e x} ≃ {e : β // G.Inc e x ∧ e ∈ S} where
  toFun e := ⟨e.1, (Graph.restrict_inc).mp e.2 |>.1, (Graph.restrict_inc).mp e.2 |>.2⟩
  invFun e := ⟨e.1, (Graph.restrict_inc).mpr ⟨e.2.1, e.2.2⟩⟩
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

private def loop_restrict_equiv (S : Set β) (x : α) :
    {e : β // (G.restrict S).IsLoopAt e x} ≃ {e : β // G.IsLoopAt e x ∧ e ∈ S} where
  toFun e := ⟨e.1, (Graph.restrict_isLoopAt).mp e.2 |>.1, (Graph.restrict_isLoopAt).mp e.2 |>.2⟩
  invFun e := ⟨e.1, (Graph.restrict_isLoopAt).mpr ⟨e.2.1, e.2.2⟩⟩
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

private def inc_restrict_selected_equiv (R S : Set β) (x : α) :
    {e : β // (G.restrict R).Inc e x ∧ e ∈ S} ≃
      {e : β // G.Inc e x ∧ e ∈ R ∩ S} where
  toFun e := ⟨e.1, (Graph.restrict_inc.mp e.2.1).1,
    ⟨(Graph.restrict_inc.mp e.2.1).2, e.2.2⟩⟩
  invFun e := ⟨e.1,
    Graph.restrict_inc.mpr ⟨e.2.1, e.2.2.1⟩, e.2.2.2⟩
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

private def loop_restrict_selected_equiv (R S : Set β) (x : α) :
    {e : β // (G.restrict R).IsLoopAt e x ∧ e ∈ S} ≃
      {e : β // G.IsLoopAt e x ∧ e ∈ R ∩ S} where
  toFun e := ⟨e.1, (Graph.restrict_isLoopAt.mp e.2.1).1,
    ⟨(Graph.restrict_isLoopAt.mp e.2.1).2, e.2.2⟩⟩
  invFun e := ⟨e.1,
    Graph.restrict_isLoopAt.mpr ⟨e.2.1, e.2.2.1⟩, e.2.2.2⟩
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

/-- Selected degree in `G` is the degree in the edge-restricted graph. -/
theorem selectedDegree_eq_degree_restrict (S : Set β) (x : α) :
    G.selectedDegree S x = (G.restrict S).degree x := by
  unfold selectedDegree degree
  rw [Nat.card_congr (inc_restrict_equiv G S x), Nat.card_congr (loop_restrict_equiv G S x)]

/-- Restricting to `R` and selecting `S` is the same as selecting `R ∩ S`. -/
theorem selectedDegree_restrict (R S : Set β) (x : α) :
    (G.restrict R).selectedDegree S x = G.selectedDegree (R ∩ S) x := by
  unfold selectedDegree
  rw [Nat.card_congr (inc_restrict_selected_equiv G R S x),
    Nat.card_congr (loop_restrict_selected_equiv G R S x)]

/-- Selecting `S` and its complement in the graph partitions every incidence,
with both ends of each loop retained. -/
theorem selectedDegree_add_compl [Finite E(G)] (S : Set β) (x : α) :
    G.selectedDegree S x + G.selectedDegree (E(G) \ S) x = G.degree x := by
  classical
  let I := {e : β // G.Inc e x}
  let A := {e : β // G.Inc e x ∧ e ∈ S}
  let B := {e : β // G.Inc e x ∧ e ∈ E(G) \ S}
  let L := {e : β // G.IsLoopAt e x}
  let C := {e : β // G.IsLoopAt e x ∧ e ∈ S}
  let D := {e : β // G.IsLoopAt e x ∧ e ∈ E(G) \ S}
  have hA : Finite A := Finite.of_injective (f := fun e : A =>
      (⟨e.1, e.2.1.edge_mem⟩ : {e : β // e ∈ E(G)}))
    (fun e f h => Subtype.ext (congrArg (fun z : {e : β // e ∈ E(G)} => z.1) h))
  have hB : Finite B := Finite.of_injective (f := fun e : B =>
      (⟨e.1, e.2.1.edge_mem⟩ : {e : β // e ∈ E(G)}))
    (fun e f h => Subtype.ext (congrArg (fun z : {e : β // e ∈ E(G)} => z.1) h))
  have hC : Finite C := Finite.of_injective (f := fun e : C =>
      (⟨e.1, e.2.1.edge_mem⟩ : {e : β // e ∈ E(G)}))
    (fun e f h => Subtype.ext (congrArg (fun z : {e : β // e ∈ E(G)} => z.1) h))
  have hD : Finite D := Finite.of_injective (f := fun e : D =>
      (⟨e.1, e.2.1.edge_mem⟩ : {e : β // e ∈ E(G)}))
    (fun e f h => Subtype.ext (congrArg (fun z : {e : β // e ∈ E(G)} => z.1) h))
  let incEquiv : I ≃ A ⊕ B := {
    toFun e := if h : e.1 ∈ S then Sum.inl ⟨e.1, e.2, h⟩
      else Sum.inr ⟨e.1, e.2, e.2.edge_mem, h⟩
    invFun := fun e => match e with
      | .inl e => ⟨e.1, e.2.1⟩
      | .inr e => ⟨e.1, e.2.1⟩
    left_inv := by
      intro e
      apply Subtype.ext
      by_cases h : e.1 ∈ S <;> simp [h]
    right_inv := by
      intro e
      cases e with
      | inl e => simp [e.2.2]
      | inr e => simp [e.2.2.2]
  }
  let loopEquiv : L ≃ C ⊕ D := {
    toFun e := if h : e.1 ∈ S then Sum.inl ⟨e.1, e.2, h⟩
      else Sum.inr ⟨e.1, e.2, e.2.edge_mem, h⟩
    invFun := fun e => match e with
      | .inl e => ⟨e.1, e.2.1⟩
      | .inr e => ⟨e.1, e.2.1⟩
    left_inv := by
      intro e
      apply Subtype.ext
      by_cases h : e.1 ∈ S <;> simp [h]
    right_inv := by
      intro e
      cases e with
      | inl e => simp [e.2.2]
      | inr e => simp [e.2.2.2]
  }
  have hi : Nat.card I = Nat.card A + Nat.card B := by
    calc
      Nat.card I = Nat.card (A ⊕ B) := Nat.card_congr incEquiv
      _ = Nat.card A + Nat.card B := @Nat.card_sum A B hA hB
  have hl : Nat.card L = Nat.card C + Nat.card D := by
    calc
      Nat.card L = Nat.card (C ⊕ D) := Nat.card_congr loopEquiv
      _ = Nat.card C + Nat.card D := @Nat.card_sum C D hC hD
  change (Nat.card A + Nat.card C) + (Nat.card B + Nat.card D) =
    Nat.card I + Nat.card L
  rw [hi, hl]
  omega

/-- In a loopless graph, degree is the cardinality of the incident-edge set. -/
theorem degree_eq_incidence_card [G.Loopless] (x : α) :
    G.degree x = Nat.card {e : β // G.Inc e x} := by
  unfold degree
  simp [Nat.card]

end Graph

namespace Graph

namespace Multipole

variable {α : Type u} {β : Type v} {M : Multipole α β}

/-- A multipole terminal has degree one, including under the loop-counting convention. -/
theorem degree_eq_one_of_terminal (t : α) (ht : t ∈ M.terminals) :
    M.graph.degree t = 1 := by
  classical
  let hunique := M.existsUnique_inc t ht
  let e₀ := Classical.choose hunique
  have he₀ : M.graph.Inc e₀ t := (Classical.choose_spec hunique).1
  have he₀_unique : ∀ e, M.graph.Inc e t → e = e₀ := (Classical.choose_spec hunique).2
  have hinc : Nat.card {e : β // M.graph.Inc e t} = 1 :=
    @Nat.card_unique _ ⟨⟨e₀, he₀⟩⟩ ⟨fun a b => Subtype.ext (he₀_unique a.1 a.2 |>.trans
      (he₀_unique b.1 b.2).symm)⟩
  have hloop : Nat.card {e : β // M.graph.IsLoopAt e t} = 0 :=
    @Nat.card_of_isEmpty _ ⟨fun e => M.not_isLoopAt t ht e.1 e.2⟩
  unfold Graph.degree
  rw [hinc, hloop]

end Multipole

end Graph

namespace Graph

variable {V : Type*}

/-- The degree of a vertex of the simple-graph view is its degree in the simple graph: a simple
graph has no loops, and the edges at `v` are the `Sym2` edges of `G` containing `v`. -/
theorem degree_ofSimpleGraph [DecidableEq V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    (ofSimpleGraph G).degree v = G.degree v := by
  classical
  have : (ofSimpleGraph G).Loopless := ⟨fun e x hl => ofSimpleGraph_not_isLoopAt G e x hl⟩
  rw [degree_eq_incidence_card, ← SimpleGraph.card_incidenceSet_eq_degree,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight
    (fun e => by rw [ofSimpleGraph_inc]; exact Iff.rfl))

/-- The contribution of a named edge, counting its two endpoints even for a loop. -/
def SelectedDegreeSingletonEnds.{u, v} : Prop :=
  ∀ {α : Type u} {β : Type v} [DecidableEq α] (G : Graph α β)
    {e : β} {x y : α}, G.IsLink e x y →
    ∀ z : α, G.selectedDegree {e} z =
      (if x = z then 1 else 0) + (if y = z then 1 else 0)

private theorem card_subtype_union.{u} {α : Type u} (P : α → Prop) (s t : Set α)
    (hs : s.Finite) (ht : t.Finite) (hdisj : Disjoint s t) :
    Nat.card {x // P x ∧ x ∈ s ∪ t} =
      Nat.card {x // P x ∧ x ∈ s} + Nat.card {x // P x ∧ x ∈ t} := by
  change ({x | P x} ∩ (s ∪ t)).ncard = ({x | P x} ∩ s).ncard + ({x | P x} ∩ t).ncard
  rw [Set.inter_union_distrib_left]
  refine Set.ncard_union_eq ?_ (hs.subset Set.inter_subset_right) (ht.subset Set.inter_subset_right)
  exact Set.disjoint_left.mpr (fun _ h1 h2 => Set.disjoint_left.mp hdisj h1.2 h2.2)

/-- Disjoint finite edge supports contribute additively to the selected degree. -/
theorem selectedDegree_disjoint_union.{u, v} :
    ∀ {α : Type u} {β : Type v} (G : Graph α β) (s t : Set β),
      s.Finite → t.Finite → Disjoint s t →
      ∀ z : α, G.selectedDegree (s ∪ t) z = G.selectedDegree s z + G.selectedDegree t z := by
  intro α β G s t hs ht hdisj z
  unfold selectedDegree
  rw [card_subtype_union (G.Inc · z) s t hs ht hdisj,
    card_subtype_union (G.IsLoopAt · z) s t hs ht hdisj]
  omega

theorem selectedDegree_singleton_ends : SelectedDegreeSingletonEnds := by
  classical
  intro α β hα G e x y h z
  by_cases hzloop : G.IsLoopAt e z
  · have hz := (Graph.isLoopAt_iff_of_isLink G h (x := z)).mp hzloop
    rw [Graph.selectedDegree_singleton_loop G hzloop]
    simp [hz.1.symm, hz.2.symm]
  · let I := {f : β // G.Inc f z ∧ f ∈ ({e} : Set β)}
    let L := {f : β // G.IsLoopAt f z ∧ f ∈ ({e} : Set β)}
    have hL : IsEmpty L := ⟨fun f =>
      hzloop (Set.mem_singleton_iff.mp f.2.2 ▸ f.2.1)⟩
    have hInc : G.Inc e z ↔ x = z ∨ y = z := by
      rw [Graph.inc_iff_of_isLink G h]
      simp only [eq_comm]
    by_cases hi : G.Inc e z
    · have hcard : Nat.card I = 1 := by
        apply Nat.card_eq_one_iff_exists.mpr
        refine ⟨⟨e, hi, by simp⟩, ?_⟩
        intro f
        apply Subtype.ext
        exact Set.mem_singleton_iff.mp f.2.2
      have hboth : ¬ (x = z ∧ y = z) := by
        rintro ⟨hx, hy⟩
        exact hzloop ((Graph.isLoopAt_iff_of_isLink G h (x := z)).mpr ⟨hx.symm, hy.symm⟩)
      have hends := hInc.mp hi
      have hvalue : (if x = z then 1 else 0) + (if y = z then 1 else 0) = 1 := by
        rcases hends with hx | hy
        · have hy' : y ≠ z := fun hy' => hboth ⟨hx, hy'⟩
          simp [hx, hy']
        · have hx' : x ≠ z := fun hx' => hboth ⟨hx', hy⟩
          simp [hx', hy]
      unfold selectedDegree
      change Nat.card I + Nat.card L = _
      rw [hcard, @Nat.card_of_isEmpty L hL]
      exact hvalue.symm
    · have hI : IsEmpty I := ⟨fun f =>
        hi (Set.mem_singleton_iff.mp f.2.2 ▸ f.2.1)⟩
      have hvalue : (if x = z then 1 else 0) + (if y = z then 1 else 0) = 0 := by
        have hn : ¬ (x = z) ∧ ¬ (y = z) := by
          constructor
          · intro hx
            exact hi (hInc.mpr (Or.inl hx))
          · intro hy
            exact hi (hInc.mpr (Or.inr hy))
        simp [hn.1, hn.2]
      unfold selectedDegree
      change Nat.card I + Nat.card L = _
      rw [@Nat.card_of_isEmpty I hI, @Nat.card_of_isEmpty L hL]
      exact hvalue.symm

end Graph
