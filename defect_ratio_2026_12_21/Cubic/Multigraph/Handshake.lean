module

public import Cubic.Multigraph.State
public import Mathlib.Combinatorics.Graph.Basic

@[expose] public section

/-!
# Handshake lemmas for selected edge sets

Counting facts for finite selected edge sets of a multigraph and of a multipole:

* `Graph.finite_inc_set`, `Graph.finite_endpoints`: the vertices incident with one edge, or with a
  finite set of edges of the graph, form a finite set;
* `Graph.selectedDegree_eq_sum`: the selected degree at a vertex is a finite sum over the selected
  edges (each edge contributes its incidence and its loop indicator);
* `Graph.sum_inc_add_loop`: each edge contributes exactly two to the summed incidence and loop
  indicators over any finite vertex set containing its ends (loops count twice);
* `Graph.sum_selectedDegree_of_endpoints`: the handshake lemma for selected degrees, the total
  selected degree over the endpoints of a finite selected set is twice its size;
* `Graph.Multipole.even_card_selectedTerminals`: for a factor-two state `S` of a multipole, an even
  number of terminals are incident with a selected edge.

No finiteness of the vertex type is assumed: the counts are taken over finite endpoint sets.
-/

open Classical

namespace Graph

universe u v

variable {α : Type u} {β : Type v}

/-- The vertices incident with a fixed edge form a finite set. -/
theorem finite_inc_set (G : Graph α β) {e : β} (he : e ∈ E(G)) : {x | G.Inc e x}.Finite := by
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
  refine ((Set.finite_singleton b).insert a).subset ?_
  intro x hx
  rcases (show G.Inc e x from hx).eq_or_eq_of_isLink hab with h | h
  · exact Set.mem_insert_iff.mpr (Or.inl h)
  · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h))

/-- The vertices incident with a finite set of edges, all of which are edges of `G`, form a finite
set. -/
theorem finite_endpoints {G : Graph α β} {S : Set β} (hS : S ⊆ E(G)) (hfin : S.Finite) :
    {x | ∃ e ∈ S, G.Inc e x}.Finite := by
  have heq : {x | ∃ e ∈ S, G.Inc e x} = ⋃ e ∈ S, {x | G.Inc e x} := by
    ext x
    simp
  rw [heq]
  exact hfin.biUnion fun e he => finite_inc_set G (hS he)

/-- Cardinality of a subtype over a finite ambient finset. -/
theorem natCard_subtype_eq_card_finset_filter {γ : Type*} (T : Finset γ) (P : γ → Prop)
    [DecidablePred P] (hT : ∀ x, P x → x ∈ T) :
    Nat.card {x // P x} = (T.filter P).card := by
  have h : {x // P x} ≃ {x // x ∈ T.filter P} :=
    Equiv.subtypeEquivRight fun x =>
      ⟨fun hx => Finset.mem_filter.2 ⟨hT x hx, hx⟩, fun hx => (Finset.mem_filter.1 hx).2⟩
  rw [Nat.card_congr h, Nat.card_eq_finsetCard]

/-- The selected count of one edge predicate at `x`, over the finite selected edge set. -/
theorem natCard_selected_eq_sum {S : Set β} (hfin : S.Finite) (Q : β → Prop) :
    Nat.card {e : β // Q e ∧ e ∈ S} = ∑ e ∈ hfin.toFinset, if Q e then 1 else 0 := by
  rw [natCard_subtype_eq_card_finset_filter hfin.toFinset (fun e => Q e ∧ e ∈ S)
    (fun e h => (Set.Finite.mem_toFinset hfin).2 h.2), Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e he
  have hS : e ∈ S := (Set.Finite.mem_toFinset hfin).1 he
  simp [hS]

/-- Selected degree as a sum over the finite selected set: each selected edge contributes its
incidence indicator plus its loop indicator. -/
theorem selectedDegree_eq_sum {G : Graph α β} {S : Set β} (hfin : S.Finite) (x : α) :
    G.selectedDegree S x = ∑ e ∈ hfin.toFinset,
      ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) : ℕ) := by
  unfold selectedDegree
  rw [Finset.sum_add_distrib]
  congr 1
  · exact natCard_selected_eq_sum hfin (fun e => G.Inc e x)
  · exact natCard_selected_eq_sum hfin (fun e => G.IsLoopAt e x)

/-- Every selected edge contributes exactly two to the sum of its incidence and loop indicators over
any finite set of vertices containing its endpoints. -/
theorem sum_inc_add_loop {G : Graph α β} {e : β} (he : e ∈ E(G)) (F : Finset α)
    (hF : ∀ x, G.Inc e x → x ∈ F) :
    ∑ x ∈ F, ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) : ℕ) = 2 := by
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
  have ha : a ∈ F := hF a hab.inc_left
  have hb : b ∈ F := hF b hab.inc_right
  have hinc : ∀ x, G.Inc e x ↔ x = a ∨ x = b := fun x => by
    constructor
    · intro h
      exact h.eq_or_eq_of_isLink hab
    · rintro (rfl | rfl)
      · exact hab.inc_left
      · exact hab.inc_right
  have hloop : ∀ x, G.IsLoopAt e x ↔ x = a ∧ x = b := fun x => by
    constructor
    · intro h
      have h2 : G.IsLink e x x := h
      rcases h2.left_eq_or_eq hab with h' | h'
      · rw [h'] at h2
        exact ⟨h', by rw [h']; exact h2.right_unique hab⟩
      · rw [h'] at h2
        have h3 : G.IsLink e b a := isLink_comm.mp hab
        exact ⟨by rw [h']; exact (h2.right_unique h3), h'⟩
    · rintro ⟨h1, h2⟩
      have hab' : a = b := h1.symm.trans h2
      subst hab'
      rw [h1]
      exact hab
  -- pointwise: the two indicators agree with the indicators of `a` and `b`
  have hf : ∀ x, ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) : ℕ) =
      (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
    intro x
    by_cases h1 : x = a <;> by_cases h2 : x = b
    · have hI : G.Inc e x := (hinc x).2 (Or.inl h1)
      have hL : G.IsLoopAt e x := (hloop x).2 ⟨h1, h2⟩
      rw [ite_eq_left hI, ite_eq_left hL, ite_eq_left h1, ite_eq_left h2]
    · have hI : G.Inc e x := (hinc x).2 (Or.inl h1)
      have hL : ¬ G.IsLoopAt e x := fun h => h2 ((hloop x).1 h).2
      rw [ite_eq_left hI, ite_eq_right hL, ite_eq_left h1, ite_eq_right h2]
    · have hI : G.Inc e x := (hinc x).2 (Or.inr h2)
      have hL : ¬ G.IsLoopAt e x := fun h => h1 ((hloop x).1 h).1
      rw [ite_eq_left hI, ite_eq_right hL, ite_eq_right h1, ite_eq_left h2]
    · have hI : ¬ G.Inc e x := fun h => ((hinc x).1 h).elim h1 h2
      have hL : ¬ G.IsLoopAt e x := fun h => h1 ((hloop x).1 h).1
      rw [ite_eq_right hI, ite_eq_right hL, ite_eq_right h1, ite_eq_right h2]
  rw [Finset.sum_congr rfl (fun x _ => hf x), Finset.sum_add_distrib,
    Finset.sum_eq_single a (fun x _ hx => ite_eq_right hx) (fun h => absurd ha h),
    Finset.sum_eq_single b (fun x _ hx => ite_eq_right hx) (fun h => absurd hb h),
    ite_eq_left rfl, ite_eq_left rfl]

/-- **Handshake.** Over a finite set `F` containing the endpoints of a finite set `S` of edges, the
total selected degree is twice the number of selected edges. -/
theorem sum_selectedDegree_of_endpoints {G : Graph α β} {S : Set β} (hS : S ⊆ E(G))
    (hfin : S.Finite) (F : Finset α) (hF : ∀ e ∈ S, ∀ x, G.Inc e x → x ∈ F) :
    ∑ x ∈ F, G.selectedDegree S x = 2 * hfin.toFinset.card := by
  simp_rw [selectedDegree_eq_sum hfin]
  rw [Finset.sum_comm]
  have hconst : ∀ e ∈ hfin.toFinset, ∑ x ∈ F,
      ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) : ℕ) = 2 := by
    intro e he
    have heS : e ∈ S := (Set.Finite.mem_toFinset hfin).1 he
    exact sum_inc_add_loop (hS heS) F (fun x hx => hF e heS x hx)
  rw [Finset.sum_congr rfl hconst]
  simp [mul_comm]

end Graph

namespace Graph.Multipole

universe u v

variable {α : Type u} {β : Type v} (M : Multipole α β)

/-- **Selected-terminal parity.** For a factor-two state `S` of a multipole, the number of terminals
whose unique incident edge lies in `S` is even. -/
theorem even_card_selectedTerminals {S : Set β} (hF : M.IsFactorTwoState S) :
    Even (Nat.card {t : α // t ∈ M.terminals ∧ ∃ e ∈ S, M.graph.Inc e t}) := by
  obtain ⟨hS, hfin, hint⟩ := hF
  set P : α → Prop := fun t => t ∈ M.terminals ∧ ∃ e ∈ S, M.graph.Inc e t with hPdef
  set F : Finset α := (finite_endpoints hS hfin).toFinset with hFdef
  have hmemF : ∀ e ∈ S, ∀ x, M.graph.Inc e x → x ∈ F := fun e he x hx => by
    rw [hFdef, Set.Finite.mem_toFinset]
    exact ⟨e, he, hx⟩
  have hsum : ∑ x ∈ F, M.selectedDegree S x = 2 * hfin.toFinset.card :=
    sum_selectedDegree_of_endpoints hS hfin F hmemF
  -- a terminal has at most one incident edge, which is not a loop
  have hterm : ∀ x ∈ M.terminals, M.selectedDegree S x =
      if (∃ e ∈ S, M.graph.Inc e x) then 1 else 0 := by
    intro x hx
    change M.graph.selectedDegree S x = _
    rw [selectedDegree_eq_sum hfin]
    have hloop : ∀ e, ¬ M.graph.IsLoopAt e x := fun e h => M.not_isLoopAt x hx e h
    simp only [hloop, ite_false, add_zero]
    rw [← Finset.card_filter]
    split_ifs with h
    · obtain ⟨e0, he0S, he0⟩ := h
      apply le_antisymm
      · apply Finset.card_le_one.2
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        exact M.eq_of_inc_terminal hx ha.2 hb.2
      · apply Finset.card_pos.2
        exact ⟨e0, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset hfin).2 he0S, he0⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hinc
      exact h ⟨e, (Set.Finite.mem_toFinset hfin).1 he, hinc⟩
  -- pointwise identity on the endpoint set
  have hpt : ∀ x ∈ F, M.selectedDegree S x =
      2 * (if x ∈ M.internal then 1 else 0) + (if P x then 1 else 0) := by
    intro x hx
    by_cases hi : x ∈ M.internal
    · have hnt : x ∉ M.terminals := hi.2
      have hnP : ¬ P x := fun h => hnt h.1
      rw [ite_eq_left hi, ite_eq_right hnP, hint x hi]
    · have hvx : x ∈ V(M.graph) := by
        rw [hFdef, Set.Finite.mem_toFinset] at hx
        obtain ⟨e, _, hinc⟩ := hx
        exact hinc.vertex_mem
      have hxT : x ∈ M.terminals := by
        by_contra hnt
        exact hi ⟨hvx, hnt⟩
      have hPx : P x ↔ ∃ e ∈ S, M.graph.Inc e x := and_iff_right hxT
      rw [ite_eq_right hi, hterm x hxT]
      simp [hPx]
  -- count both sides
  have hcount : Nat.card {t : α // P t} = (F.filter P).card := by
    apply natCard_subtype_eq_card_finset_filter F P
    intro x hx
    rw [hFdef, Set.Finite.mem_toFinset]
    obtain ⟨_, e, he, hinc⟩ := hx
    exact ⟨e, he, hinc⟩
  have hsplit : ∑ x ∈ F, M.selectedDegree S x =
      2 * (∑ x ∈ F, if x ∈ M.internal then 1 else 0) + ∑ x ∈ F, (if P x then 1 else 0) := by
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.mul_sum]
  have hP : ∑ x ∈ F, (if P x then 1 else 0) = (F.filter P).card := by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hcount, ← hP]
  rw [hsplit] at hsum
  rw [Nat.even_iff]
  omega

end Graph.Multipole
