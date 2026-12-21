module
public import Cubic.Multigraph.Handshake
public import Cubic.Multigraph.EdgeAdjacency
public import Cubic.Multigraph.Regular
@[expose] public section

/-!
# Three-edge-colourings of cubic multipoles: parity and Kempe switches

Let `M` be a cubic multipole (`M.IsCubic`) and `c : β → Fin 3` a proper colouring of its
internal vertices (`M.IsProperColouring c`). At an internal vertex the three incident edges carry
three distinct colours, so every colour class `k` meets each internal vertex exactly once.

* `Graph.Multipole.even_card_terminals_colour_ne`: for each colour `k`, an even number of
  terminals have incident edge of a colour different from `k` (the complement of a colour class is
  a factor-two state, and `Graph.Multipole.even_card_selectedTerminals` applies).
* `Graph.Multipole.natCard_terminals_colour_mod_two`: the number of terminals with incident edge of
  colour `k` is congruent modulo two to the number of terminals.
* `Graph.Multipole.isProperColouring_kempeSwitch`: exchanging two colours `a, b` on a set `C` of
  edges preserves properness whenever `C` is closed at internal vertices under the `{a,b}`-edges.
* `Graph.Multipole.kempeComponent`: the `{a,b}`-component of an edge, which is closed in this sense.

Only the colour `k` and the factor-two state of the complement of a colour class are used; no
simplicity or connectivity hypothesis appears.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v}

/-- Splitting a finite type along a predicate. -/
theorem natCard_eq_add_natCard_not {γ : Type*} [Finite γ] (P : γ → Prop) :
    Nat.card γ = Nat.card {x // P x} + Nat.card {x // ¬ P x} := by
  classical
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.sumCompl P)).symm

/-- Three distinct colours: a finite incidence set of size three, with pairwise distinct colours
among its members, has exactly one member of colour `k` and two of other colours. -/
theorem natCard_colour_split {G : Graph α β} {x : α} {c : β → Fin 3} (k : Fin 3)
    (hdeg : Nat.card {e : β // G.Inc e x} = 3)
    (hinj : ∀ e f, G.Inc e x → G.Inc f x → c e = c f → e = f) :
    Nat.card {e : β // G.Inc e x ∧ c e = k} = 1 ∧
      Nat.card {e : β // G.Inc e x ∧ c e ≠ k} = 2 := by
  classical
  have hfin : Finite {e : β // G.Inc e x} := Nat.finite_of_card_ne_zero (by rw [hdeg]; decide)
  have hsplit := natCard_eq_add_natCard_not (γ := {e : β // G.Inc e x}) (fun e => c e.1 = k)
  rw [hdeg] at hsplit
  have hA : Nat.card {e : {e : β // G.Inc e x} // c e.1 = k} =
      Nat.card {e : β // G.Inc e x ∧ c e = k} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun e : β => G.Inc e x)
      (fun e => c e = k))
  have hB : Nat.card {e : {e : β // G.Inc e x} // ¬ c e.1 = k} =
      Nat.card {e : β // G.Inc e x ∧ c e ≠ k} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun e : β => G.Inc e x)
      (fun e => c e ≠ k))
  -- upper bounds by injections into the colour set of the appropriate size
  have hA1 : Nat.card {e : β // G.Inc e x ∧ c e = k} ≤ 1 := by
    rw [← hA]
    refine (Finite.card_le_one_iff_subsingleton).2 ⟨?_⟩
    rintro ⟨e, he⟩ ⟨f, hf⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hinj e.1 f.1 e.2 f.2 (he.trans hf.symm)
  have hB2 : Nat.card {e : β // G.Inc e x ∧ c e ≠ k} ≤ 2 := by
    rw [← hB]
    have hcard : Nat.card {j : Fin 3 // j ≠ k} = 2 := by
      rw [Nat.card_eq_fintype_card]
      fin_cases k <;> rfl
    rw [← hcard]
    refine Nat.card_le_card_of_injective
      (fun e : {e : {e : β // G.Inc e x} // ¬ c e.1 = k} => (⟨c e.1.1, e.2⟩ : {j : Fin 3 // j ≠ k}))
      ?_
    rintro ⟨e, he⟩ ⟨f, hf⟩ h
    have hcef : c e.1 = c f.1 := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    exact hinj e.1 f.1 e.2 f.2 hcef
  omega

end Graph

namespace Graph.Multipole

universe u v

variable {α : Type u} {β : Type v} (M : Multipole α β)

/-- A cubic multipole has no loops at internal vertices once the colouring is proper, and exactly
three incident edges there. -/
theorem natCard_inc_eq_three {c : β → Fin 3} (hcub : M.IsCubic) (hc : M.IsProperColouring c)
    {x : α} (hx : x ∈ M.internal) : Nat.card {e : β // M.graph.Inc e x} = 3 := by
  have h := hcub.2 x hx
  unfold Graph.degree at h
  have hl : Nat.card {e : β // M.graph.IsLoopAt e x} = 0 :=
    @Nat.card_of_isEmpty _ ⟨fun e => (hc x hx).1 e.1 e.2⟩
  omega

/-- At an internal vertex of a cubic properly coloured multipole, the complement of the colour
class `k` is selected with degree two. -/
theorem selectedDegree_colour_ne {c : β → Fin 3} (hcub : M.IsCubic) (hc : M.IsProperColouring c)
    (k : Fin 3) {x : α} (hx : x ∈ M.internal) :
    M.selectedDegree {e | e ∈ E(M.graph) ∧ c e ≠ k} x = 2 := by
  have hdeg := natCard_inc_eq_three M hcub hc hx
  have hsplit := Graph.natCard_colour_split (G := M.graph) (x := x) (c := c) k hdeg
    (fun e f he hf h => (hc x hx).2 e f he hf h)
  have hI : Nat.card {e : β // M.graph.Inc e x ∧ e ∈ {e | e ∈ E(M.graph) ∧ c e ≠ k}} =
      Nat.card {e : β // M.graph.Inc e x ∧ c e ≠ k} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun e => by
      constructor
      · intro h
        exact ⟨h.1, h.2.2⟩
      · intro h
        exact ⟨h.1, h.1.edge_mem, h.2⟩)
  have hL : Nat.card {e : β // M.graph.IsLoopAt e x ∧ e ∈ {e | e ∈ E(M.graph) ∧ c e ≠ k}} = 0 :=
    @Nat.card_of_isEmpty _ ⟨fun e => (hc x hx).1 e.1 e.2.1⟩
  unfold Graph.Multipole.selectedDegree Graph.selectedDegree
  rw [hI, hL, hsplit.2]

/-- **Parity of one colour class.** For a cubic multipole with a proper three-edge-colouring, an
even number of terminals are incident with an edge whose colour differs from `k`. -/
theorem even_card_terminals_colour_ne {c : β → Fin 3} (hcub : M.IsCubic)
    (hc : M.IsProperColouring c) (k : Fin 3) :
    Even (Nat.card {t : α // t ∈ M.terminals ∧ ∃ e, M.graph.Inc e t ∧ c e ≠ k}) := by
  set S : Set β := {e | e ∈ E(M.graph) ∧ c e ≠ k} with hSdef
  have hSsub : S ⊆ E(M.graph) := fun e he => he.1
  have hSfin : S.Finite := hcub.1.subset hSsub
  have hF : M.IsFactorTwoState S := by
    refine ⟨hSsub, hSfin, ?_⟩
    intro x hx
    exact selectedDegree_colour_ne M hcub hc k hx
  have h := even_card_selectedTerminals M hF
  have hcongr : Nat.card {t : α // t ∈ M.terminals ∧ ∃ e ∈ S, M.graph.Inc e t} =
      Nat.card {t : α // t ∈ M.terminals ∧ ∃ e, M.graph.Inc e t ∧ c e ≠ k} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun t => by
      constructor
      · rintro ⟨ht, e, he, hi⟩
        exact ⟨ht, e, hi, he.2⟩
      · rintro ⟨ht, e, hi, hk⟩
        exact ⟨ht, e, ⟨hi.edge_mem, hk⟩, hi⟩)
  rw [← hcongr]
  exact h

/-- A terminal has a unique incident edge, so exactly one of "colour `k`" and "colour not `k`"
holds for it. -/
theorem terminal_colour_iff_not {c : β → Fin 3} {t : α} (ht : t ∈ M.terminals) (k : Fin 3) :
    (∃ e, M.graph.Inc e t ∧ c e = k) ↔ ¬ ∃ e, M.graph.Inc e t ∧ c e ≠ k := by
  obtain ⟨e0, he0, huniq⟩ := M.existsUnique_inc t ht
  constructor
  · rintro ⟨e, hi, hk⟩ ⟨f, hf, hne⟩
    have h1 : e = e0 := huniq e hi
    have h2 : f = e0 := huniq f hf
    apply hne
    rw [h2, ← h1]
    exact hk
  · intro h
    refine ⟨e0, he0, ?_⟩
    by_contra hne
    exact h ⟨e0, he0, hne⟩

/-- Terminals form a finite set: each has an incident edge of the finite edge set. -/
theorem terminals_finite (hfin : E(M.graph).Finite) : M.terminals.Finite := by
  refine (finite_endpoints (G := M.graph) (S := E(M.graph)) subset_rfl hfin).subset ?_
  intro t ht
  obtain ⟨e, hi, _⟩ := M.existsUnique_inc t ht
  exact ⟨e, hi.edge_mem, hi⟩

/-- **Colour parity for terminals.** The number of terminals whose incident edge has colour `k`
is congruent modulo two to the number of terminals. -/
theorem natCard_terminals_colour_mod_two {c : β → Fin 3} (hcub : M.IsCubic)
    (hc : M.IsProperColouring c) (k : Fin 3) :
    Nat.card {t : α // t ∈ M.terminals ∧ ∃ e, M.graph.Inc e t ∧ c e = k} % 2 =
      Nat.card M.terminals % 2 := by
  classical
  have : Finite M.terminals := (terminals_finite M hcub.1).to_subtype
  have hsplit := natCard_eq_add_natCard_not (γ := M.terminals)
    (fun t => ∃ e, M.graph.Inc e t.1 ∧ c e = k)
  have hA : Nat.card {t : M.terminals // ∃ e, M.graph.Inc e t.1 ∧ c e = k} =
      Nat.card {t : α // t ∈ M.terminals ∧ ∃ e, M.graph.Inc e t ∧ c e = k} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun t : α => t ∈ M.terminals)
      (fun t => ∃ e, M.graph.Inc e t ∧ c e = k))
  have hB1 : Nat.card {t : M.terminals // ¬ ∃ e, M.graph.Inc e t.1 ∧ c e = k} =
      Nat.card {t : α // t ∈ M.terminals ∧ ¬ ∃ e, M.graph.Inc e t ∧ c e = k} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun t : α => t ∈ M.terminals)
      (fun t => ¬ ∃ e, M.graph.Inc e t ∧ c e = k))
  have hB2 : Nat.card {t : α // t ∈ M.terminals ∧ ¬ ∃ e, M.graph.Inc e t ∧ c e = k} =
      Nat.card {t : α // t ∈ M.terminals ∧ ∃ e, M.graph.Inc e t ∧ c e ≠ k} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun t => and_congr_right fun ht => by
      rw [terminal_colour_iff_not M ht k, not_not])
  have heven := even_card_terminals_colour_ne M hcub hc k
  rw [Nat.even_iff] at heven
  omega

/-- Exchange of the colours `a` and `b` (the third colour fixed) on the edges of `C`. -/
noncomputable def kempeSwitch (a b : Fin 3) (C : Set β) (c : β → Fin 3) : β → Fin 3 :=
  open Classical in fun e => if e ∈ C then Equiv.swap a b (c e) else c e

/-- The swap of two colours maps `a` and `b` into `{a, b}`. -/
theorem swap_mem_pair_of_mem (a b x : Fin 3) (hx : x = a ∨ x = b) :
    Equiv.swap a b x = a ∨ Equiv.swap a b x = b := by
  have key : ∀ a b x : Fin 3, (x = a ∨ x = b) → (Equiv.swap a b x = a ∨ Equiv.swap a b x = b) := by
    decide
  exact key a b x hx

/-- **Kempe switch.** Let `C` be a set of edges whose colours lie in `{a, b}` and which is closed at
internal vertices: an edge of `C` at an internal vertex forces every other `{a,b}`-edge there into
`C`. Then exchanging `a` and `b` on `C` is again a proper colouring. -/
theorem isProperColouring_kempeSwitch {c : β → Fin 3} (hc : M.IsProperColouring c) (a b : Fin 3)
    (C : Set β) (hCcol : ∀ e ∈ C, c e = a ∨ c e = b)
    (hclosed : ∀ x ∈ M.internal, ∀ e f, M.graph.Inc e x → M.graph.Inc f x → e ∈ C →
      (c f = a ∨ c f = b) → f ∈ C) :
    M.IsProperColouring (kempeSwitch a b C c) := by
  intro x hx
  refine ⟨(hc x hx).1, ?_⟩
  intro e f he hf h
  unfold kempeSwitch at h
  by_cases hec : e ∈ C <;> by_cases hfc : f ∈ C
  · rw [ite_eq_left hec, ite_eq_left hfc] at h
    exact (hc x hx).2 e f he hf ((Equiv.swap a b).injective h)
  · rw [ite_eq_left hec, ite_eq_right hfc] at h
    exfalso
    have hmem : c f = a ∨ c f = b := by
      rw [← h]
      exact swap_mem_pair_of_mem a b _ (hCcol e hec)
    exact hfc (hclosed x hx e f he hf hec hmem)
  · rw [ite_eq_right hec, ite_eq_left hfc] at h
    exfalso
    have hmem : c e = a ∨ c e = b := by
      rw [h]
      exact swap_mem_pair_of_mem a b _ (hCcol f hfc)
    exact hec (hclosed x hx f e hf he hfc hmem)
  · rw [ite_eq_right hec, ite_eq_right hfc] at h
    exact (hc x hx).2 e f he hf h

/-- The `{a,b}`-component of an edge `e0`: the edges with colour in `{a,b}` reached from `e0` by
steps through adjacent edges with colours in `{a,b}`. -/
def kempeComponent (c : β → Fin 3) (a b : Fin 3) (e0 : β) : Set β :=
  {f | (c f = a ∨ c f = b) ∧ Relation.ReflTransGen
    (fun e g => Graph.EdgeAdjacent M.graph e g ∧ (c e = a ∨ c e = b) ∧ (c g = a ∨ c g = b)) e0 f}

/-- The `{a,b}`-component is closed at internal vertices, so its Kempe switch is proper. -/
theorem kempeComponent_closed (c : β → Fin 3) (a b : Fin 3) (e0 : β) :
    ∀ x ∈ M.internal, ∀ e f, M.graph.Inc e x → M.graph.Inc f x → e ∈ kempeComponent M c a b e0 →
      (c f = a ∨ c f = b) → f ∈ kempeComponent M c a b e0 := by
  intro x _ e f he hf hecomp hfcol
  obtain ⟨hecol, hreach⟩ := hecomp
  refine ⟨hfcol, ?_⟩
  by_cases hef : e = f
  · rw [← hef]
    exact hreach
  · refine Relation.ReflTransGen.tail hreach ⟨⟨hef, x, he, hf⟩, hecol, hfcol⟩

/-- Switching the `{a,b}`-component of an edge in a proper colouring gives a proper colouring. -/
theorem isProperColouring_kempeSwitch_component {c : β → Fin 3} (hc : M.IsProperColouring c)
    (a b : Fin 3) (e0 : β) :
    M.IsProperColouring (kempeSwitch a b (kempeComponent M c a b e0) c) :=
  isProperColouring_kempeSwitch M hc a b _ (fun _ he => he.1) (kempeComponent_closed M c a b e0)

end Graph.Multipole
