module
public import Cubic.Multigraph.Multipole
public import Mathlib.Combinatorics.Graph.Simple
@[expose] public section

/-!
# Simple graphs as multigraphs and multipoles

Mathlib's `Graph.ofSimpleGraph` turns a `SimpleGraph α` into a multigraph whose edges are the
`Sym2 α` edges of the simple graph, and `Graph.toSimpleGraph` goes back. This file connects the
multipole notions to the classical simple-graph ones, so that results proved on multipoles apply
to simple graphs without conversion work.
-/

namespace Graph

variable {α κ : Type*} (H : SimpleGraph α)

lemma ofSimpleGraph_inc {e : Sym2 α} {x : α} :
    (ofSimpleGraph H).Inc e x ↔ e ∈ H.edgeSet ∧ x ∈ e := by
  constructor
  · rintro ⟨y, rfl, he⟩
    exact ⟨he, Sym2.mem_mk_left x y⟩
  · rintro ⟨he, hx⟩
    refine ⟨Sym2.Mem.other hx, ?_, he⟩
    exact (Sym2.other_spec hx).symm

lemma ofSimpleGraph_not_isLoopAt (e : Sym2 α) (x : α) : ¬ (ofSimpleGraph H).IsLoopAt e x := by
  rintro ⟨rfl, he⟩
  exact H.loopless.irrefl x ((SimpleGraph.mem_edgeSet H).mp he)

/-- A proper edge colouring of a simple graph, seen as a multipole without terminals, is the
classical notion: two distinct edges sharing a vertex get distinct colours. -/
theorem ofSimpleGraph_isProperColouring_iff (c : Sym2 α → κ) :
    (ofSimpleGraph H).toMultipole.IsProperColouring c ↔
      ∀ x, ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, x ∈ e → x ∈ f → c e = c f → e = f := by
  constructor
  · intro h x e he f hf hxe hxf hcol
    exact (h x (by simp)).2 e f ((ofSimpleGraph_inc H).mpr ⟨he, hxe⟩)
      ((ofSimpleGraph_inc H).mpr ⟨hf, hxf⟩) hcol
  · intro h x _
    refine ⟨fun e => ofSimpleGraph_not_isLoopAt H e x, fun e f he hf hcol => ?_⟩
    obtain ⟨he, hxe⟩ := (ofSimpleGraph_inc H).mp he
    obtain ⟨hf, hxf⟩ := (ofSimpleGraph_inc H).mp hf
    exact h x e he f hf hxe hxf hcol

end Graph
