module

public import Cubic.Sat.Factor

@[expose] public section

/-!
# Projected AllSAT by blocking rows

`blockRows` adds one clause per listed row, over an explicit variable scope.
The scope permits blocking a projection (for example boundary-state bits)
while leaving other SAT variables unconstrained.  A checked UNSAT result for
the base CNF plus these clauses therefore says every base model agrees with
one listed row on the scope.

The final theorem lifts that finite coverage result to graph objects once each
valid object is shown to satisfy the base CNF under its encoding.

This module does not serialize CNF or connect DIMACS variable numbers to Lean
variables.  Callers must prove that semantic UNSAT correspondence separately; the
theorems here consume it as a hypothesis.
-/

namespace Cubic.Sat

variable {E : Type*} [DecidableEq E]

/-- A valuation agrees with a row on every variable in `scope`. -/
def AgreesOn (selected : E → Prop) (scope row : Finset E) : Prop :=
  ∀ e ∈ scope, (selected e ↔ e ∈ row)

/-- The clause falsified by exactly the valuation that agrees with `row`
throughout `scope`.  Variables outside the scope do not occur. -/
def blockRowClause (scope row : Finset E) : Clause E :=
  scope.image fun e => if e ∈ row then Literal.neg e else Literal.pos e

/-- The CNF consisting of one blocking clause for each listed row. -/
def blockRows (scope : Finset E) (rows : Finset (Finset E)) : CNF E :=
  rows.image (blockRowClause scope)

private theorem pos_mem_blockRowClause {scope row : Finset E} {e : E}
    (he : e ∈ scope) (hr : e ∉ row) :
    Literal.pos e ∈ blockRowClause scope row := by
  apply Finset.mem_image.mpr
  exact ⟨e, he, by simp [hr]⟩

private theorem neg_mem_blockRowClause {scope row : Finset E} {e : E}
    (he : e ∈ scope) (hr : e ∈ row) :
    Literal.neg e ∈ blockRowClause scope row := by
  apply Finset.mem_image.mpr
  exact ⟨e, he, by simp [hr]⟩

/-- A row's blocking clause is satisfied exactly when the valuation differs
from that row somewhere in the scope. -/
theorem satisfies_blockRowClause_iff {selected : E → Prop} [DecidablePred selected]
    (scope row : Finset E) :
    Clause.Satisfies selected (blockRowClause scope row) ↔
      ¬ AgreesOn selected scope row := by
  classical
  constructor
  · rintro ⟨l, hl, hholds⟩ hagree
    change l ∈ scope.image
      (fun e => if e ∈ row then Literal.neg e else Literal.pos e) at hl
    obtain ⟨e, he, hle⟩ := Finset.mem_image.mp hl
    rw [← hle] at hholds
    by_cases hr : e ∈ row
    · simp only [ite_eq_left hr, Literal.holds] at hholds
      exact hholds ((hagree e he).mpr hr)
    · simp only [ite_eq_right hr, Literal.holds] at hholds
      exact hr ((hagree e he).mp hholds)
  · intro hdisagree
    by_contra hnone
    apply hdisagree
    intro e he
    by_cases hr : e ∈ row
    · constructor
      · intro _
        exact hr
      · intro _
        by_contra hnot
        exact hnone ⟨Literal.neg e, neg_mem_blockRowClause he hr, hnot⟩
    · constructor
      · intro hs
        exact (hnone ⟨Literal.pos e, pos_mem_blockRowClause he hr, hs⟩).elim
      · intro hrow
        exact (hr hrow).elim

/-- Satisfying the base CNF and all row blockers is equivalent to satisfying
the base while disagreeing with every listed row on the selected scope. -/
theorem satisfies_union_blockRows_iff {selected : E → Prop}
    [DecidablePred selected] (base : CNF E) (scope : Finset E)
    (rows : Finset (Finset E)) :
    CNF.Satisfies selected (base ∪ blockRows scope rows) ↔
      CNF.Satisfies selected base ∧
        ∀ row ∈ rows, ¬ AgreesOn selected scope row := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro c hc
      exact h c (Finset.mem_union.mpr (Or.inl hc))
    · intro row hr
      apply (satisfies_blockRowClause_iff scope row).mp
      exact h (blockRowClause scope row)
        (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨row, hr, rfl⟩)))
  · rintro ⟨hbase, hrows⟩ c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact hbase c hc
    · obtain ⟨row, hr, hEq⟩ := Finset.mem_image.mp hc
      subst c
      exact (satisfies_blockRowClause_iff scope row).mpr (hrows row hr)

/-- If the blocked CNF is UNSAT, every satisfying base valuation agrees with
one row on the chosen scope.  An LRAT theorem can supply the UNSAT premise
after its DIMACS variables have been connected to these valuations. -/
theorem satisfying_base_agrees_with_row (base : CNF E) (scope : Finset E)
    (rows : Finset (Finset E))
    (hUnsat : ∀ selected : E → Prop, ¬ CNF.Satisfies selected
      (base ∪ blockRows scope rows)) :
    ∀ (selected : E → Prop) [DecidablePred selected],
      CNF.Satisfies selected base →
      ∃ row ∈ rows, AgreesOn selected scope row := by
  intro selected _ hbase
  by_contra hnone
  apply hUnsat selected
  apply (satisfies_union_blockRows_iff base scope rows).2
  refine ⟨hbase, ?_⟩
  intro row hr hagree
  exact hnone ⟨row, hr, hagree⟩

/-- Every valid object whose encoding satisfies the base CNF has its scoped
encoding represented in the exhaustive row list.  The only solver-derived
premise needed here is UNSAT of the base CNF with the rows blocked. -/
theorem valid_object_encoding_agrees_with_row
    {Object : Type*} (base : CNF E) (scope : Finset E)
    (rows : Finset (Finset E)) (valid : Object → Prop)
    (encode : Object → Finset E)
    (hEncodes : ∀ obj, valid obj →
      CNF.Satisfies (fun e => e ∈ encode obj) base)
    (hUnsat : ∀ selected : E → Prop, ¬ CNF.Satisfies selected
      (base ∪ blockRows scope rows)) :
    ∀ obj, valid obj →
      ∃ row ∈ rows, ∀ e ∈ scope, (e ∈ encode obj ↔ e ∈ row) := by
  intro obj hvalid
  obtain ⟨row, hrow, hagree⟩ := satisfying_base_agrees_with_row
    base scope rows hUnsat (fun e => e ∈ encode obj) (hEncodes obj hvalid)
  exact ⟨row, hrow, hagree⟩

end Cubic.Sat
