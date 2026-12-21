module

public import Cubic.Sat.Dimacs
public import Std.Sat.CNF

@[expose] public section

/-!
# Generic XOR definition clauses

The four ordered clauses below define the output bit of a binary XOR gate. The variable type is
arbitrary; callers with a different literal datatype can map the signed variable pairs while
preserving their own row and literal order.
-/

namespace Cubic.Sat.Spec

variable {α : Type*}

/-- The four clauses defining `r = p XOR q`, in truth-table row order. `true` is a positive
literal and `false` is a negative literal, matching `Std.Sat.CNF.Clause.eval`. -/
def xorDefinitionClauses (p q r : α) : List (Std.Sat.CNF.Clause α) :=
  [Std.Sat.CNF.Clause.ofLiterals [(p, true), (q, true), (r, false)],
   Std.Sat.CNF.Clause.ofLiterals [(p, true), (q, false), (r, true)],
   Std.Sat.CNF.Clause.ofLiterals [(p, false), (q, true), (r, true)],
   Std.Sat.CNF.Clause.ofLiterals [(p, false), (q, false), (r, false)]]

private theorem clauseEval_ofLiterals_iff (a : α → Bool) (row : List (α × Bool)) :
    Std.Sat.CNF.Clause.eval a (Std.Sat.CNF.Clause.ofLiterals row) = true ↔
      ∃ lit ∈ row, a lit.1 = lit.2 := by
  rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
  change (∃ lit ∈ (Std.Sat.CNF.Clause.ofLiterals row).literals, a lit.1 = lit.2) ↔ _
  rw [Std.Sat.CNF.Clause.literals_ofLiterals]

/-- An assignment satisfies the four XOR definition clauses exactly when its output bit is the
exclusive-or of its input bits. -/
theorem xorDefinitionClauses_eval_iff (a : α → Bool) (p q r : α) :
    (∀ c ∈ xorDefinitionClauses p q r, Std.Sat.CNF.Clause.eval a c = true) ↔
      a r = (a p != a q) := by
  simp only [xorDefinitionClauses, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, clauseEval_ofLiterals_iff]
  cases hp : a p <;> cases hq : a q <;> cases hr : a r <;>
    simp_all

end Cubic.Sat.Spec

namespace Cubic.Sat

open Cubic.Sat.Spec

variable {α : Type*}

/-- The exclusive-or of two propositions. -/
def sideXor (p q : Prop) : Prop := (p ∧ ¬ q) ∨ (¬ p ∧ q)

/-- Convert a Boolean signed-variable pair to the typed literal used by the ordered graph CNF. -/
def literalOfSignedBool (l : α × Bool) : Literal α :=
  if l.2 then .pos l.1 else .neg l.1

/-- The canonical four XOR clauses expressed as typed graph-literal rows. -/
def xorDefinitionLiteralRows (p q r : α) : List (List (Literal α)) :=
  (xorDefinitionClauses p q r).map fun row => row.literals.map literalOfSignedBool

private theorem signedBoolLiteral_sat_iff {selected : α → Prop} [DecidablePred selected]
    (lit : α × Bool) :
    decide (selected lit.1) = lit.2 ↔ (literalOfSignedBool lit).holds selected := by
  cases lit with
  | mk v positive =>
      cases positive <;> simp [literalOfSignedBool, Literal.holds]

private theorem signedBoolRowSatisfies_cons_iff (selected : α → Prop)
    (lit : Literal α) (row : List (Literal α)) :
    RowSatisfies selected (lit :: row) ↔
      lit.holds selected ∨ RowSatisfies selected row := by
  change (∃ x, x ∈ lit :: row ∧ x.holds selected) ↔ _
  constructor
  · rintro ⟨x, hx, hsat⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl hsat
    · exact Or.inr ⟨x, hx, hsat⟩
  · rintro (hl | ⟨x, hx, hsat⟩)
    · exact ⟨lit, by simp, hl⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, hsat⟩

private theorem signedBoolList_sat_iff {selected : α → Prop} [DecidablePred selected]
    (row : List (α × Bool)) :
    (∃ lit ∈ row, decide (selected lit.1) = lit.2) ↔
      RowSatisfies selected (row.map literalOfSignedBool) := by
  induction row with
  | nil => simp [RowSatisfies]
  | cons lit ls ih =>
      rw [List.map_cons, signedBoolRowSatisfies_cons_iff]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨x, hx | hx, hsat⟩
        · subst x
          exact Or.inl ((signedBoolLiteral_sat_iff (selected := selected) lit).mp hsat)
        · exact Or.inr (ih.mp ⟨x, hx, hsat⟩)
      · rintro (hhead | htail)
        · exact ⟨lit, by simp, (signedBoolLiteral_sat_iff (selected := selected) lit).mpr hhead⟩
        · obtain ⟨x, hx, hsat⟩ := ih.mpr htail
          exact ⟨x, Or.inr hx, hsat⟩

private theorem signedBoolRow_eval_iff {selected : α → Prop} [DecidablePred selected]
    (row : Std.Sat.CNF.Clause α) :
    Std.Sat.CNF.Clause.eval (fun v => decide (selected v)) row = true ↔
      RowSatisfies selected (row.literals.map literalOfSignedBool) := by
  rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
  simpa only [← Std.Sat.CNF.Clause.mem_literals_iff] using
    signedBoolList_sat_iff (selected := selected) row.literals

private theorem rowsSatisfy_signedBoolMap_iff {selected : α → Prop} [DecidablePred selected]
    (clauses : List (Std.Sat.CNF.Clause α)) :
    RowsSatisfy selected (clauses.map fun row => row.literals.map literalOfSignedBool) ↔
      ∀ row ∈ clauses, Std.Sat.CNF.Clause.eval (fun v => decide (selected v)) row = true := by
  constructor
  · intro h row hrow
    have hr := h (row.literals.map literalOfSignedBool)
      (List.mem_map.mpr ⟨row, hrow, rfl⟩)
    exact (signedBoolRow_eval_iff (selected := selected) row).mpr hr
  · intro h row hrow
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hrow
    exact (signedBoolRow_eval_iff (selected := selected) source).mp (h source hsource)

/-- The typed canonical XOR rows hold exactly when the output literal records the exclusive-or
of the two input literals. -/
theorem rowsSatisfy_xorDefinitionLiteralRows_iff (selected : α → Prop)
    (p q r : α) :
    RowsSatisfy selected (xorDefinitionLiteralRows p q r) ↔
      (selected r ↔ sideXor (selected p) (selected q)) := by
  classical
  rw [xorDefinitionLiteralRows,
    rowsSatisfy_signedBoolMap_iff (selected := selected)]
  rw [xorDefinitionClauses_eval_iff (fun v => decide (selected v)) p q r]
  by_cases hp : selected p <;> by_cases hq : selected q <;>
    simp [sideXor, hp, hq]

end Cubic.Sat
