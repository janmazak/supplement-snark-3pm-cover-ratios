module

public import Std.Sat.CNF

@[expose] public section

/-!
# Ordered clauses over natural-number variables

Clause constructors preserve ordered lists of `(variable, polarity)` literals. `true` denotes a
positive literal and `false` a negative literal. Clause and clause-group order is preserved by every
constructor here.
-/

namespace Cubic.Sat.Spec

/-- Positive literal of the variable `v`. -/
def positiveLiteral (v : Nat) : Nat × Bool := (v, true)

/-- Negative literal of the variable `v`. -/
def negativeLiteral (v : Nat) : Nat × Bool := (v, false)

/-- The clause "at least one of the variables `vs` is true". The empty list gives the empty
clause, which no assignment satisfies. -/
def atLeastOneClause (vs : List Nat) : Std.Sat.CNF.Clause Nat :=
  Std.Sat.CNF.Clause.ofLiterals (vs.map positiveLiteral)

/-- Pairwise at-most-one clauses for `xs`, in order of pairs of positions `i < j`. Repeated
variables remain distinct positions in this formula. -/
def atMostOnePairwiseClauses : List Nat → List (Std.Sat.CNF.Clause Nat)
  | [] => []
  | v :: vs =>
    (vs.map fun w => Std.Sat.CNF.Clause.ofLiterals [negativeLiteral v, negativeLiteral w]) ++
      atMostOnePairwiseClauses vs

/-- Exactly-one clauses: the at-least-one clause followed by the pairwise at-most-one clauses. -/
def exactlyOnePairwiseClauses (xs : List Nat) : List (Std.Sat.CNF.Clause Nat) :=
  atLeastOneClause xs :: atMostOnePairwiseClauses xs

/-- Same-colour exclusion clauses for two edge positions, in palette order. The variable layout
uses colour-major positions: colour `c` on edge position `e` has variable `c + k * e`. -/
def edgeColouringPairClauses (k e f : Nat) : List (Std.Sat.CNF.Clause Nat) :=
  (List.range k).map fun c =>
    Std.Sat.CNF.Clause.ofLiterals
      [negativeLiteral (c + k * e), negativeLiteral (c + k * f)]

/-- The CNF whose clauses are `cs`, in this order. -/
def cnfFromClauses (cs : List (Std.Sat.CNF.Clause Nat)) : Std.Sat.CNF Nat :=
  { clauses := cs.toArray }

/-- A CNF built from a clause list is satisfied iff every listed clause is satisfied. -/
theorem cnfFromClauses_satisfies_iff_allClausesSatisfy (a : Nat → Bool)
    (cs : List (Std.Sat.CNF.Clause Nat)) :
    Std.Sat.CNF.Sat a (cnfFromClauses cs) ↔ ∀ c ∈ cs, Std.Sat.CNF.Clause.eval a c = true := by
  simp only [Std.Sat.CNF.sat_def, Std.Sat.CNF.eval, cnfFromClauses, List.all_toArray,
    List.all_eq_true]

/-- The at-least-one clause is satisfied iff one of the listed variables is true. -/
theorem atLeastOneClause_satisfied_iff_someVariableTrue (a : Nat → Bool) (vs : List Nat) :
    Std.Sat.CNF.Clause.eval a (atLeastOneClause vs) = true ↔ ∃ v, v ∈ vs ∧ a v = true := by
  rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
  constructor
  · rintro ⟨⟨x, p⟩, hl, hval⟩
    have hl' : (x, p) ∈ vs.map positiveLiteral := by
      simpa [atLeastOneClause, ← Std.Sat.CNF.Clause.mem_literals_iff] using hl
    obtain ⟨v, hv, hpos⟩ := List.mem_map.mp hl'
    simp [positiveLiteral] at hpos
    obtain ⟨hvx, hp⟩ := hpos
    have hvalue : a x = p := by simpa using hval
    rw [← hvx, hp] at hvalue
    exact ⟨v, hv, hvalue⟩
  · rintro ⟨v, hv, htrue⟩
    refine ⟨(v, true), ?_, htrue⟩
    rw [← Std.Sat.CNF.Clause.mem_literals_iff]
    simp [atLeastOneClause, positiveLiteral, hv]

/-- If the variables are pairwise distinct and at most one is true, every pairwise clause is
satisfied. -/
theorem atMostOnePairwiseClauses_satisfied_of_distinctInputs_and_atMostOneSemantics
    (a : Nat → Bool) :
    ∀ xs : List Nat, List.Pairwise (· ≠ ·) xs →
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → a x = true → a y = false) →
      ∀ c ∈ atMostOnePairwiseClauses xs, Std.Sat.CNF.Clause.eval a c = true
  | [], _, _, c, hc => by
    simp [atMostOnePairwiseClauses] at hc
  | v :: vs, hnd, h, c, hc => by
    obtain ⟨hv, hnd'⟩ := List.pairwise_cons.mp hnd
    rw [atMostOnePairwiseClauses, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      have hvw : v ≠ w := hv w hw
      have key : a v = true → a w = false := fun hav =>
        h v (by simp) w (by simp [hw]) hvw hav
      cases hav : a v
      · rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
        refine ⟨(v, false), ?_, hav⟩
        rw [← Std.Sat.CNF.Clause.mem_literals_iff]
        simp [negativeLiteral]
      · have haw := key hav
        rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
        refine ⟨(w, false), ?_, haw⟩
        rw [← Std.Sat.CNF.Clause.mem_literals_iff]
        simp [negativeLiteral]
    · refine atMostOnePairwiseClauses_satisfied_of_distinctInputs_and_atMostOneSemantics
        a vs hnd' ?_ c hc
      intro x hx y hy hxy hax
      exact h x (by simp [hx]) y (by simp [hy]) hxy hax

end Cubic.Sat.Spec
