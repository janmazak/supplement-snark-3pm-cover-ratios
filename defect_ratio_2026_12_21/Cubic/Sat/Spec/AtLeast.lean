module

public import Cubic.Sat.Spec.AtMostK
public import Cubic.Sat.Spec.AtMostOne
public import Cubic.Sat.Spec.CardinalityGroups
public import Cubic.Sat.Spec.Clauses

@[expose] public section

/-!
# At-least-k and exactly-one clause groups

C++: include/sat/cnf.hpp

This module gives pure clause specifications for `CnfBuilder::add_at_least_k` and
`CnfBuilder::add_exactly_one_sinz`, together with assignment-level semantics. At-least-k counts
positions in the input list; repeated variable identifiers therefore count repeatedly. Counter
variables are allocated from `base` by the existing at-most-k encoding.
-/

namespace Cubic.Sat.Spec

/-- C++ `CnfBuilder::add_exactly_one_sinz`: the at-least-one clause followed by the Sinz
at-most-one clauses, with counter variables beginning at `base`. -/
def exactlyOneSinzClauses (xs : List Nat) (base : Nat) :
    List (Std.Sat.CNF.Clause Nat) :=
  atLeastOneClause xs :: atMostOneSinzClauses xs base

/-- C++ `CnfBuilder::add_at_least_k`: at least `k` positions of `xs` are true, encoded as at most
`xs.length - k` false positions. If `k > xs.length`, the result is the empty clause; if `k = 0`,
there are no clauses. -/
def atLeastKLiteralClauses (threshold : Nat) (xs : List Nat) (k base : Nat) :
    List (Std.Sat.CNF.Clause Nat) :=
  if xs.length < k then [Std.Sat.CNF.Clause.empty]
  else if k = 0 then []
  else atMostKLiteralClauses threshold xs false (xs.length - k) base

/-- The number of true and false positions of `xs` sums to its length. -/
theorem falsePositionCount_add_truePositionCount_eq_length (xs : List Nat) (a : Nat → Bool) :
    xs.countP (fun v => a v == false) + xs.countP (fun v => a v) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : a x <;> simp [hx] at ih ⊢ <;> omega

/-- An assignment to variables below `base` extends to the counter variables of
`atLeastKLiteralClauses` iff at least `k` positions of `xs` are true. -/
theorem atLeastKLiteralClauses_satisfiableExtension_iff_truePositionCountAtLeast
    (threshold : Nat) (xs : List Nat) (k base : Nat) (a : Nat → Bool)
    (hxs : ∀ x ∈ xs, x < base) :
    (∃ b : Nat → Bool, (∀ v, v < base → b v = a v) ∧
      ∀ c ∈ atLeastKLiteralClauses threshold xs k base,
        Std.Sat.CNF.Clause.eval b c = true) ↔
      k ≤ xs.countP (fun v => a v) := by
  by_cases hlt : xs.length < k
  · have hcl : atLeastKLiteralClauses threshold xs k base = [Std.Sat.CNF.Clause.empty] := by
      simp [atLeastKLiteralClauses, hlt]
    have hle : xs.countP (fun v => a v) ≤ xs.length := List.countP_le_length
    constructor
    · rintro ⟨b, -, hb⟩
      have h0 := hb Std.Sat.CNF.Clause.empty (by rw [hcl]; exact List.mem_singleton_self _)
      simp at h0
    · intro hk
      omega
  · by_cases hk0 : k = 0
    · have hcl : atLeastKLiteralClauses threshold xs k base = [] := by
        simp [atLeastKLiteralClauses, hk0]
      constructor
      · intro _
        omega
      · intro _
        refine ⟨a, fun _ _ => rfl, fun c hc => ?_⟩
        rw [hcl] at hc
        exact absurd hc List.not_mem_nil
    · have hgroup := atMostKCardinalityGroup_correctForInputsBelow
        threshold xs false (xs.length - k) base hxs
      have hreal : atLeastKLiteralClauses threshold xs k base =
          (atMostKCardinalityGroup threshold xs false (xs.length - k)).clausesAtCounterBase base := by
        unfold atLeastKLiteralClauses atMostKCardinalityGroup
        rw [ite_eq_right hlt, ite_eq_right hk0]
      have hsum := falsePositionCount_add_truePositionCount_eq_length xs a
      rw [hreal]
      constructor
      · rintro ⟨b, hagree, hb⟩
        have hshadow : ∀ c ∈
            (atMostKCardinalityGroup threshold xs false (xs.length - k)).pairwiseClauses,
            Std.Sat.CNF.Clause.eval b c = true :=
          hgroup.2.2.1 base (Nat.le_refl _) b hb
        have hcount :
            (xs.map fun x => (x, false)).countP (fun l => b l.1 == l.2) ≤ xs.length - k :=
          (atMostLiteralPositionClauses_satisfied_iff_truePositionCountAtMost b _ _).mp hshadow
        rw [atMostKLiteralPositionCount_eq_inputPositionCount] at hcount
        have hcongr : xs.countP (fun v => b v == false) =
            xs.countP (fun v => a v == false) := by
          apply List.countP_congr
          intro x hx
          rw [hagree x (hxs x hx)]
        omega
      · intro hk
        have hfalse :
            (xs.map fun x => (x, false)).countP (fun l => a l.1 == l.2) ≤ xs.length - k := by
          rw [atMostKLiteralPositionCount_eq_inputPositionCount]
          omega
        have hshadow : ∀ c ∈
            (atMostKCardinalityGroup threshold xs false (xs.length - k)).pairwiseClauses,
            Std.Sat.CNF.Clause.eval a c = true :=
          (atMostLiteralPositionClauses_satisfied_iff_truePositionCountAtMost a _ _).mpr hfalse
        obtain ⟨b, hagree, hb⟩ :=
          hgroup.2.2.2 base (Nat.le_refl _) a hshadow
        exact ⟨b, hagree, hb⟩

/-- Satisfying `exactlyOneSinzClauses` under an assignment extending the input assignment is
equivalent to exactly one true input position. The statement is positional even when `xs` repeats
variable identifiers. -/
theorem exactlyOneSinzClauses_satisfiableExtension_iff_exactlyOnePositionTrue
    (xs : List Nat) (base : Nat) (a : Nat → Bool) (hxs : ∀ x ∈ xs, x < base) :
    (∃ b : Nat → Bool, (∀ v, v < base → b v = a v) ∧
      ∀ c ∈ exactlyOneSinzClauses xs base, Std.Sat.CNF.Clause.eval b c = true) ↔
      (∃ i, i < xs.length ∧ a (xs.getD i 0) = true) ∧ atMostOnePositionIsTrue a xs := by
  constructor
  · rintro ⟨b, hagree, hsat⟩
    have hone := hsat (atLeastOneClause xs) (by simp [exactlyOneSinzClauses])
    obtain ⟨x, hx, hbx⟩ := atLeastOneClause_satisfied_iff_someVariableTrue b xs |>.mp hone
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
    have hxi : xs.getD i 0 = x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hix]
      rfl
    refine ⟨⟨i, hi, ?_⟩, ?_⟩
    · change a (xs.getD i 0) = true
      rw [hxi, ← hagree x (hxs x hx)]
      exact hbx
    · have hamoB : atMostOnePositionIsTrue b xs :=
        atMostOneSinzClauses_satisfied_impliesAtMostOnePositionTrue b xs base
        (fun c hc => hsat c (by simp [exactlyOneSinzClauses, hc]))
      have hagreeInput : ∀ v ∈ xs, b v = a v := by
        intro v hv
        exact hagree v (hxs v hv)
      exact atMostOnePositionIsTrue_congr_of_assignmentsAgreeOnInputs b a xs hagreeInput hamoB
  · rintro ⟨⟨i, hi, hai⟩, hamo⟩
    obtain ⟨b, hagree, hsinz⟩ := atMostOneSinzClauses_extendPairwiseAssignment a xs base
      (fun v hv => hxs v hv) hamo
    refine ⟨b, fun v hv => hagree v (Or.inl hv), ?_⟩
    intro c hc
    rw [exactlyOneSinzClauses, List.mem_cons] at hc
    rcases hc with hc | hc
    · subst c
      apply (atLeastOneClause_satisfied_iff_someVariableTrue b xs).mpr
      have hget : xs.getD i 0 = xs[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      refine ⟨xs.getD i 0, ?_, ?_⟩
      · rw [hget]
        exact List.getElem_mem hi
      · have hbval : b (xs.getD i 0) = true := by
          rw [hagree (xs.getD i 0) (Or.inl (hxs _ (by rw [hget]; exact List.getElem_mem hi)))]
          exact hai
        exact hbval
    · exact hsinz c hc

end Cubic.Sat.Spec
