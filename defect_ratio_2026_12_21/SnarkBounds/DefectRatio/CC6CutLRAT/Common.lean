import SnarkBounds.DefectRatio.CC6CutReflection
import SnarkBounds.CC6FreeRow.RowClosure

/-!
# Shared DIMACS bridge for the CC6 template cut CNFs

Ordinary (non-module) file: the kernel must unfold the Std `Clause` constructors, which module
files do not expose. `dimacsRows n ends owners closed` is the DIMACS view of `cc6CutRows`, with
variable `v` written as `v + 1`. `cut_bound_open` and `cut_bound_closed` turn the unsatisfiability
of the DIMACS rows into the template bound for a shore (closure: with complement at least six).
-/

namespace SnarkBounds.DefectRatio.CC6CutLRAT

open SnarkBounds.DefectRatio Finset Cubic.Sat.Spec

/-- DIMACS literal of a CNF literal: variable `i` becomes `i + 1`. -/
def dimacsLit (l : Nat × Bool) : Int :=
  if l.2 then (l.1 : Int) + 1 else -((l.1 : Int) + 1)

/-- DIMACS row of a clause. -/
def dimacsRow (c : Std.Sat.CNF.Clause Nat) : List Int :=
  c.literals.map dimacsLit

/-- DIMACS rows of the cut CNF `cc6CutRows`; `closed` selects the complement counter. -/
def dimacsRows (n : Nat) (ends : List (Fin n × Fin n)) (owners : List (Fin n)) (closed : Bool) :
    List (List Int) :=
  (cc6CutRows n ends owners closed).map dimacsRow

/-- A Boolean evaluation of the cut rows gives a satisfying assignment of their DIMACS rows. -/
theorem sat_dimacsRows_of_eval {n : Nat} (ends : List (Fin n × Fin n)) (owners : List (Fin n))
    (closed : Bool) (a : Nat → Bool)
    (ha : ∀ c ∈ cc6CutRows n ends owners closed, Std.Sat.CNF.Clause.eval a c = true) :
    SnarkBounds.CC6PairedSymbreak.Sat (dimacsRows n ends owners closed) (fun w => a (w - 1)) := by
  intro C hC
  unfold dimacsRows at hC
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
  have hev : c.literals.any (fun q => a q.1 == q.2) = true := by
    have h := ha c hc
    unfold Std.Sat.CNF.Clause.eval at h
    exact h
  obtain ⟨⟨i, p⟩, hmem, hval⟩ := List.any_eq_true.mp hev
  refine ⟨dimacsLit (i, p), ?_, ?_⟩
  · unfold dimacsRow
    exact List.mem_map.mpr ⟨(i, p), by simpa [Std.Sat.CNF.Clause.literals] using hmem, rfl⟩
  · cases p
    · have hi : a i = false := by simpa using hval
      right
      simp [dimacsLit, hi]
      omega
    · have hi : a i = true := by simpa using hval
      left
      simp [dimacsLit, hi]

/-- A bad shore whose complement has at least six vertices extends to an assignment of the
closure CNF `cc6CutRows n ends owners true`. The open part is the construction of
`cc6CutRows_satisfiable_of_badShore`; the complement counter is added on top of it. -/
theorem cc6CutRows_satisfiable_of_badShore_closed
    (n : Nat) (ends : List (Fin n × Fin n)) (danglingOwners : List (Fin n))
    (shore : Finset (Fin n))
    (hbad : cc6CutBadShore n ends danglingOwners shore)
    (hcomp : 6 ≤ (univ \ shore).card) :
    ∃ a : Nat → Bool,
      ∀ c ∈ cc6CutRows n ends danglingOwners true, Std.Sat.CNF.Clause.eval a c = true := by
  rcases hbad with ⟨hS6, hshore, hboundary⟩
  have hn6 : 6 ≤ n := by
    have := Finset.card_le_univ shore
    simp only [Fintype.card_fin] at this
    omega
  let f := cc6CutPrimaryAssignment n ends shore
  obtain ⟨b, hbAgree, hbBoundary⟩ :=
    cc6CutBoundaryCounter_extension n ends danglingOwners f hboundary
  have hbXor : ∀ c ∈ cc6CutXorRows n ends,
      Std.Sat.CNF.Clause.eval b c = true := by
    intro c hc
    rw [clauseEvaluation_congr_of_assignmentsAgreeOnVariables b f c
      (fun v => v < n + ends.length)
      (cc6CutXorRows_variables_lt_primary n ends c hc)
      (fun v hv => hbAgree v hv)]
    exact cc6CutPrimary_satisfiesXorRows n ends shore c hc
  have hshoreB : 6 ≤ (List.range n).countP b := by
    calc
      6 ≤ (List.range n).countP f := hshore
      _ = (List.range n).countP b := by
        apply List.countP_congr
        intro v hv
        simp only [List.mem_range] at hv
        simp [hbAgree v (by omega)]
  have hbase : n ≤ cc6CutAfterBoundary n ends danglingOwners := by
    unfold cc6CutAfterBoundary
    omega
  obtain ⟨a, haAgree, haShore⟩ :=
    cc6CutShoreCounter_extension n (cc6CutAfterBoundary n ends danglingOwners)
      hbase b hshoreB
  have haPrimary : ∀ v, v < n + ends.length → a v = f v := by
    intro v hv
    calc
      a v = b v := haAgree v (by
        have hle : n + ends.length ≤ cc6CutAfterBoundary n ends danglingOwners := by
          unfold cc6CutAfterBoundary
          omega
        omega)
      _ = f v := hbAgree v hv
  have hG := atMostKCardinalityGroup_correctForInputsBelow 8
    (cc6CutBoundaryInputs n ends danglingOwners) true 5 (n + ends.length)
    (cc6CutBoundaryInputs_lt_primary n ends danglingOwners)
  have haBoundary : ∀ c ∈ cc6CutBoundaryRows n ends danglingOwners (n + ends.length),
      Std.Sat.CNF.Clause.eval a c = true := by
    intro c hc
    have hvars : ∀ l ∈ c, l.1 < cc6CutAfterBoundary n ends danglingOwners := by
      intro l hl
      have h := hG.2.1 (n + ends.length) (Nat.le_refl _) c hc l hl
      rcases h with h | ⟨_, h⟩
      · unfold cc6CutAfterBoundary
        omega
      · simpa [cc6CutBoundaryRows, cc6CutAfterBoundary,
          atMostKLiteralAuxiliaryVariableCount, atMostKCardinalityGroup] using h
    rw [clauseEvaluation_congr_of_assignmentsAgreeOnVariables a b c
      (fun v => v < cc6CutAfterBoundary n ends danglingOwners) hvars
      (fun v hv => haAgree v hv)]
    exact hbBoundary c hc
  have hOpen : ∀ c ∈ cc6CutRows n ends danglingOwners false,
      Std.Sat.CNF.Clause.eval a c = true := by
    intro c hc
    have hmem : c ∈ cc6CutXorRows n ends ∨
        c ∈ cc6CutBoundaryRows n ends danglingOwners (n + ends.length) ∨
        c ∈ cc6CutShoreRows n (cc6CutAfterBoundary n ends danglingOwners) := by
      simpa [cc6CutRows] using hc
    rcases hmem with hxor | hboundary | hshoreRow
    · have hvars := cc6CutXorRows_variables_lt_primary n ends c hxor
      rw [clauseEvaluation_congr_of_assignmentsAgreeOnVariables a f c
        (fun v => v < n + ends.length) hvars haPrimary]
      exact cc6CutPrimary_satisfiesXorRows n ends shore c hxor
    · exact haBoundary c hboundary
    · exact haShore c hshoreRow
  -- complement counter: the primary count of `a` is the shore size, at most `n - 6`
  have hSmall : (List.range n).countP a ≤ n - 6 := by
    have hcnt : (List.range n).countP a = (List.range n).countP f := by
      apply List.countP_congr
      intro v hv
      simp only [List.mem_range] at hv
      simp [haPrimary v (by omega)]
    have hsum : (univ \ shore).card + shore.card = n := by
      have h := Finset.card_sdiff_add_card_eq_card (subset_univ shore)
      simpa using h
    rw [hcnt, cc6_cutPrimary_shoreCount]
    omega
  have hcBase : n ≤ cc6CutAfterShore n ends danglingOwners := by
    unfold cc6CutAfterShore cc6CutAfterBoundary
    omega
  obtain ⟨c, hcAgree, hcComp⟩ :=
    cc6CutComplementCounter_extension n (cc6CutAfterShore n ends danglingOwners) hcBase a hSmall
  refine ⟨c, ?_⟩
  intro cl hcl
  have hsplit : cl ∈ cc6CutRows n ends danglingOwners false ∨
      cl ∈ atMostKLiteralClauses 8 (List.range n) true (n - 6)
        (cc6CutAfterShore n ends danglingOwners) := by
    unfold cc6CutRows at hcl ⊢
    simp only [List.mem_append, ite_true, Bool.false_eq_true, ite_false] at hcl ⊢
    tauto
  rcases hsplit with hopen | hcompl
  · have hvars := cc6CutFalseRows_variables_lt_afterShore n ends danglingOwners (by omega) cl hopen
    rw [clauseEvaluation_congr_of_assignmentsAgreeOnVariables c a cl
      (fun v => v < cc6CutAfterShore n ends danglingOwners) hvars hcAgree]
    exact hOpen cl hopen
  · exact hcComp cl hcompl

/-- Open template bound: if the DIMACS rows of the strip CNF are unsatisfiable, every shore of at
least six vertices has at least six crossing links and selected dangling edges. -/
theorem cut_bound_open {n : Nat} (ends : List (Fin n × Fin n)) (owners : List (Fin n))
    (hunsat : ¬ ∃ b : Nat → Bool,
      SnarkBounds.CC6PairedSymbreak.Sat (dimacsRows n ends owners false) b)
    (S : Finset (Fin n)) (hS : 6 ≤ S.card) :
    6 ≤ cc6TemplateBoundary ends owners S := by
  by_contra hlt
  have hB : cc6TemplateBoundary ends owners S ≤ 5 := by omega
  obtain ⟨a, ha⟩ := cc6CutRows_satisfiable_of_badShore _ _ _ S
    (cc6_cutBadShore_of_template _ _ S hS hB)
  exact hunsat ⟨fun w => a (w - 1), sat_dimacsRows_of_eval _ _ false a ha⟩

/-- Closure template bound: if the DIMACS rows of the closure CNF are unsatisfiable, every shore
with at least six vertices and at least six vertices in its complement has at least six
crossing links and selected dangling edges. -/
theorem cut_bound_closed {n : Nat} (ends : List (Fin n × Fin n)) (owners : List (Fin n))
    (hunsat : ¬ ∃ b : Nat → Bool,
      SnarkBounds.CC6PairedSymbreak.Sat (dimacsRows n ends owners true) b)
    (S : Finset (Fin n)) (hS : 6 ≤ S.card) (hc : 6 ≤ (univ \ S).card) :
    6 ≤ cc6TemplateBoundary ends owners S := by
  by_contra hlt
  have hB : cc6TemplateBoundary ends owners S ≤ 5 := by omega
  obtain ⟨a, ha⟩ := cc6CutRows_satisfiable_of_badShore_closed _ _ _ S
    (cc6_cutBadShore_of_template _ _ S hS hB) hc
  exact hunsat ⟨fun w => a (w - 1), sat_dimacsRows_of_eval _ _ true a ha⟩

end SnarkBounds.DefectRatio.CC6CutLRAT
