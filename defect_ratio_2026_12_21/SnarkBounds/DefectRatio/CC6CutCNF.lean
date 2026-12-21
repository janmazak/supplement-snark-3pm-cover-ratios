module

public import Cubic.Sat.Spec.Xor
public import Cubic.Sat.Spec.AtLeast
public import Cubic.Sat.Spec.AtMostK
public import Cubic.Sat.Spec.CardinalityGroups

@[expose] public section

/-!
# Shore assignments for the CC6 cut CNFs

The variables `0 .. n-1` record shore membership and `n .. n+m-1` record
crossing of the ordered edge list.  The counter clauses use disjoint ranges
after these primary variables.  The endpoint list records dangling edges by
their owner vertex, so repeated owners are counted with multiplicity.
-/

namespace SnarkBounds.DefectRatio

open Cubic.Sat.Spec

/-- Variables for an ordered edge list and a list of dangling-edge owners. -/
def cc6CutBoundaryInputs (n : Nat) (ends : List (Fin n × Fin n))
    (danglingOwners : List (Fin n)) : List Nat :=
  (List.range ends.length).map (fun i => n + i) ++ danglingOwners.map Fin.val

/-- Edge crossing variables are the second block of primary variables. -/
def cc6CutXorRows (n : Nat) (ends : List (Fin n × Fin n)) :
    List (Std.Sat.CNF.Clause Nat) :=
  (List.range ends.length).flatMap fun i =>
    match ends[i]? with
    | none => []
    | some e => xorDefinitionClauses e.1.val e.2.val (n + i)

/-- Shore-size clauses, with counter variables beginning at `base`. -/
def cc6CutShoreRows (n base : Nat) : List (Std.Sat.CNF.Clause Nat) :=
  atLeastKLiteralClauses 8 (List.range n) 6 base

/-- Boundary clauses, with the supplied threshold and counter start. -/
def cc6CutBoundaryRows (n : Nat) (ends : List (Fin n × Fin n))
    (danglingOwners : List (Fin n)) (base : Nat) :
    List (Std.Sat.CNF.Clause Nat) :=
  atMostKLiteralClauses 8 (cc6CutBoundaryInputs n ends danglingOwners) true 5 base

/-- The first unused variable after the boundary counter. -/
def cc6CutAfterBoundary (n : Nat) (ends : List (Fin n × Fin n))
    (danglingOwners : List (Fin n)) : Nat :=
  n + ends.length + atMostKLiteralAuxiliaryVariableCount 8
    (cc6CutBoundaryInputs n ends danglingOwners) 5

/-- The first unused variable after the shore counter. -/
def cc6CutAfterShore (n : Nat) (ends : List (Fin n × Fin n))
    (danglingOwners : List (Fin n)) : Nat :=
  cc6CutAfterBoundary n ends danglingOwners +
    atMostKLiteralAuxiliaryVariableCount 8 (List.range n) (n - 6)

/-- Total clauses for a shore cut query. `requireComplement` adds the second
at-least-six constraint on the complement, using another disjoint counter. -/
def cc6CutRows (n : Nat) (ends : List (Fin n × Fin n))
    (danglingOwners : List (Fin n)) (requireComplement : Bool) :
    List (Std.Sat.CNF.Clause Nat) :=
  cc6CutXorRows n ends ++
    cc6CutBoundaryRows n ends danglingOwners (n + ends.length) ++
    cc6CutShoreRows n (cc6CutAfterBoundary n ends danglingOwners) ++
    if requireComplement then
      atMostKLiteralClauses 8 (List.range n) true (n - 6)
        (cc6CutAfterShore n ends danglingOwners)
    else []

/-- The primary shore assignment and its exact edge-crossing bits. -/
def cc6CutPrimaryAssignment (n : Nat) (ends : List (Fin n × Fin n))
    (shore : Finset (Fin n)) (v : Nat) : Bool :=
  if hv : v < n then decide ((⟨v, hv⟩ : Fin n) ∈ shore)
  else if v - n < ends.length then
    match ends[v - n]? with
    | none => false
    | some e => decide ((e.1 ∈ shore) != (e.2 ∈ shore))
  else false

/-- The chosen primary assignment satisfies all edge-XOR rows. -/
theorem cc6CutPrimary_satisfiesXorRows (n : Nat)
    (ends : List (Fin n × Fin n)) (shore : Finset (Fin n)) :
    ∀ c ∈ cc6CutXorRows n ends,
      Std.Sat.CNF.Clause.eval (cc6CutPrimaryAssignment n ends shore) c = true := by
  intro c hc
  unfold cc6CutXorRows at hc
  obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hc
  have hiEnds : i < ends.length := by simpa using hi
  rw [List.getElem?_eq_getElem hiEnds] at hmem
  have hx : cc6CutPrimaryAssignment n ends shore (ends[i].1.val) =
      decide (ends[i].1 ∈ shore) := by
    simp [cc6CutPrimaryAssignment]
  have hy : cc6CutPrimaryAssignment n ends shore (ends[i].2.val) =
      decide (ends[i].2 ∈ shore) := by
    simp [cc6CutPrimaryAssignment]
  have hz : cc6CutPrimaryAssignment n ends shore (n + i) =
      decide ((ends[i].1 ∈ shore) != (ends[i].2 ∈ shore)) := by
    simp [cc6CutPrimaryAssignment, hiEnds]
  have hmem' : c ∈ xorDefinitionClauses ends[i].1.val ends[i].2.val (n + i) := by
    simpa [List.getElem?_eq_getElem hiEnds] using hmem
  have hxor := (xorDefinitionClauses_eval_iff (cc6CutPrimaryAssignment n ends shore)
    ends[i].1.val ends[i].2.val (n + i)).2 (by
      have hrel : decide ((decide (ends[i].1 ∈ shore) !=
          decide (ends[i].2 ∈ shore)) = true) =
          (decide (ends[i].1 ∈ shore) != decide (ends[i].2 ∈ shore)) := by
        by_cases h1 : ends[i].1 ∈ shore <;> by_cases h2 : ends[i].2 ∈ shore <;>
          simp [h1, h2]
      simpa [hx, hy, hz] using hrel)
  exact hxor c hmem'

/-- Variables in one XOR definition are among its three input variables. -/
theorem xorDefinitionClauses_variablesBelow (p q r bound : Nat)
    (hp : p < bound) (hq : q < bound) (hr : r < bound) :
    ∀ c ∈ xorDefinitionClauses p q r, ∀ l ∈ c, l.1 < bound := by
  intro c hc l hl
  simp only [xorDefinitionClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with hc | hc | hc | hc <;> subst c
  all_goals
    simp only [← Std.Sat.CNF.Clause.mem_literals_iff,
      Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> assumption

/-- Every XOR row mentions only primary variables. -/
theorem cc6CutXorRows_variables_lt_primary (n : Nat)
    (ends : List (Fin n × Fin n)) :
    ∀ c ∈ cc6CutXorRows n ends, ∀ l ∈ c, l.1 < n + ends.length := by
  intro c hc l hl
  unfold cc6CutXorRows at hc
  obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hc
  have hiEnds : i < ends.length := by simpa using hi
  have hmem' : c ∈ xorDefinitionClauses ends[i].1.val ends[i].2.val (n + i) := by
    simpa [List.getElem?_eq_getElem hiEnds] using hmem
  exact xorDefinitionClauses_variablesBelow _ _ _ _ (by omega) (by omega) (by omega)
    c hmem' l hl

/-- Every list used by a cut boundary counter refers only to the primary variables. -/
theorem cc6CutBoundaryInputs_lt_primary (n : Nat) (ends : List (Fin n × Fin n))
    (danglingOwners : List (Fin n)) :
    ∀ x ∈ cc6CutBoundaryInputs n ends danglingOwners, x < n + ends.length := by
  intro x hx
  unfold cc6CutBoundaryInputs at hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' : i < ends.length := by simpa using hi
    omega
  · rw [List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    omega

/-- From a concrete shore of size at least six, extend its membership
assignment to satisfy the corresponding checked lower-bound counter. -/
theorem cc6CutShoreCounter_extension (n base : Nat) (hnbase : n ≤ base)
    (assignment : Nat → Bool)
    (hshore : 6 ≤ (List.range n).countP assignment) :
    ∃ a : Nat → Bool,
      (∀ v, v < base → a v = assignment v) ∧
      ∀ c ∈ cc6CutShoreRows n base,
        Std.Sat.CNF.Clause.eval a c = true := by
  have hxs : ∀ x ∈ List.range n, x < base := by
    intro x hx
    simp only [List.mem_range] at hx
    exact lt_of_lt_of_le hx hnbase
  have hex := atLeastKLiteralClauses_satisfiableExtension_iff_truePositionCountAtLeast
    8 (List.range n) 6 base assignment hxs
  have hcount : 6 ≤ (List.range n).countP assignment := hshore
  obtain ⟨a, ha, hrows⟩ := hex.mpr hcount
  refine ⟨a, ?_, ?_⟩
  · exact ha
  · simpa [cc6CutShoreRows] using hrows

/-- A primary assignment with at most five true boundary inputs extends across the checked
at-most-five counter block. -/
theorem cc6CutBoundaryCounter_extension (n : Nat)
    (ends : List (Fin n × Fin n)) (danglingOwners : List (Fin n))
    (assignment : Nat → Bool)
    (hcount : (cc6CutBoundaryInputs n ends danglingOwners).countP assignment ≤ 5) :
    ∃ a : Nat → Bool,
      (∀ v, v < n + ends.length → a v = assignment v) ∧
      ∀ c ∈ cc6CutBoundaryRows n ends danglingOwners (n + ends.length),
        Std.Sat.CNF.Clause.eval a c = true := by
  let xs := cc6CutBoundaryInputs n ends danglingOwners
  let G := atMostKCardinalityGroup 8 xs true 5
  have hxs : ∀ x ∈ xs, x < n + ends.length :=
    cc6CutBoundaryInputs_lt_primary n ends danglingOwners
  have hG := atMostKCardinalityGroup_correctForInputsBelow 8 xs true 5
    (n + ends.length) hxs
  have hpair : ∀ c ∈ G.pairwiseClauses,
      Std.Sat.CNF.Clause.eval assignment c = true := by
    change ∀ c ∈ atMostLiteralPositionClauses (xs.map fun x => (x, true)) 5,
      Std.Sat.CNF.Clause.eval assignment c = true
    have hcount' : (xs.map fun x => (x, true)).countP
        (fun l => assignment l.1 == l.2) ≤ 5 := by
      rw [atMostKLiteralPositionCount_eq_inputPositionCount]
      exact hcount
    exact (atMostLiteralPositionClauses_satisfied_iff_truePositionCountAtMost
      assignment (xs.map fun x => (x, true)) 5).mpr hcount'
  obtain ⟨a, ha, hrows⟩ := hG.2.2.2 (n + ends.length) (Nat.le_refl _) assignment hpair
  refine ⟨a, ha, ?_⟩
  simpa [cc6CutBoundaryRows, xs, G, atMostKCardinalityGroup] using hrows

/-- Variables of boundary-counter rows stay below the end of their allocated block. -/
theorem cc6CutBoundaryRows_variables_lt_afterBoundary (n : Nat)
    (ends : List (Fin n × Fin n)) (danglingOwners : List (Fin n)) :
    ∀ c ∈ cc6CutBoundaryRows n ends danglingOwners (n + ends.length),
      ∀ l ∈ c, l.1 < cc6CutAfterBoundary n ends danglingOwners := by
  intro c hc l hl
  have hG := atMostKCardinalityGroup_correctForInputsBelow 8
    (cc6CutBoundaryInputs n ends danglingOwners) true 5 (n + ends.length)
    (cc6CutBoundaryInputs_lt_primary n ends danglingOwners)
  have h := hG.2.1 (n + ends.length) (Nat.le_refl _) c hc l hl
  rcases h with h | ⟨_, h⟩
  · unfold cc6CutAfterBoundary
    omega
  · simpa [cc6CutBoundaryRows, cc6CutAfterBoundary,
      atMostKLiteralAuxiliaryVariableCount, atMostKCardinalityGroup] using h

/-- Variables in the shore lower-bound counter stay below the next free block. -/
theorem cc6CutShoreRows_variables_lt_afterShore (n base : Nat) (hSix : 6 ≤ n) (hnbase : n ≤ base) :
    ∀ c ∈ cc6CutShoreRows n base, ∀ l ∈ c,
      l.1 < base + atMostKLiteralAuxiliaryVariableCount 8 (List.range n) (n - 6) := by
  intro c hc l hl
  have hxs : ∀ x ∈ List.range n, x < n := by
    intro x hx
    exact List.mem_range.mp hx
  have hG := atMostKCardinalityGroup_correctForInputsBelow 8
    (List.range n) false (n - 6) n hxs
  have hreal : cc6CutShoreRows n base =
      (atMostKCardinalityGroup 8 (List.range n) false (n - 6)).clausesAtCounterBase base := by
    have h1 : ¬ n < 6 := by omega
    unfold cc6CutShoreRows atLeastKLiteralClauses atMostKCardinalityGroup
    simp [List.length_range, h1]
  rw [hreal] at hc
  have h := hG.2.1 base hnbase c hc l hl
  rcases h with h | ⟨_, h⟩
  · omega
  · simpa [atMostKCardinalityGroup] using h

/-- Variables in every row before the optional complement counter stay below its base. -/
theorem cc6CutFalseRows_variables_lt_afterShore (n : Nat)
    (ends : List (Fin n × Fin n)) (danglingOwners : List (Fin n))
    (hSix : 6 ≤ n) :
    ∀ c ∈ cc6CutRows n ends danglingOwners false, ∀ l ∈ c,
      l.1 < cc6CutAfterShore n ends danglingOwners := by
  intro c hc l hl
  have hmem : c ∈ cc6CutXorRows n ends ∨
      c ∈ cc6CutBoundaryRows n ends danglingOwners (n + ends.length) ∨
      c ∈ cc6CutShoreRows n (cc6CutAfterBoundary n ends danglingOwners) := by
    simpa [cc6CutRows] using hc
  rcases hmem with hxor | hboundary | hshore
  · have h := cc6CutXorRows_variables_lt_primary n ends c hxor l hl
    unfold cc6CutAfterShore cc6CutAfterBoundary
    omega
  · have h := cc6CutBoundaryRows_variables_lt_afterBoundary n ends danglingOwners c hboundary l hl
    unfold cc6CutAfterShore at *
    omega
  · have hbase : n ≤ cc6CutAfterBoundary n ends danglingOwners := by
      unfold cc6CutAfterBoundary
      omega
    have h := cc6CutShoreRows_variables_lt_afterShore n
      (cc6CutAfterBoundary n ends danglingOwners) hSix hbase c hshore l hl
    simpa [cc6CutAfterShore] using h

/-- A membership assignment with at most `n-6` true positions extends across the checked
complement-size counter. -/
theorem cc6CutComplementCounter_extension (n base : Nat) (hnbase : n ≤ base)
    (assignment : Nat → Bool)
    (hcount : (List.range n).countP assignment ≤ n - 6) :
    ∃ a : Nat → Bool,
      (∀ v, v < base → a v = assignment v) ∧
      ∀ c ∈ atMostKLiteralClauses 8 (List.range n) true (n - 6) base,
        Std.Sat.CNF.Clause.eval a c = true := by
  let xs := List.range n
  let k := n - 6
  let G := atMostKCardinalityGroup 8 xs true k
  have hxs : ∀ x ∈ xs, x < base := by
    intro x hx
    exact lt_of_lt_of_le (List.mem_range.mp hx) hnbase
  have hG := atMostKCardinalityGroup_correctForInputsBelow 8 xs true k base hxs
  have hpair : ∀ c ∈ G.pairwiseClauses,
      Std.Sat.CNF.Clause.eval assignment c = true := by
    change ∀ c ∈ atMostLiteralPositionClauses (xs.map fun x => (x, true)) k,
      Std.Sat.CNF.Clause.eval assignment c = true
    have hcount' : (xs.map fun x => (x, true)).countP
        (fun l => assignment l.1 == l.2) ≤ k := by
      rw [atMostKLiteralPositionCount_eq_inputPositionCount]
      exact hcount
    exact (atMostLiteralPositionClauses_satisfied_iff_truePositionCountAtMost
      assignment (xs.map fun x => (x, true)) k).mpr hcount'
  obtain ⟨a, ha, hrows⟩ := hG.2.2.2 base (Nat.le_refl _) assignment hpair
  refine ⟨a, ha, ?_⟩
  simpa [xs, G, atMostKCardinalityGroup] using hrows

/-- A fixed finite template shore predicate. The boundary count uses the cut-XOR bits
and counts dangling occurrences with multiplicity. -/
def cc6CutBadShore (n : Nat) (ends : List (Fin n × Fin n))
    (danglingOwners : List (Fin n)) (shore : Finset (Fin n)) : Prop :=
  6 ≤ shore.card ∧
    6 ≤ (List.range n).countP (cc6CutPrimaryAssignment n ends shore) ∧
    (cc6CutBoundaryInputs n ends danglingOwners).countP
      (cc6CutPrimaryAssignment n ends shore) ≤ 5

/-- A bad shore extends to a satisfying assignment of the exact cut CNF rows. -/
theorem cc6CutRows_satisfiable_of_badShore
    (n : Nat) (ends : List (Fin n × Fin n)) (danglingOwners : List (Fin n))
    (shore : Finset (Fin n))
    (hbad : cc6CutBadShore n ends danglingOwners shore) :
    ∃ a : Nat → Bool,
      ∀ c ∈ cc6CutRows n ends danglingOwners false,
        Std.Sat.CNF.Clause.eval a c = true := by
  rcases hbad with ⟨_, hshore, hboundary⟩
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
  refine ⟨a, ?_⟩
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

end SnarkBounds.DefectRatio
