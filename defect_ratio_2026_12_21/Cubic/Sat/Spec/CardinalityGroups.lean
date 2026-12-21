module

public import Cubic.Sat.Spec.AtMostOneThreshold
public import Cubic.Sat.Spec.Cardinality
public import Cubic.Sat.Spec.AtMostK

@[expose] public section

/-!
# Cardinality groups with counters

A cardinality group pairs a family of clauses using an allocated counter block with a pairwise
constraint over input variables. For a list of groups, counter blocks are consecutive. The main
result proves that replacing the counter clauses by pairwise clauses preserves satisfiability when
all input variables lie below the counter base.
-/

namespace Cubic.Sat.Spec

/-- A cardinality group pairs clauses parameterized by a counter base with their pairwise shadow
and the number of allocated counter variables. -/
structure CardinalityGroup where
  clausesAtCounterBase : Nat → List (Std.Sat.CNF.Clause Nat)
  pairwiseClauses : List (Std.Sat.CNF.Clause Nat)
  auxiliaryVariableCount : Nat

/-- Inputs are below `B`; counter clauses mention only those inputs or their allocated block, imply
the pairwise clauses, and every satisfying pairwise assignment extends to the counter clauses. -/
def CardinalityGroup.CorrectForInputsBelow (g : CardinalityGroup) (B : Nat) : Prop :=
  (∀ c ∈ g.pairwiseClauses, ∀ l ∈ c, l.1 < B) ∧
  (∀ β, B ≤ β → ∀ c ∈ g.clausesAtCounterBase β, ∀ l ∈ c, l.1 < B ∨ (β ≤ l.1 ∧ l.1 < β + g.auxiliaryVariableCount)) ∧
  (∀ β, B ≤ β → ∀ b : Nat → Bool, (∀ c ∈ g.clausesAtCounterBase β, Std.Sat.CNF.Clause.eval b c = true) →
      ∀ c ∈ g.pairwiseClauses, Std.Sat.CNF.Clause.eval b c = true) ∧
  (∀ β, B ≤ β → ∀ a : Nat → Bool, (∀ c ∈ g.pairwiseClauses, Std.Sat.CNF.Clause.eval a c = true) →
      ∃ b : Nat → Bool, (∀ v, v < β → b v = a v) ∧ ∀ c ∈ g.clausesAtCounterBase β, Std.Sat.CNF.Clause.eval b c = true)

/-- Counter clauses for a list of groups, allocating blocks consecutively from `β`. -/
def cardinalityGroupsClausesAtCounterBase : List CardinalityGroup → Nat → List (Std.Sat.CNF.Clause Nat)
  | [], _ => []
  | g :: gs, β => g.clausesAtCounterBase β ++ cardinalityGroupsClausesAtCounterBase gs (β + g.auxiliaryVariableCount)

/-- The pairwise clauses of a list of groups. -/
def pairwiseCardinalityGroupsClauses (gs : List CardinalityGroup) : List (Std.Sat.CNF.Clause Nat) :=
  gs.flatMap CardinalityGroup.pairwiseClauses

/-- The number of counters of a list of groups. -/
def cardinalityGroupsAuxiliaryVariableCount : List CardinalityGroup → Nat
  | [] => 0
  | g :: gs => g.auxiliaryVariableCount + cardinalityGroupsAuxiliaryVariableCount gs

theorem cardinalityGroupsClausesAtCounterBase_cons (g : CardinalityGroup) (gs : List CardinalityGroup) (β : Nat) :
    cardinalityGroupsClausesAtCounterBase (g :: gs) β = g.clausesAtCounterBase β ++ cardinalityGroupsClausesAtCounterBase gs (β + g.auxiliaryVariableCount) := rfl

theorem pairwiseCardinalityGroupsClauses_cons (g : CardinalityGroup) (gs : List CardinalityGroup) :
    pairwiseCardinalityGroupsClauses (g :: gs) = g.pairwiseClauses ++ pairwiseCardinalityGroupsClauses gs := by
  unfold pairwiseCardinalityGroupsClauses
  rw [List.flatMap_cons]

/-- Literals in the counter clauses are input variables below `B` or counters in
`[β, β + cardinalityGroupsAuxiliaryVariableCount gs)`. -/
theorem cardinalityGroupsClausesAtCounterBase_variableBounds : ∀ (gs : List CardinalityGroup) (B β : Nat), (∀ g ∈ gs, g.CorrectForInputsBelow B) → B ≤ β →
    ∀ c ∈ cardinalityGroupsClausesAtCounterBase gs β, ∀ l ∈ c, l.1 < B ∨ (β ≤ l.1 ∧ l.1 < β + cardinalityGroupsAuxiliaryVariableCount gs)
  | [], _, _, _, _, c, hc => by simp [cardinalityGroupsClausesAtCounterBase] at hc
  | g :: gs, B, β, hgs, hB, c, hc => by
    rw [cardinalityGroupsClausesAtCounterBase_cons, List.mem_append] at hc
    have hg := hgs g (List.mem_cons_self ..)
    have hgs' : ∀ g' ∈ gs, g'.CorrectForInputsBelow B := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    intro l hl
    rcases hc with hc | hc
    · rcases hg.2.1 β hB c hc l hl with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, ?_⟩
        simp only [cardinalityGroupsAuxiliaryVariableCount]
        omega
    · rcases cardinalityGroupsClausesAtCounterBase_variableBounds gs B (β + g.auxiliaryVariableCount) hgs' (by omega) c hc l hl with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨by omega, ?_⟩
        simp only [cardinalityGroupsAuxiliaryVariableCount]
        omega

/-- Satisfying all counter clauses implies satisfaction of all pairwise clauses. -/
theorem cardinalityGroupsShadowSound : ∀ (gs : List CardinalityGroup) (B β : Nat), (∀ g ∈ gs, g.CorrectForInputsBelow B) → B ≤ β →
    ∀ b : Nat → Bool, (∀ c ∈ cardinalityGroupsClausesAtCounterBase gs β, Std.Sat.CNF.Clause.eval b c = true) →
      ∀ c ∈ pairwiseCardinalityGroupsClauses gs, Std.Sat.CNF.Clause.eval b c = true
  | [], _, _, _, _, _, _, c, hc => by simp [pairwiseCardinalityGroupsClauses] at hc
  | g :: gs, B, β, hgs, hB, b, hb, c, hc => by
    rw [pairwiseCardinalityGroupsClauses_cons, List.mem_append] at hc
    have hg := hgs g (List.mem_cons_self ..)
    have hgs' : ∀ g' ∈ gs, g'.CorrectForInputsBelow B := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    rcases hc with hc | hc
    · exact hg.2.2.1 β hB b (fun c' hc' => hb c' (List.mem_append_left _ hc')) c hc
    · exact cardinalityGroupsShadowSound gs B (β + g.auxiliaryVariableCount) hgs' (by omega) b
        (fun c' hc' => hb c' (List.mem_append_right _ hc')) c hc

/-- Every satisfying assignment of the pairwise clauses extends, agreeing below `β`, to the counter
clauses. -/
theorem cardinalityGroupsRealExtension : ∀ (gs : List CardinalityGroup) (B β : Nat), (∀ g ∈ gs, g.CorrectForInputsBelow B) → B ≤ β →
    ∀ a : Nat → Bool, (∀ c ∈ pairwiseCardinalityGroupsClauses gs, Std.Sat.CNF.Clause.eval a c = true) →
      ∃ b : Nat → Bool, (∀ v, v < β → b v = a v) ∧
        ∀ c ∈ cardinalityGroupsClausesAtCounterBase gs β, Std.Sat.CNF.Clause.eval b c = true
  | [], _, _, _, _, a, _ => ⟨a, fun _ _ => rfl, by simp [cardinalityGroupsClausesAtCounterBase]⟩
  | g :: gs, B, β, hgs, hB, a, ha => by
    have hg := hgs g (List.mem_cons_self ..)
    have hgs' : ∀ g' ∈ gs, g'.CorrectForInputsBelow B := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    have ha' : ∀ c ∈ pairwiseCardinalityGroupsClauses gs, Std.Sat.CNF.Clause.eval a c = true :=
      fun c hc => ha c (by rw [pairwiseCardinalityGroupsClauses_cons]; exact List.mem_append_right _ hc)
    have ha0 : ∀ c ∈ g.pairwiseClauses, Std.Sat.CNF.Clause.eval a c = true :=
      fun c hc => ha c (by rw [pairwiseCardinalityGroupsClauses_cons]; exact List.mem_append_left _ hc)
    obtain ⟨bt, hbt, hbtr⟩ := cardinalityGroupsRealExtension gs B (β + g.auxiliaryVariableCount) hgs' (by omega) a ha'
    -- the head pairwiseClauses only mentions inputs below `B <= β`, where `bt` agrees with `a`
    have hsh : ∀ c ∈ g.pairwiseClauses, Std.Sat.CNF.Clause.eval bt c = true := by
      intro c hc
      rw [← clauseEvaluation_congr_of_assignmentsAgreeOnVariables a bt c (fun v => v < B) (fun l hl => hg.1 c hc l hl)
        (fun v hv => (hbt v (by omega)).symm)]
      exact ha0 c hc
    obtain ⟨bh, hbh, hbhr⟩ := hg.2.2.2 β hB bt hsh
    refine ⟨fun v => if β ≤ v ∧ v < β + g.auxiliaryVariableCount then bh v else bt v, ?_, ?_⟩
    · intro v hv
      have hn : ¬ (β ≤ v ∧ v < β + g.auxiliaryVariableCount) := fun h => absurd hv (by omega)
      simp only [ite_eq_right hn]
      exact hbt v (by omega)
    · intro c hc
      rw [cardinalityGroupsClausesAtCounterBase_cons, List.mem_append] at hc
      rcases hc with hc | hc
      · have hcongr : Std.Sat.CNF.Clause.eval (fun v => if β ≤ v ∧ v < β + g.auxiliaryVariableCount then bh v else bt v) c =
            Std.Sat.CNF.Clause.eval bh c := by
          apply clauseEvaluation_congr_of_assignmentsAgreeOnVariables _ bh c (fun v => v < B ∨ (β ≤ v ∧ v < β + g.auxiliaryVariableCount))
          · intro l hl
            rcases hg.2.1 β hB c hc l hl with h | h
            · exact Or.inl h
            · exact Or.inr h
          · intro v hv
            by_cases hin : β ≤ v ∧ v < β + g.auxiliaryVariableCount
            · simp only [ite_eq_left hin]
            · have hvB : v < B := by
                rcases hv with h | h
                · exact h
                · exact absurd h hin
              simp only [ite_eq_right hin]
              rw [hbh v (by omega)]
        rw [hcongr]
        exact hbhr c hc
      · have hcongr : Std.Sat.CNF.Clause.eval (fun v => if β ≤ v ∧ v < β + g.auxiliaryVariableCount then bh v else bt v) c =
            Std.Sat.CNF.Clause.eval bt c := by
          apply clauseEvaluation_congr_of_assignmentsAgreeOnVariables _ bt c (fun v => v < B ∨ β + g.auxiliaryVariableCount ≤ v)
          · intro l hl
            rcases cardinalityGroupsClausesAtCounterBase_variableBounds gs B (β + g.auxiliaryVariableCount) hgs' (by omega) c hc l hl with h | ⟨h1, -⟩
            · exact Or.inl h
            · exact Or.inr h1
          · intro v hv
            by_cases hin : β ≤ v ∧ v < β + g.auxiliaryVariableCount
            · exfalso
              rcases hv with h | h
              · omega
              · omega
            · simp only [ite_eq_right hin]
        rw [hcongr]
        exact hbtr c hc

/-- If `R` uses only variables below `B`, adjoining the counter clauses is satisfiable exactly when
adjoining their pairwise counterparts is satisfiable. -/
theorem cardinalityGroupsEquisatisfiable (R : List (Std.Sat.CNF.Clause Nat)) (B : Nat)
    (hR : ∀ c ∈ R, ∀ l ∈ c, l.1 < B) (gs : List CardinalityGroup) (hgs : ∀ g ∈ gs, g.CorrectForInputsBelow B) :
    (∃ b : Nat → Bool, ∀ c ∈ R ++ cardinalityGroupsClausesAtCounterBase gs B, Std.Sat.CNF.Clause.eval b c = true) ↔
      ∃ a : Nat → Bool, ∀ c ∈ R ++ pairwiseCardinalityGroupsClauses gs, Std.Sat.CNF.Clause.eval a c = true := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact hb c (List.mem_append_left _ hc)
    · exact cardinalityGroupsShadowSound gs B B hgs (Nat.le_refl _) b (fun c' hc' => hb c' (List.mem_append_right _ hc')) c hc
  · rintro ⟨a, ha⟩
    obtain ⟨b, hagree, hb⟩ := cardinalityGroupsRealExtension gs B B hgs (Nat.le_refl _) a
      (fun c hc => ha c (List.mem_append_right _ hc))
    refine ⟨b, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · have hcongr : Std.Sat.CNF.Clause.eval b c = Std.Sat.CNF.Clause.eval a c :=
        clauseEvaluation_congr_of_assignmentsAgreeOnVariables b a c (fun v => v < B) (fun l hl => hR c hc l hl) hagree
      rw [hcongr]
      exact ha c (List.mem_append_left _ hc)
    · exact hb c hc

/-- Literals in `R` and the counter clauses lie below `B` plus the total counter count. -/
theorem cardinalityGroupsClausesAtCounterBase_allVariableBounds (R : List (Std.Sat.CNF.Clause Nat)) (B : Nat)
    (hR : ∀ c ∈ R, ∀ l ∈ c, l.1 < B) (gs : List CardinalityGroup) (hgs : ∀ g ∈ gs, g.CorrectForInputsBelow B) :
    ∀ c ∈ R ++ cardinalityGroupsClausesAtCounterBase gs B, ∀ l ∈ c, l.1 < B + cardinalityGroupsAuxiliaryVariableCount gs := by
  intro c hc l hl
  rcases List.mem_append.mp hc with hc | hc
  · have := hR c hc l hl
    omega
  · rcases cardinalityGroupsClausesAtCounterBase_variableBounds gs B B hgs (Nat.le_refl _) c hc l hl with h | ⟨-, h⟩
    · omega
    · omega

/-- A fixed clause group that allocates no counter variables. -/
def fixedCardinalityGroup (cs : List (Std.Sat.CNF.Clause Nat)) : CardinalityGroup :=
  { clausesAtCounterBase := fun _ => cs, pairwiseClauses := cs, auxiliaryVariableCount := 0 }

theorem fixedCardinalityGroup_correctForInputsBelow (cs : List (Std.Sat.CNF.Clause Nat)) (B : Nat)
    (hcs : ∀ c ∈ cs, ∀ l ∈ c, l.1 < B) : (fixedCardinalityGroup cs).CorrectForInputsBelow B := by
  refine ⟨hcs, fun β _ c hc l hl => Or.inl (hcs c hc l hl), fun β _ b hb => hb, ?_⟩
  intro β _ a ha
  exact ⟨a, fun _ _ => rfl, ha⟩

/-- The Sinz clauses of at-most-one have literals below `base + (n - 1)` (for `n >= 2`). -/
theorem atMostOneSinzClauses_variableBounds (xs : List Nat) (base : Nat) (c : Std.Sat.CNF.Clause Nat)
    (hc : c ∈ atMostOneSinzClauses xs base) :
    ∀ l ∈ c, l.1 ∈ xs ∨ (base ≤ l.1 ∧ l.1 < base + (xs.length - 1)) := by
  obtain ⟨hn, hc⟩ := (atMostOneSinzClauses_membership xs base c).mp hc
  rcases hc with rfl | ⟨m, hm1, hm2, hc⟩ | rfl
  · intro l hl
    simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals,
      List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl (listPositionValue_mem_of_positionInBounds xs (by omega))
    · exact Or.inr ⟨Nat.le_refl _, show base < base + (xs.length - 1) by omega⟩
  · intro l hl
    rcases hc with rfl | rfl | rfl <;>
      simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals,
        List.mem_cons, List.mem_nil_iff, or_false] at hl <;>
      rcases hl with h | h <;> rw [h] <;> simp only [positiveLiteral, negativeLiteral] <;>
      first
        | exact Or.inl (listPositionValue_mem_of_positionInBounds xs (by omega))
        | exact Or.inr ⟨by omega, by omega⟩
  · intro l hl
    simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals,
      List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with h | h <;> rw [h] <;> simp only [negativeLiteral]
    · exact Or.inl (listPositionValue_mem_of_positionInBounds xs (by omega))
    · exact Or.inr ⟨by omega, by omega⟩

/-- The literals of the pairwise at-most-one clauses are variables of the list. -/
theorem atMostOnePairwiseClauses_variablesAreInputs : ∀ (xs : List Nat) (c : Std.Sat.CNF.Clause Nat),
    c ∈ atMostOnePairwiseClauses xs → ∀ l ∈ c, l.1 ∈ xs
  | [], c, hc => by simp [atMostOnePairwiseClauses] at hc
  | v :: vs, c, hc => by
    have hsplit : atMostOnePairwiseClauses (v :: vs) =
        vs.map (fun w => Std.Sat.CNF.Clause.ofLiterals [negativeLiteral v, negativeLiteral w]) ++
          atMostOnePairwiseClauses vs := rfl
    rw [hsplit, List.mem_append] at hc
    intro l hl
    rcases hc with hc | hc
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals,
        List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hw
    · exact List.mem_cons_of_mem _ (atMostOnePairwiseClauses_variablesAreInputs vs c hc l hl)

/-- The at-most-one group of `xs`: pairwise clauses below the threshold and sequential-counter
clauses above it. -/
def atMostOneCardinalityGroup (thr : Nat) (xs : List Nat) : CardinalityGroup :=
  { clausesAtCounterBase := fun β => thresholdAtMostOneClauses thr xs β, pairwiseClauses := atMostOnePairwiseClauses xs,
    auxiliaryVariableCount := thresholdAtMostOneAuxiliaryVariableCount thr xs }

theorem atMostOneCardinalityGroup_correctForInputsBelow (thr : Nat) (xs : List Nat) (B : Nat) (hxs : ∀ x ∈ xs, x < B) :
    (atMostOneCardinalityGroup thr xs).CorrectForInputsBelow B := by
  have hsh : ∀ c ∈ atMostOnePairwiseClauses xs, ∀ l ∈ c, l.1 < B := fun c hc l hl =>
    hxs _ (atMostOnePairwiseClauses_variablesAreInputs xs c hc l hl)
  refine ⟨hsh, ?_, ?_, ?_⟩
  · intro β hB c hc l hl
    show l.1 < B ∨ (β ≤ l.1 ∧ l.1 < β + thresholdAtMostOneAuxiliaryVariableCount thr xs)
    have hc' : c ∈ thresholdAtMostOneClauses thr xs β := hc
    unfold thresholdAtMostOneClauses at hc'
    unfold thresholdAtMostOneAuxiliaryVariableCount
    by_cases hn : xs.length ≤ thr
    · rw [ite_eq_left hn] at hc' ⊢
      exact Or.inl (hxs _ (atMostOnePairwiseClauses_variablesAreInputs xs c hc' l hl))
    · rw [ite_eq_right hn] at hc' ⊢
      rcases atMostOneSinzClauses_variableBounds xs β c hc' l hl with h | ⟨h1, h2⟩
      · exact Or.inl (hxs _ h)
      · exact Or.inr ⟨h1, by omega⟩
  · intro β hB b hb c hc
    have hb' : ∀ c' ∈ thresholdAtMostOneClauses thr xs β, Std.Sat.CNF.Clause.eval b c' = true := hb
    have hc' : c ∈ atMostOnePairwiseClauses xs := hc
    show Std.Sat.CNF.Clause.eval b c = true
    unfold thresholdAtMostOneClauses at hb'
    by_cases hn : xs.length ≤ thr
    · rw [ite_eq_left hn] at hb'
      exact hb' c hc'
    · rw [ite_eq_right hn] at hb'
      exact (atMostOnePairwiseClauses_satisfied_iff_atMostOnePositionTrue b xs).mpr (atMostOneSinzClauses_satisfied_impliesAtMostOnePositionTrue b xs β hb') c hc'
  · intro β hB a ha
    have ha' : ∀ c ∈ atMostOnePairwiseClauses xs, Std.Sat.CNF.Clause.eval a c = true := ha
    have hamo : atMostOnePositionIsTrue a xs := (atMostOnePairwiseClauses_satisfied_iff_atMostOnePositionTrue a xs).mp ha'
    show ∃ b : Nat → Bool, (∀ v, v < β → b v = a v) ∧
      ∀ c ∈ thresholdAtMostOneClauses thr xs β, Std.Sat.CNF.Clause.eval b c = true
    unfold thresholdAtMostOneClauses
    by_cases hn : xs.length ≤ thr
    · rw [ite_eq_left hn]
      exact ⟨a, fun _ _ => rfl, fun c hc => ha' c hc⟩
    · rw [ite_eq_right hn]
      obtain ⟨b, hb, hsat⟩ := atMostOneSinzClauses_extendPairwiseAssignment a xs β (fun v hv => by have := hxs v hv; omega) hamo
      exact ⟨b, fun v hv => hb v (Or.inl hv), hsat⟩

/-! ## At-most-k groups of literals -/

/-- An at-most-k group of literals `(x, p)` for `x` in `xs`, with counter clauses and pairwise
clauses. -/
def atMostKCardinalityGroup (thr : Nat) (xs : List Nat) (p : Bool) (k : Nat) : CardinalityGroup :=
  { clausesAtCounterBase := fun β => atMostKLiteralClauses thr xs p k β, pairwiseClauses := atMostLiteralPositionClauses (xs.map fun x => (x, p)) k,
    auxiliaryVariableCount := atMostKLiteralAuxiliaryVariableCount thr xs k }

theorem atMostKLiteralPosition_variable_mem_of_inputPosition (xs : List Nat) (p : Bool) (l : Nat × Bool)
    (hl : l ∈ xs.map fun x => (x, p)) : l.1 ∈ xs := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  exact hx

/-- In the degenerate cases (at most `thr` inputs, `k = 0`, or at most `k` inputs), the counter
clauses equal the pairwise clauses. -/
theorem atMostKLiteralClauses_eq_pairwise_inDegenerateCases (thr : Nat) (xs : List Nat) (p : Bool) (k β : Nat)
    (h : xs.length ≤ thr ∨ k = 0 ∨ xs.length ≤ k) :
    atMostKLiteralClauses thr xs p k β = atMostLiteralPositionClauses (xs.map fun x => (x, p)) k := by
  unfold atMostKLiteralClauses
  by_cases hthr : xs.length ≤ thr
  · rw [ite_eq_left hthr]
  · by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_right hthr, ite_eq_left rfl, atMostZeroLiteralPositionClauses, List.map_map]
      rfl
    · have hle : xs.length ≤ k := by omega
      rw [ite_eq_right hthr, ite_eq_right hk0, ite_eq_left hle, atMostLiteralPositionClauses_empty_of_inputLengthAtMostBound _ _ (by simpa using hle)]

theorem atMostKCardinalityGroup_correctForInputsBelow (thr : Nat) (xs : List Nat) (p : Bool) (k B : Nat) (hxs : ∀ x ∈ xs, x < B) :
    (atMostKCardinalityGroup thr xs p k).CorrectForInputsBelow B := by
  have hsh : ∀ c ∈ atMostLiteralPositionClauses (xs.map fun x => (x, p)) k, ∀ l ∈ c, l.1 < B := by
    intro c hc l hl
    obtain ⟨m, hm, hlm⟩ := atMostLiteralPositionClauses_literalsComeFromInputs _ k c hc l hl
    rw [hlm]
    exact hxs _ (atMostKLiteralPosition_variable_mem_of_inputPosition xs p m hm)
  -- the non-degenerate case: the Sinz counter, with `k >= 1` and `xs.length >= 2`
  have hsinz : ∀ β, ¬ (xs.length ≤ thr ∨ k = 0 ∨ xs.length ≤ k) →
      atMostKLiteralClauses thr xs p k β = atMostKSinzClauses xs p k β ∧ atMostKLiteralAuxiliaryVariableCount thr xs k = (xs.length - 1) * k := by
    intro β hd
    constructor
    · unfold atMostKLiteralClauses
      rw [ite_eq_right (fun h => hd (Or.inl h)), ite_eq_right (fun h => hd (Or.inr (Or.inl h))),
        ite_eq_right (fun h => hd (Or.inr (Or.inr h)))]
    · unfold atMostKLiteralAuxiliaryVariableCount
      rw [ite_eq_right hd]
  refine ⟨hsh, ?_, ?_, ?_⟩
  · -- P1
    intro β hB c hc l hl
    show l.1 < B ∨ (β ≤ l.1 ∧ l.1 < β + atMostKLiteralAuxiliaryVariableCount thr xs k)
    have hc' : c ∈ atMostKLiteralClauses thr xs p k β := hc
    by_cases hd : xs.length ≤ thr ∨ k = 0 ∨ xs.length ≤ k
    · rw [atMostKLiteralClauses_eq_pairwise_inDegenerateCases thr xs p k β hd] at hc'
      exact Or.inl (hsh c hc' l hl)
    · obtain ⟨h1, h2⟩ := hsinz β hd
      rw [h1] at hc'
      have hk : 1 ≤ k := by omega
      have hn : 2 ≤ xs.length := by omega
      rw [h2]
      rcases atMostKSinzClauses_variablesAreInputsOrCounterCells xs p k β hn hk c hc' l hl with h | ⟨h3, h4⟩
      · exact Or.inl (hxs _ h)
      · exact Or.inr ⟨h3, h4⟩
  · -- P2: soundness
    intro β hB b hb c hc
    have hb' : ∀ c' ∈ atMostKLiteralClauses thr xs p k β, Std.Sat.CNF.Clause.eval b c' = true := hb
    show Std.Sat.CNF.Clause.eval b c = true
    by_cases hd : xs.length ≤ thr ∨ k = 0 ∨ xs.length ≤ k
    · rw [atMostKLiteralClauses_eq_pairwise_inDegenerateCases thr xs p k β hd] at hb'
      exact hb' c hc
    · obtain ⟨h1, -⟩ := hsinz β hd
      rw [h1] at hb'
      have hk : 1 ≤ k := by omega
      have hn : 2 ≤ xs.length := by omega
      have hcount := atMostKSinzClauses_satisfied_impliesCountAtMost xs p k β b hk hb'
      exact (atMostLiteralPositionClauses_satisfied_iff_truePositionCountAtMost b _ k).mpr (by rw [atMostKLiteralPositionCount_eq_inputPositionCount]; exact hcount) c hc
  · -- P3: completeness
    intro β hB a ha
    have ha' : ∀ c ∈ atMostLiteralPositionClauses (xs.map fun x => (x, p)) k,
        Std.Sat.CNF.Clause.eval a c = true := ha
    show ∃ b : Nat → Bool, (∀ v, v < β → b v = a v) ∧
      ∀ c ∈ atMostKLiteralClauses thr xs p k β, Std.Sat.CNF.Clause.eval b c = true
    by_cases hd : xs.length ≤ thr ∨ k = 0 ∨ xs.length ≤ k
    · rw [atMostKLiteralClauses_eq_pairwise_inDegenerateCases thr xs p k β hd]
      exact ⟨a, fun _ _ => rfl, ha'⟩
    · obtain ⟨h1, -⟩ := hsinz β hd
      rw [h1]
      have hk : 1 ≤ k := by omega
      have hn : 2 ≤ xs.length := by omega
      have hcount : xs.countP (fun v => a v == p) ≤ k := by
        have := (atMostLiteralPositionClauses_satisfied_iff_truePositionCountAtMost a _ k).mp ha'
        rw [atMostKLiteralPositionCount_eq_inputPositionCount] at this
        exact this
      have hx : ∀ v ∈ xs, v < β := fun v hv => Nat.lt_of_lt_of_le (hxs v hv) hB
      obtain ⟨b, hagree, -, hsat⟩ := atMostKSinzClauses_extendAssignment_withVariableBounds xs p k β a hk hn hx hcount
      exact ⟨b, hagree, hsat⟩

/-! ## Threshold-one groups and their counter layout -/

theorem thresholdAtMostOneAuxiliaryVariableCount_atThresholdOne (xs : List Nat) : thresholdAtMostOneAuxiliaryVariableCount 1 xs = xs.length - 1 := by
  unfold thresholdAtMostOneAuxiliaryVariableCount
  split <;> omega

theorem atMostOnePairwiseClauses_empty_ofAtMostOneInput (xs : List Nat) (h : xs.length ≤ 1) :
    atMostOnePairwiseClauses xs = [] := by
  rcases xs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · rfl
  · rfl
  · simp only [List.length_cons] at h
    omega

theorem atMostOneCardinalityGroup_realClauses_eqSinz_atThresholdOne (xs : List Nat) (β : Nat) :
    (atMostOneCardinalityGroup 1 xs).clausesAtCounterBase β = atMostOneSinzClauses xs β := by
  show thresholdAtMostOneClauses 1 xs β = atMostOneSinzClauses xs β
  unfold thresholdAtMostOneClauses
  by_cases h : xs.length ≤ 1
  · rw [ite_eq_left h, atMostOnePairwiseClauses_empty_ofAtMostOneInput xs h]
    unfold atMostOneSinzClauses
    rw [ite_eq_left h]
  · rw [ite_eq_right h]

theorem atMostOneCardinalityGroup_pairwiseClauses_atThresholdOne (xs : List Nat) : (atMostOneCardinalityGroup 1 xs).pairwiseClauses = atMostOnePairwiseClauses xs := rfl

theorem atMostOneCardinalityGroup_auxiliaryVariableCount_atThresholdOne (xs : List Nat) : (atMostOneCardinalityGroup 1 xs).auxiliaryVariableCount = xs.length - 1 :=
  thresholdAtMostOneAuxiliaryVariableCount_atThresholdOne xs

/-- Counter clauses of threshold-one groups equal the sequential-counter clauses with consecutive
counter blocks. -/
theorem cardinalityGroupsClausesAtCounterBase_eqSinzGroups_atThresholdOne : ∀ (gs : List (List Nat)) (β : Nat),
    cardinalityGroupsClausesAtCounterBase (gs.map (atMostOneCardinalityGroup 1)) β = atMostOneSinzGroupClauses β gs
  | [], _ => rfl
  | xs :: gs, β => by
    rw [List.map_cons, cardinalityGroupsClausesAtCounterBase_cons, atMostOneCardinalityGroup_realClauses_eqSinz_atThresholdOne, atMostOneCardinalityGroup_auxiliaryVariableCount_atThresholdOne,
      atMostOneSinzGroupClauses, cardinalityGroupsClausesAtCounterBase_eqSinzGroups_atThresholdOne gs]

/-- Pairwise clauses of threshold-one groups equal the grouped pairwise at-most-one clauses. -/
theorem pairwiseCardinalityGroupsClauses_eqPairwiseGroups_atThresholdOne (gs : List (List Nat)) :
    pairwiseCardinalityGroupsClauses (gs.map (atMostOneCardinalityGroup 1)) = atMostOnePairwiseGroupClauses gs := by
  induction gs with
  | nil => rfl
  | cons xs gs ih =>
    rw [List.map_cons, pairwiseCardinalityGroupsClauses_cons, ih, atMostOneCardinalityGroup_pairwiseClauses_atThresholdOne]
    rfl

/-- Satisfiability is preserved between pairwise clauses and counter clauses for threshold-one
at-most-one groups. -/
theorem atMostOneCardinalityGroups_satisfiabilityPreserved_iff_atThresholdOne (a : Nat → Bool) (R : List (Std.Sat.CNF.Clause Nat)) (B : Nat)
    (hR : ∀ c ∈ R, ∀ l ∈ c, l.1 < B) (gs : List (List Nat)) (hgs : ∀ xs ∈ gs, ∀ v ∈ xs, v < B)
    (base : Nat) (hB : B ≤ base) :
    (∀ c ∈ R ++ pairwiseCardinalityGroupsClauses (gs.map (atMostOneCardinalityGroup 1)), Std.Sat.CNF.Clause.eval a c = true) ↔
      ∃ b : Nat → Bool, (∀ v, v < base → b v = a v) ∧
        ∀ c ∈ R ++ cardinalityGroupsClausesAtCounterBase (gs.map (atMostOneCardinalityGroup 1)) base, Std.Sat.CNF.Clause.eval b c = true := by
  rw [pairwiseCardinalityGroupsClauses_eqPairwiseGroups_atThresholdOne, cardinalityGroupsClausesAtCounterBase_eqSinzGroups_atThresholdOne]
  exact atMostOneGroupClauses_satisfiabilityPreserved_iff a R B hR gs hgs base hB

end Cubic.Sat.Spec
