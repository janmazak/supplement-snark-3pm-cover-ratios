module

public import Cubic.Sat.Spec.Clauses

@[expose] public section

/-!
# Positional at-most-one and sequential-counter equivalence

This module defines positional at-most-one semantics, pairwise clauses, and Sinz sequential-counter
clauses. It proves the pairwise and sequential encodings equivalent, including assignment extension
to counter variables and composition across groups with disjoint counter blocks.

The semantics are positional: repeated variable identifiers remain distinct input positions, so the
pairwise encoding may force a repeated variable false. Assignment-extension and group theorems keep
the input-variable and counter-block bounds explicit.
-/

namespace Cubic.Sat.Spec

/-- Positional at-most-one: under `a`, at most one position of `xs` is true. -/
def atMostOnePositionIsTrue (a : Nat → Bool) (xs : List Nat) : Prop :=
  ∀ i j, i < j → j < xs.length → a (xs.getD i 0) = true → a (xs.getD j 0) = false

/-- C++ `CnfBuilder::add_at_most_one_sinz` on `xs`: the sequential counter with the counter
variables `base + m` for `m < xs.length - 1`. For `xs.length <= 1` there are no clauses. -/
def atMostOneSinzClauses (xs : List Nat) (base : Nat) : List (Std.Sat.CNF.Clause Nat) :=
  if xs.length ≤ 1 then []
  else
    [Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (xs.getD 0 0), positiveLiteral base]] ++
    (List.range' 1 (xs.length - 2)).flatMap (fun m : Nat =>
      [Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (xs.getD m 0), positiveLiteral (base + m)],
       Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (base + (m - 1)), positiveLiteral (base + m)],
       Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (xs.getD m 0), negativeLiteral (base + (m - 1))]]) ++
    [Std.Sat.CNF.Clause.ofLiterals
      [negativeLiteral (xs.getD (xs.length - 1) 0), negativeLiteral (base + (xs.length - 2))]]

/-- The counters of the groups `gs`, one block after another from `base`: a group of length `n`
has `n - 1` counters (C++ `new_vars (n - 1)` in `add_at_most_one_sinz`). -/
def atMostOneSinzGroupClauses (base : Nat) : List (List Nat) → List (Std.Sat.CNF.Clause Nat)
  | [] => []
  | xs :: gs => atMostOneSinzClauses xs base ++ atMostOneSinzGroupClauses (base + (xs.length - 1)) gs

/-- The pairwise clauses of the groups `gs`. -/
def atMostOnePairwiseGroupClauses (gs : List (List Nat)) : List (Std.Sat.CNF.Clause Nat) :=
  gs.flatMap atMostOnePairwiseClauses

/-- Prefix disjunction: some position `j <= i` of `xs` is true under `a`. -/
def atMostOnePrefixDisjunction (a : Nat → Bool) (xs : List Nat) (i : Nat) : Bool :=
  (List.range (i + 1)).any fun j => a (xs.getD j 0)

/-- The extension of `a` to the counter block of `atMostOneSinzClauses xs base`: the counter `base + m`
gets `atMostOnePrefixDisjunction a xs m`; every other variable keeps the value of `a`. -/
def atMostOneSinzExtensionAssignment (a : Nat → Bool) (xs : List Nat) (base : Nat) : Nat → Bool :=
  fun v => if v < base ∨ base + (xs.length - 1) ≤ v then a v else atMostOnePrefixDisjunction a xs (v - base)

/-! ## Helpers -/

private theorem clauseEval_ofLiterals_iff (a : Nat → Bool) (row : List (Nat × Bool)) :
    Std.Sat.CNF.Clause.eval a (Std.Sat.CNF.Clause.ofLiterals row) = true ↔
      ∃ lit ∈ row, a lit.1 = lit.2 := by
  rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
  change (∃ lit ∈ (Std.Sat.CNF.Clause.ofLiterals row).literals, a lit.1 = lit.2) ↔ _
  rw [Std.Sat.CNF.Clause.literals_ofLiterals]

theorem negativePositiveClause_satisfied_iff_implication (b : Nat → Bool) (x y : Nat) :
    Std.Sat.CNF.Clause.eval b (Std.Sat.CNF.Clause.ofLiterals [negativeLiteral x, positiveLiteral y]) = true ↔
      (b x = true → b y = true) := by
  rw [clauseEval_ofLiterals_iff]
  cases hx : b x <;> cases hy : b y <;> simp [negativeLiteral, positiveLiteral, hx, hy]

theorem negativeNegativeClause_satisfied_iff_exclusion (b : Nat → Bool) (x y : Nat) :
    Std.Sat.CNF.Clause.eval b (Std.Sat.CNF.Clause.ofLiterals [negativeLiteral x, negativeLiteral y]) = true ↔
      (b x = true → b y = false) := by
  rw [clauseEval_ofLiterals_iff]
  cases hx : b x <;> cases hy : b y <;> simp [negativeLiteral, hx, hy]

theorem listPositionValue_mem_of_positionInBounds (xs : List Nat) {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  exact List.getElem_mem hi

/-- Two assignments that agree on the variables of `c` give the same value on `c`. -/
theorem clauseEvaluation_congr_of_assignmentsAgreeOnVariables (b b' : Nat → Bool) (c : Std.Sat.CNF.Clause Nat) (P : Nat → Prop)
    (hP : ∀ l ∈ c, P l.1) (h : ∀ v, P v → b v = b' v) :
    Std.Sat.CNF.Clause.eval b c = Std.Sat.CNF.Clause.eval b' c := by
  have hEval : Std.Sat.CNF.Clause.eval b c = true ↔ Std.Sat.CNF.Clause.eval b' c = true := by
    rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq,
      ← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
    constructor
    · rintro ⟨l, hl, hval⟩
      exact ⟨l, hl, (h l.1 (hP l hl)).symm.trans hval⟩
    · rintro ⟨l, hl, hval⟩
      exact ⟨l, hl, (h l.1 (hP l hl)).trans hval⟩
  cases hb : Std.Sat.CNF.Clause.eval b c <;>
    cases hb' : Std.Sat.CNF.Clause.eval b' c <;> simp_all

theorem atMostOnePositionIsTrue_congr_of_assignmentsAgreeOnInputs (a b : Nat → Bool) (xs : List Nat) (h : ∀ v ∈ xs, a v = b v) :
    atMostOnePositionIsTrue a xs → atMostOnePositionIsTrue b xs := by
  intro hA i j hij hj hbi
  have ha : a (xs.getD i 0) = true := by
    rw [h _ (listPositionValue_mem_of_positionInBounds xs (by omega))]; exact hbi
  rw [← h _ (listPositionValue_mem_of_positionInBounds xs hj)]
  exact hA i j hij hj ha

theorem atMostOnePrefixDisjunction_true_iff_someEarlierPositionTrue (a : Nat → Bool) (xs : List Nat) (i : Nat) :
    atMostOnePrefixDisjunction a xs i = true ↔ ∃ j, j ≤ i ∧ a (xs.getD j 0) = true := by
  simp [atMostOnePrefixDisjunction, List.any_eq_true, Nat.lt_succ_iff]

/-- The clauses of `atMostOneSinzClauses xs base`, by position. -/
theorem atMostOneSinzClauses_membership (xs : List Nat) (base : Nat) (c : Std.Sat.CNF.Clause Nat) :
    c ∈ atMostOneSinzClauses xs base ↔
      2 ≤ xs.length ∧
      (c = Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (xs.getD 0 0), positiveLiteral base] ∨
       (∃ m, 1 ≤ m ∧ m + 2 ≤ xs.length ∧
          (c = Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (xs.getD m 0), positiveLiteral (base + m)] ∨
           c = Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (base + (m - 1)), positiveLiteral (base + m)] ∨
           c = Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (xs.getD m 0), negativeLiteral (base + (m - 1))])) ∨
       c = Std.Sat.CNF.Clause.ofLiterals
         [negativeLiteral (xs.getD (xs.length - 1) 0), negativeLiteral (base + (xs.length - 2))]) := by
  unfold atMostOneSinzClauses
  by_cases hn : xs.length ≤ 1
  · rw [ite_eq_left hn]
    constructor
    · intro h; simp at h
    · intro h; exact absurd h.1 (by omega)
  · rw [ite_eq_right hn]
    have hn2 : 2 ≤ xs.length := by omega
    simp only [List.mem_append, List.mem_flatMap, List.mem_range'_1,
      List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ((h | ⟨m, hm, h⟩) | h)
      · exact ⟨hn2, Or.inl h⟩
      · exact ⟨hn2, Or.inr (Or.inl ⟨m, by omega, by omega, h⟩)⟩
      · exact ⟨hn2, Or.inr (Or.inr h)⟩
    · rintro ⟨-, h | ⟨m, hm1, hm2, h⟩ | h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨m, by omega, h⟩)
      · exact Or.inr h

/-- The literals of a clause of `atMostOneSinzClauses xs base` are variables of `xs` or counters. -/
theorem atMostOneSinzClauses_variablesAreInputsOrCounters (xs : List Nat) (base : Nat) (c : Std.Sat.CNF.Clause Nat)
    (hc : c ∈ atMostOneSinzClauses xs base) : ∀ l ∈ c, l.1 ∈ xs ∨ base ≤ l.1 := by
  obtain ⟨hn, hc⟩ := (atMostOneSinzClauses_membership xs base c).mp hc
  rcases hc with rfl | ⟨m, hm1, hm2, hc⟩ | rfl
  · intro l hl
    have hl' : l ∈ [negativeLiteral (xs.getD 0 0), positiveLiteral base] := by
      simpa [← Std.Sat.CNF.Clause.mem_literals_iff] using hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl'
    rcases hl' with rfl | rfl
    · exact Or.inl (listPositionValue_mem_of_positionInBounds xs (by omega))
    · exact Or.inr (Nat.le_refl _)
  · intro l hl
    rcases hc with rfl | rfl | rfl
    · have hl' : l ∈ [negativeLiteral (xs.getD m 0), positiveLiteral (base + m)] := by
        simpa [← Std.Sat.CNF.Clause.mem_literals_iff] using hl
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl'
      rcases hl' with h | h <;> rw [h] <;> simp only [positiveLiteral, negativeLiteral] <;>
        first
        | exact Or.inl (listPositionValue_mem_of_positionInBounds xs (by omega))
        | exact Or.inr (by omega)
    · have hl' : l ∈ [negativeLiteral (base + (m - 1)), positiveLiteral (base + m)] := by
        simpa [← Std.Sat.CNF.Clause.mem_literals_iff] using hl
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl'
      rcases hl' with h | h <;> rw [h] <;> simp only [positiveLiteral, negativeLiteral] <;>
        first
        | exact Or.inl (listPositionValue_mem_of_positionInBounds xs (by omega))
        | exact Or.inr (by omega)
    · have hl' : l ∈ [negativeLiteral (xs.getD m 0), negativeLiteral (base + (m - 1))] := by
        simpa [← Std.Sat.CNF.Clause.mem_literals_iff] using hl
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl'
      rcases hl' with h | h <;> rw [h] <;> simp only [negativeLiteral] <;>
        first
        | exact Or.inl (listPositionValue_mem_of_positionInBounds xs (by omega))
        | exact Or.inr (by omega)
  · intro l hl
    have hl' : l ∈ [negativeLiteral (xs.getD (xs.length - 1) 0), negativeLiteral (base + (xs.length - 2))] := by
      simpa [← Std.Sat.CNF.Clause.mem_literals_iff] using hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl'
    rcases hl' with h | h <;> rw [h] <;> simp only [negativeLiteral]
    · exact Or.inl (listPositionValue_mem_of_positionInBounds xs (by omega))
    · exact Or.inr (by omega)

/-! ## Step: pairwise at-most-one is positional at-most-one -/

theorem atMostOnePairwiseClauses_satisfied_iff_atMostOnePositionTrue (a : Nat → Bool) (xs : List Nat) :
    (∀ c ∈ atMostOnePairwiseClauses xs, Std.Sat.CNF.Clause.eval a c = true) ↔ atMostOnePositionIsTrue a xs := by
  induction xs with
  | nil => simp [atMostOnePairwiseClauses, atMostOnePositionIsTrue]
  | cons v vs ih =>
    have hsplit : atMostOnePairwiseClauses (v :: vs) =
        vs.map (fun w => Std.Sat.CNF.Clause.ofLiterals [negativeLiteral v, negativeLiteral w]) ++
          atMostOnePairwiseClauses vs := rfl
    constructor
    · intro h
      have hvs : ∀ c ∈ atMostOnePairwiseClauses vs, Std.Sat.CNF.Clause.eval a c = true :=
        fun c hc => h c (by rw [hsplit]; exact List.mem_append_right _ hc)
      have hamo : atMostOnePositionIsTrue a vs := ih.mp hvs
      intro i j hij hj hai
      cases i with
      | zero =>
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hj' : j' < vs.length := by simp at hj; omega
        have hc := h (Std.Sat.CNF.Clause.ofLiterals [negativeLiteral v, negativeLiteral (vs.getD j' 0)]) (by
          rw [hsplit]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨vs.getD j' 0, listPositionValue_mem_of_positionInBounds vs hj', rfl⟩))
        rw [negativeNegativeClause_satisfied_iff_exclusion] at hc
        simpa using hc (by simpa using hai)
      | succ i' =>
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hj' : j' < vs.length := by simp at hj; omega
        simpa using hamo i' j' (by omega) hj' (by simpa using hai)
    · intro hamo c hc
      have hvs : atMostOnePositionIsTrue a vs := fun i j hij hj hai => by
        simpa using hamo (i + 1) (j + 1) (by omega) (by simp; omega) (by simpa using hai)
      rw [hsplit, List.mem_append] at hc
      rcases hc with hc | hc
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
        obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hw
        have hkw' : vs.getD k 0 = w := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
          simp [hkw]
        have key := hamo 0 (k + 1) (by omega) (by simp; omega)
        have key' : a v = true → a (vs.getD k 0) = false := by simpa using key
        rw [negativeNegativeClause_satisfied_iff_exclusion, ← hkw']
        exact key'
      · exact (ih.mpr hvs) c hc

/-! ## Step (a): pairwise model extends to a Sinz model -/

/-- Step (a). If `atMostOnePositionIsTrue a xs` and the counter block `base .. base + xs.length - 2` lies above the
variables of `xs`, the prefix disjunction of `xs` gives an assignment that agrees with `a` outside
the counter block and satisfies the Sinz clauses. -/
theorem atMostOneSinzClauses_extendPairwiseAssignment (a : Nat → Bool) (xs : List Nat) (base : Nat)
    (hx : ∀ v ∈ xs, v < base) (hamo : atMostOnePositionIsTrue a xs) :
    ∃ b : Nat → Bool, (∀ v, (v < base ∨ base + (xs.length - 1) ≤ v) → b v = a v) ∧
      ∀ c ∈ atMostOneSinzClauses xs base, Std.Sat.CNF.Clause.eval b c = true := by
  refine ⟨atMostOneSinzExtensionAssignment a xs base, fun v hv => ?_, ?_⟩
  · simp only [atMostOneSinzExtensionAssignment, ite_eq_left hv]
  · intro c hc
    have hbx : ∀ i, i < xs.length → atMostOneSinzExtensionAssignment a xs base (xs.getD i 0) = a (xs.getD i 0) := by
      intro i hi
      simp only [atMostOneSinzExtensionAssignment]
      rw [ite_eq_left (Or.inl (hx _ (listPositionValue_mem_of_positionInBounds xs hi)))]
    have hbs : ∀ m, m + 1 < xs.length → atMostOneSinzExtensionAssignment a xs base (base + m) = atMostOnePrefixDisjunction a xs m := by
      intro m hm
      simp only [atMostOneSinzExtensionAssignment]
      rw [ite_eq_right (show ¬(base + m < base ∨ base + (xs.length - 1) ≤ base + m) by omega),
        Nat.add_sub_cancel_left]
    obtain ⟨hn, hc⟩ := (atMostOneSinzClauses_membership xs base c).mp hc
    have h0 : atMostOneSinzExtensionAssignment a xs base base = atMostOnePrefixDisjunction a xs 0 := by
      have := hbs 0 (by omega)
      simpa using this
    rcases hc with rfl | ⟨m, hm1, hm2, hc⟩ | rfl
    · rw [negativePositiveClause_satisfied_iff_implication, hbx 0 (by omega), h0]
      intro h
      exact (atMostOnePrefixDisjunction_true_iff_someEarlierPositionTrue _ _ _).mpr ⟨0, Nat.le_refl _, h⟩
    · rcases hc with rfl | rfl | rfl
      · rw [negativePositiveClause_satisfied_iff_implication, hbx m (by omega), hbs m (by omega)]
        intro h
        exact (atMostOnePrefixDisjunction_true_iff_someEarlierPositionTrue _ _ _).mpr ⟨m, Nat.le_refl _, h⟩
      · rw [negativePositiveClause_satisfied_iff_implication, hbs (m - 1) (by omega), hbs m (by omega)]
        intro h
        obtain ⟨j, hj, hj'⟩ := (atMostOnePrefixDisjunction_true_iff_someEarlierPositionTrue _ _ _).mp h
        exact (atMostOnePrefixDisjunction_true_iff_someEarlierPositionTrue _ _ _).mpr ⟨j, by omega, hj'⟩
      · rw [negativeNegativeClause_satisfied_iff_exclusion, hbx m (by omega), hbs (m - 1) (by omega)]
        intro h
        cases hp : atMostOnePrefixDisjunction a xs (m - 1) with
        | false => rfl
        | true =>
          obtain ⟨j, hj, hj'⟩ := (atMostOnePrefixDisjunction_true_iff_someEarlierPositionTrue _ _ _).mp hp
          have := hamo j m (by omega) (by omega) hj'
          rw [h] at this
          exact absurd this (by decide)
    · rw [negativeNegativeClause_satisfied_iff_exclusion, hbx (xs.length - 1) (by omega),
        hbs (xs.length - 2) (by omega)]
      intro h
      cases hp : atMostOnePrefixDisjunction a xs (xs.length - 2) with
      | false => rfl
      | true =>
        obtain ⟨j, hj, hj'⟩ := (atMostOnePrefixDisjunction_true_iff_someEarlierPositionTrue _ _ _).mp hp
        have := hamo j (xs.length - 1) (by omega) (by omega) hj'
        rw [h] at this
        exact absurd this (by decide)

/-! ## Step (b): Sinz model is positional at-most-one -/

/-- Step (b). An assignment satisfying the Sinz clauses satisfies `atMostOnePositionIsTrue` on `xs`. The counter
base is arbitrary: only the truth of the clauses is used. -/
theorem atMostOneSinzClauses_satisfied_impliesAtMostOnePositionTrue (b : Nat → Bool) (xs : List Nat) (base : Nat)
    (hsat : ∀ c ∈ atMostOneSinzClauses xs base, Std.Sat.CNF.Clause.eval b c = true) :
    atMostOnePositionIsTrue b xs := by
  intro i j hij hj hbi
  have hn : 2 ≤ xs.length := by omega
  have hstart : ∀ m, m + 2 ≤ xs.length → b (xs.getD m 0) = true → b (base + m) = true := by
    intro m hm hx
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have h := hsat (Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (xs.getD 0 0), positiveLiteral base])
        ((atMostOneSinzClauses_membership xs base _).mpr ⟨hn, Or.inl rfl⟩)
      rw [negativePositiveClause_satisfied_iff_implication] at h
      simpa using h hx
    · have h := hsat (Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (xs.getD m 0), positiveLiteral (base + m)])
        ((atMostOneSinzClauses_membership xs base _).mpr ⟨hn, Or.inr (Or.inl ⟨m, hm1, hm, Or.inl rfl⟩)⟩)
      rw [negativePositiveClause_satisfied_iff_implication] at h
      exact h hx
  have hstep : ∀ m, 1 ≤ m → m + 2 ≤ xs.length →
      b (base + (m - 1)) = true → b (base + m) = true := by
    intro m hm1 hm hprev
    have h := hsat (Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (base + (m - 1)), positiveLiteral (base + m)])
      ((atMostOneSinzClauses_membership xs base _).mpr ⟨hn, Or.inr (Or.inl ⟨m, hm1, hm, Or.inr (Or.inl rfl)⟩)⟩)
    rw [negativePositiveClause_satisfied_iff_implication] at h
    exact h hprev
  have hfail : ∀ m, 1 ≤ m → m < xs.length → b (xs.getD m 0) = true →
      b (base + (m - 1)) = false := by
    intro m hm1 hm hx
    cases hprev : b (base + (m - 1)) with
    | false => rfl
    | true =>
      exfalso
      rcases (show m + 2 ≤ xs.length ∨ m + 1 = xs.length by omega) with hm2 | hm2
      · have h := hsat (Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (xs.getD m 0), negativeLiteral (base + (m - 1))])
          ((atMostOneSinzClauses_membership xs base _).mpr
            ⟨hn, Or.inr (Or.inl ⟨m, hm1, hm2, Or.inr (Or.inr rfl)⟩)⟩)
        rw [negativeNegativeClause_satisfied_iff_exclusion, hprev] at h
        exact absurd (h hx) (by decide)
      · have hm' : m = xs.length - 1 := by omega
        subst hm'
        have h := hsat (Std.Sat.CNF.Clause.ofLiterals
          [negativeLiteral (xs.getD (xs.length - 1) 0), negativeLiteral (base + (xs.length - 2))])
          ((atMostOneSinzClauses_membership xs base _).mpr ⟨hn, Or.inr (Or.inr rfl)⟩)
        have e : xs.length - 1 - 1 = xs.length - 2 := by omega
        rw [e] at hprev
        rw [negativeNegativeClause_satisfied_iff_exclusion, hprev] at h
        exact absurd (h hx) (by decide)
  have hchain : ∀ d, i + d + 2 ≤ xs.length → b (base + (i + d)) = true := by
    intro d
    induction d with
    | zero => intro hd; exact hstart i (by omega) hbi
    | succ d ih =>
      intro hd
      exact hstep (i + d + 1) (by omega) (by omega) (by simpa using ih (by omega))
  have hj1 : b (base + (j - 1)) = true := by
    have := hchain (j - 1 - i) (by omega)
    rwa [show i + (j - 1 - i) = j - 1 by omega] at this
  cases hbj : b (xs.getD j 0) with
  | false => rfl
  | true =>
    have := hfail j (by omega) hj hbj
    rw [hj1] at this
    exact absurd this (by decide)

/-! ## Step (c): composition over groups -/

/-- The variables of the Sinz clauses of the groups are group variables or counters. -/
theorem atMostOneSinzGroupClauses_variablesAreInputsOrCounters (B : Nat) :
    ∀ (gs : List (List Nat)) (base : Nat), (∀ xs ∈ gs, ∀ v ∈ xs, v < B) →
      ∀ c ∈ atMostOneSinzGroupClauses base gs, ∀ l ∈ c, l.1 < B ∨ base ≤ l.1
  | [], _, _, c, hc => by simp [atMostOneSinzGroupClauses] at hc
  | xs :: gs, base, hB, c, hc => by
    simp only [atMostOneSinzGroupClauses, List.mem_append] at hc
    rcases hc with hc | hc
    · intro l hl
      rcases atMostOneSinzClauses_variablesAreInputsOrCounters xs base c hc l hl with h | h
      · exact Or.inl (hB xs (List.mem_cons_self) l.1 h)
      · exact Or.inr h
    · intro l hl
      rcases atMostOneSinzGroupClauses_variablesAreInputsOrCounters B gs (base + (xs.length - 1))
          (fun ys hy => hB ys (List.mem_cons_of_mem _ hy)) c hc l hl with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)

/-- Counters of a member of `gs` appear in `atMostOneSinzGroupClauses base gs` for some base. -/
theorem atMostOneSinzClauses_ofGroupMember_occurInGroupClauses : ∀ (gs : List (List Nat)) (base : Nat) {xs : List Nat}, xs ∈ gs →
    ∃ base', ∀ c ∈ atMostOneSinzClauses xs base', c ∈ atMostOneSinzGroupClauses base gs
  | [], _, _, h => by simp at h
  | ys :: gs, base, xs, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨base, fun c hc => List.mem_append_left _ hc⟩
    · obtain ⟨base', hb⟩ := atMostOneSinzClauses_ofGroupMember_occurInGroupClauses gs (base + (ys.length - 1)) h
      exact ⟨base', fun c hc => List.mem_append_right _ (hb c hc)⟩

/-- Step (c), inductive form. If every group is positional at-most-one under `a` and the groups
are below `B <= base`, some assignment agreeing with `a` below `base` satisfies the Sinz clauses
of the groups laid out from `base`. -/
theorem atMostOneSinzGroupClauses_extendPairwiseAssignments (a : Nat → Bool) (B : Nat) :
    ∀ (gs : List (List Nat)) (base : Nat), B ≤ base → (∀ xs ∈ gs, ∀ v ∈ xs, v < B) →
      (∀ xs ∈ gs, atMostOnePositionIsTrue a xs) →
      ∃ b : Nat → Bool, (∀ v, v < base → b v = a v) ∧
        ∀ c ∈ atMostOneSinzGroupClauses base gs, Std.Sat.CNF.Clause.eval b c = true
  | [], base, _, _, _ => ⟨a, fun _ _ => rfl, by simp [atMostOneSinzGroupClauses]⟩
  | xs :: gs, base, hB0, hvars, hamo => by
    have hvars_xs : ∀ v ∈ xs, v < B := hvars xs List.mem_cons_self
    have hvars_gs : ∀ ys ∈ gs, ∀ v ∈ ys, v < B :=
      fun ys hy => hvars ys (List.mem_cons_of_mem _ hy)
    have hamo_gs : ∀ ys ∈ gs, atMostOnePositionIsTrue a ys := fun ys hy => hamo ys (List.mem_cons_of_mem _ hy)
    obtain ⟨bt, hbt1, hbt2⟩ :=
      atMostOneSinzGroupClauses_extendPairwiseAssignments a B gs (base + (xs.length - 1)) (by omega) hvars_gs hamo_gs
    have hamo_t : atMostOnePositionIsTrue bt xs :=
      atMostOnePositionIsTrue_congr_of_assignmentsAgreeOnInputs a bt xs (fun v hv => (hbt1 v (by have := hvars_xs v hv; omega)).symm)
        (hamo xs List.mem_cons_self)
    obtain ⟨bh, hbh1, hbh2⟩ :=
      atMostOneSinzClauses_extendPairwiseAssignment bt xs base (fun v hv => by have := hvars_xs v hv; omega) hamo_t
    refine ⟨bh, fun v hv => ?_, ?_⟩
    · rw [hbh1 v (Or.inl hv), hbt1 v (by omega)]
    · intro c hc
      simp only [atMostOneSinzGroupClauses, List.mem_append] at hc
      rcases hc with hc | hc
      · exact hbh2 c hc
      · have hP : ∀ l ∈ c, (fun v => v < base ∨ base + (xs.length - 1) ≤ v) l.1 := by
          intro l hl
          have := atMostOneSinzGroupClauses_variablesAreInputsOrCounters B gs (base + (xs.length - 1)) hvars_gs c hc l hl
          show l.1 < base ∨ base + (xs.length - 1) ≤ l.1
          omega
        rw [clauseEvaluation_congr_of_assignmentsAgreeOnVariables bh bt c _ hP (fun v hv => hbh1 v hv)]
        exact hbt2 c hc

/-- Step (c). For a CNF `R` over variables below `B` and groups over variables below `B`, with the
counters from `base >= B` on, the pairwise clauses hold under `a` iff some assignment agreeing with
`a` below `base` satisfies `R` and the Sinz clauses of the groups. The clauses are read as sets:
the order of a CNF does not matter, so the encodings are instances of this statement. -/
theorem atMostOneGroupClauses_satisfiabilityPreserved_iff (a : Nat → Bool) (R : List (Std.Sat.CNF.Clause Nat)) (B : Nat)
    (hR : ∀ c ∈ R, ∀ l ∈ c, l.1 < B) (gs : List (List Nat)) (hgs : ∀ xs ∈ gs, ∀ v ∈ xs, v < B)
    (base : Nat) (hB : B ≤ base) :
    (∀ c ∈ R ++ atMostOnePairwiseGroupClauses gs, Std.Sat.CNF.Clause.eval a c = true) ↔
      ∃ b : Nat → Bool, (∀ v, v < base → b v = a v) ∧
        ∀ c ∈ R ++ atMostOneSinzGroupClauses base gs, Std.Sat.CNF.Clause.eval b c = true := by
  constructor
  · intro h
    have hamo : ∀ xs ∈ gs, atMostOnePositionIsTrue a xs := by
      intro xs hxs
      apply (atMostOnePairwiseClauses_satisfied_iff_atMostOnePositionTrue a xs).mp
      intro c hc
      exact h c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨xs, hxs, hc⟩))
    obtain ⟨b, hb1, hb2⟩ := atMostOneSinzGroupClauses_extendPairwiseAssignments a B gs base hB hgs hamo
    refine ⟨b, hb1, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · rw [clauseEvaluation_congr_of_assignmentsAgreeOnVariables b a c (fun v => v < B) (hR c hc) (fun v hv => hb1 v (by omega))]
      exact h c (List.mem_append_left _ hc)
    · exact hb2 c hc
  · rintro ⟨b, hb1, hb2⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [clauseEvaluation_congr_of_assignmentsAgreeOnVariables a b c (fun v => v < B) (hR c hc) (fun v hv => (hb1 v (by omega)).symm)]
      exact hb2 c (List.mem_append_left _ hc)
    · obtain ⟨xs, hxs, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨base', hbase'⟩ := atMostOneSinzClauses_ofGroupMember_occurInGroupClauses gs base hxs
      have hAmoB : atMostOnePositionIsTrue b xs :=
        atMostOneSinzClauses_satisfied_impliesAtMostOnePositionTrue b xs base' (fun d hd => hb2 d (List.mem_append_right _ (hbase' d hd)))
      have hAmoA : atMostOnePositionIsTrue a xs :=
        atMostOnePositionIsTrue_congr_of_assignmentsAgreeOnInputs b a xs (fun v hv => hb1 v (by have := hgs xs hxs v hv; omega)) hAmoB
      exact (atMostOnePairwiseClauses_satisfied_iff_atMostOnePositionTrue a xs).mpr hAmoA c hc

/-- Step (c), satisfiability form: the pairwise CNF and the Sinz CNF of the groups are satisfiable
together with `R` for the same main variables (the answers of the encodings agree). -/
theorem atMostOneGroupClauses_satisfiable_iff (R : List (Std.Sat.CNF.Clause Nat)) (B : Nat)
    (hR : ∀ c ∈ R, ∀ l ∈ c, l.1 < B) (gs : List (List Nat)) (hgs : ∀ xs ∈ gs, ∀ v ∈ xs, v < B)
    (base : Nat) (hB : B ≤ base) :
    (∃ a : Nat → Bool, ∀ c ∈ R ++ atMostOnePairwiseGroupClauses gs, Std.Sat.CNF.Clause.eval a c = true) ↔
      ∃ b : Nat → Bool, ∀ c ∈ R ++ atMostOneSinzGroupClauses base gs, Std.Sat.CNF.Clause.eval b c = true := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, -, hb⟩ := (atMostOneGroupClauses_satisfiabilityPreserved_iff a R B hR gs hgs base hB).mp ha
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, (atMostOneGroupClauses_satisfiabilityPreserved_iff b R B hR gs hgs base hB).mpr ⟨b, fun _ _ => rfl, hb⟩⟩

end Cubic.Sat.Spec
