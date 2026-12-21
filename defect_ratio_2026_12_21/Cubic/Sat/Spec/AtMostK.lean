module

public import Cubic.Sat.Spec.Cardinality

@[expose] public section

/-!
# Polarity-generic at-most-k Sinz counter

For each input position in `xs`, the selected literal is counted when its variable has value `p`.
The Sinz clauses are polarity-generic: the input literal `(v, !p)` is true exactly when `v` is not
counted. Soundness and completeness preserve positional counts, including repeated variables, and
state the required counter-variable bounds explicitly.
-/

namespace Cubic.Sat.Spec

/-! ## Clauses -/

/-- Clauses of the counter row `i` (`1 <= i`, `i + 2 <= n`) for the inputs `xs` counted with polarity `p`:
the input clause `x_i -> s(i,0)`, the increment clauses `x_i and s(i-1,j-1) -> s(i,j)` for `1 <= j < k`,
the monotone clauses `s(i-1,j) -> s(i,j)`, and the refutation `x_i -> not s(i-1,k-1)`. Here `x_i` is the
clause literal `(xs.getD i 0, !p)`, true iff the input is not counted. -/
def atMostKSinzCounterRow (xs : List Nat) (p : Bool) (k base i : Nat) : List (Std.Sat.CNF.Clause Nat) :=
  [Std.Sat.CNF.Clause.ofLiterals [(xs.getD i 0, !p), positiveLiteral (base + i * k + 0)]] ++
  (List.range' 1 (k - 1)).map (fun j : Nat =>
    Std.Sat.CNF.Clause.ofLiterals [(xs.getD i 0, !p), negativeLiteral (base + (i - 1) * k + (j - 1)), positiveLiteral (base + i * k + j)]) ++
  (List.range k).map (fun j : Nat => Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (base + (i - 1) * k + j), positiveLiteral (base + i * k + j)]) ++
  [Std.Sat.CNF.Clause.ofLiterals [(xs.getD i 0, !p), negativeLiteral (base + (i - 1) * k + (k - 1))]]

/-- C++ `CnfBuilder::add_at_most_k_sinz_lits`: The Sinz sequential counter for "at most `k` of `xs` are counted", for `2 <= xs.length`. Counter cell
`(i, j)` is `base + i * k + j`. The clauses: the input clause of row 0 and the units of row 0, the rows
`1 <= i <= n - 2`, and the refutation of the last input. -/
def atMostKSinzClauses (xs : List Nat) (p : Bool) (k base : Nat) : List (Std.Sat.CNF.Clause Nat) :=
  [Std.Sat.CNF.Clause.ofLiterals [(xs.getD 0 0, !p), positiveLiteral (base + 0 * k + 0)]] ++
  (List.range' 1 (k - 1)).map (fun j : Nat => Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (base + 0 * k + j)]) ++
  (List.range' 1 (xs.length - 2)).flatMap (atMostKSinzCounterRow xs p k base) ++
  [Std.Sat.CNF.Clause.ofLiterals [(xs.getD (xs.length - 1) 0, !p), negativeLiteral (base + (xs.length - 2) * k + (k - 1))]]

/-- C++ `CnfBuilder::add_at_most_k_lits`: The clauses of "at most `k` of `xs` are counted" with polarity `p`: pairwise clauses for at most
`thr` inputs, the units for `k = 0`, nothing when `xs.length <= k`, and otherwise the Sinz counter. -/
def atMostKLiteralClauses (thr : Nat) (xs : List Nat) (p : Bool) (k base : Nat) : List (Std.Sat.CNF.Clause Nat) :=
  if xs.length ≤ thr then atMostLiteralPositionClauses (xs.map fun x => (x, p)) k
  else if k = 0 then xs.map (fun x => Std.Sat.CNF.Clause.ofLiterals [(x, !p)])
  else if xs.length ≤ k then []
  else atMostKSinzClauses xs p k base

/-- Number of counter cells of `atMostKLiteralClauses`: none when the Sinz counter is not used. -/
def atMostKLiteralAuxiliaryVariableCount (thr : Nat) (xs : List Nat) (k : Nat) : Nat :=
  if xs.length ≤ thr ∨ k = 0 ∨ xs.length ≤ k then 0 else (xs.length - 1) * k

/-! ## Basic lemmas -/

/-- The clause literal `(v, !p)` is true under `a` iff the counted literal `(v, p)` is false. -/
theorem negatedCountedLiteral_true_iff_countedLiteralFalse (a : Nat → Bool) (v : Nat) (p : Bool) :
    (a v == !p) = true ↔ (a v == p) = false := by
  cases hv : a v <;> cases p <;> simp

/-- `(b == q) = true` is `b = q` for Bool. -/
theorem boolEquality_true_iff_equal (b q : Bool) : (b == q) = true ↔ b = q := by
  cases b <;> cases q <;> simp

/-- Clause evaluation of a one-literal clause. -/
theorem oneLiteralClause_satisfied_iff_literalTrue (a : Nat → Bool) (u : Nat) (p : Bool) :
    Std.Sat.CNF.Clause.eval a (Std.Sat.CNF.Clause.ofLiterals [(u, p)]) = true ↔ (a u == p) = true := by
  rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
  simp [← Std.Sat.CNF.Clause.mem_literals_iff]

/-- Clause evaluation of a two-literal clause. -/
theorem twoLiteralClause_satisfied_iff_someLiteralTrue (a : Nat → Bool) (u v : Nat) (p q : Bool) :
    Std.Sat.CNF.Clause.eval a (Std.Sat.CNF.Clause.ofLiterals [(u, p), (v, q)]) = true ↔
      ((a u == p) = true ∨ (a v == q) = true) := by
  rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
  simp [← Std.Sat.CNF.Clause.mem_literals_iff]

/-- Clause evaluation of a three-literal clause. -/
theorem threeLiteralClause_satisfied_iff_someLiteralTrue (a : Nat → Bool) (u v w : Nat) (p q r : Bool) :
    Std.Sat.CNF.Clause.eval a (Std.Sat.CNF.Clause.ofLiterals [(u, p), (v, q), (w, r)]) = true ↔
      ((a u == p) = true ∨ (a v == q) = true ∨ (a w == r) = true) := by
  rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
  simp [← Std.Sat.CNF.Clause.mem_literals_iff]

/-- An input `xs.getD i 0` with `i < xs.length` is an element of `xs`. -/
theorem atMostKInputAtPosition_mem_of_positionInBounds (xs : List Nat) (i : Nat) (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Prefix counts of the counted inputs: the number of true `x i` with `i < m`. -/
def atMostKPrefixTrueCount (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => atMostKPrefixTrueCount x m + (x m).toNat

theorem atMostKPrefixTrueCount_succ (x : Nat → Bool) (m : Nat) :
    atMostKPrefixTrueCount x (m + 1) = atMostKPrefixTrueCount x m + (x m).toNat := rfl

theorem atMostKPrefixTrueCount_monotone (x : Nat → Bool) {m m' : Nat} (h : m ≤ m') :
    atMostKPrefixTrueCount x m ≤ atMostKPrefixTrueCount x m' := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    show atMostKPrefixTrueCount x m ≤ atMostKPrefixTrueCount x (j + 1)
    have := atMostKPrefixTrueCount_succ x j
    omega

/-- The prefix count of the counted inputs of `xs` at a length `m <= xs.length`. -/
theorem atMostKPrefixTrueCount_eq_countInListPrefix (xs : List Nat) (a : Nat → Bool) (p : Bool) :
    ∀ m, m ≤ xs.length →
      atMostKPrefixTrueCount (fun i => (a (xs.getD i 0) == p)) m = (xs.take m).countP (fun v => a v == p)
  | 0, _ => by simp [atMostKPrefixTrueCount]
  | m + 1, h => by
    have hm : m < xs.length := h
    have hg : xs.getD m 0 = xs[m] := by simp [List.getD_eq_getElem?_getD, hm]
    rw [atMostKPrefixTrueCount_succ, atMostKPrefixTrueCount_eq_countInListPrefix xs a p m (by omega), List.take_add_one, List.countP_append, hg]
    cases ha : a xs[m] <;> cases p <;> simp [ha, List.getElem?_eq_getElem hm]

/-- The counted literals `(x, p)` of `xs` are true exactly for the counted variables. -/
theorem atMostKLiteralPositionCount_eq_inputPositionCount (xs : List Nat) (p : Bool) (a : Nat → Bool) :
    (xs.map fun x => (x, p)).countP (fun l => a l.1 == l.2) = xs.countP (fun v => a v == p) := by
  rw [List.countP_map]
  congr 1

/-! ## Membership in the counter -/

/-- Membership in a counter row, by the four clause kinds. -/
theorem atMostKSinzCounterRow_membership (xs : List Nat) (p : Bool) (k base r : Nat) (c : Std.Sat.CNF.Clause Nat) :
    c ∈ atMostKSinzCounterRow xs p k base r ↔
      (c = Std.Sat.CNF.Clause.ofLiterals [(xs.getD r 0, !p), positiveLiteral (base + r * k + 0)] ∨
       (∃ j, 1 ≤ j ∧ j < k ∧
          c = Std.Sat.CNF.Clause.ofLiterals [(xs.getD r 0, !p), negativeLiteral (base + (r - 1) * k + (j - 1)), positiveLiteral (base + r * k + j)]) ∨
       (∃ j, j < k ∧ c = Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (base + (r - 1) * k + j), positiveLiteral (base + r * k + j)]) ∨
       c = Std.Sat.CNF.Clause.ofLiterals [(xs.getD r 0, !p), negativeLiteral (base + (r - 1) * k + (k - 1))]) := by
  unfold atMostKSinzCounterRow
  simp only [List.mem_append, List.mem_map, List.mem_range'_1, List.mem_range, List.mem_singleton]
  constructor
  · intro h
    rcases h with ((h | h) | h) | h
    · exact Or.inl h
    · obtain ⟨j, hj, h⟩ := h
      exact Or.inr (Or.inl ⟨j, by omega, by omega, h.symm⟩)
    · obtain ⟨j, hj, h⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨j, hj, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro h
    rcases h with h | ⟨j, hj1, hj2, h⟩ | ⟨j, hj, h⟩ | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr ⟨j, ⟨by omega, by omega⟩, h.symm⟩))
    · exact Or.inl (Or.inr ⟨j, hj, h.symm⟩)
    · exact Or.inr h

/-- Membership in the Sinz counter, by the four clause groups. -/
theorem atMostKSinzClauses_membership (xs : List Nat) (p : Bool) (k base : Nat) (c : Std.Sat.CNF.Clause Nat)
    (hc : c ∈ atMostKSinzClauses xs p k base) :
    c = Std.Sat.CNF.Clause.ofLiterals [(xs.getD 0 0, !p), positiveLiteral (base + 0 * k + 0)] ∨
      (∃ j, 1 ≤ j ∧ j < k ∧ c = Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (base + 0 * k + j)]) ∨
      (∃ r, 1 ≤ r ∧ r + 2 ≤ xs.length ∧ c ∈ atMostKSinzCounterRow xs p k base r) ∨
      c = Std.Sat.CNF.Clause.ofLiterals [(xs.getD (xs.length - 1) 0, !p), negativeLiteral (base + (xs.length - 2) * k + (k - 1))] := by
  unfold atMostKSinzClauses at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1,
    List.mem_singleton] at hc
  rcases hc with ((h | ⟨j, hj, h⟩) | ⟨r, hr, hcr⟩) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨j, by omega, by omega, h.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r, by omega, by omega, hcr⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- The clauses of the counter row `r` are members of `atMostKSinzClauses`. -/
theorem atMostKSinzCounterRow_mem_of_validPosition (xs : List Nat) (p : Bool) (k base r : Nat) (c : Std.Sat.CNF.Clause Nat)
    (hr1 : 1 ≤ r) (hr2 : r + 2 ≤ xs.length) (hc : c ∈ atMostKSinzCounterRow xs p k base r) :
    c ∈ atMostKSinzClauses xs p k base := by
  unfold atMostKSinzClauses
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨r, List.mem_range'_1.mpr ⟨hr1, by omega⟩, hc⟩))

/-! ## Soundness -/

/-- Core of the Sinz soundness, on abstract cells: `x i` is the counted input `i` and `s i j` the counter
cell. The implications force `s i j` to be true when at least `j + 1` of `x 0 .. x i` are true; the
refutation in row `r` then bounds the prefix count by `k`. -/
theorem atMostKSinzAbstractCounter_satisfied_impliesCountAtMost (x : Nat → Bool) (s : Nat → Nat → Bool) (k n : Nat) (hk : 1 ≤ k)
    (H0 : x 0 = true → s 0 0 = true)
    (Hrow : ∀ r, 1 ≤ r → r + 2 ≤ n →
      (x r = true → s r 0 = true) ∧
      (∀ j, 1 ≤ j → j < k → x r = true → s (r - 1) (j - 1) = true → s r j = true) ∧
      (∀ j, j < k → s (r - 1) j = true → s r j = true) ∧
      (x r = true → s (r - 1) (k - 1) = false))
    (Hlast : x (n - 1) = true → s (n - 2) (k - 1) = false) :
    atMostKPrefixTrueCount x n ≤ k := by
  have P : ∀ i, i + 2 ≤ n → ∀ j, j < k → j + 1 ≤ atMostKPrefixTrueCount x (i + 1) → s i j = true := by
    intro i
    induction i with
    | zero =>
      intro _ j hjk hle
      have h1 : atMostKPrefixTrueCount x (0 + 1) = (x 0).toNat := by simp [atMostKPrefixTrueCount]
      rw [h1] at hle
      have hx0 : x 0 = true := by
        cases hx : x 0
        · rw [hx, Bool.toNat_false] at hle
          exfalso
          omega
        · rfl
      have hj : j = 0 := by
        rw [hx0, Bool.toNat_true] at hle
        omega
      subst hj
      exact H0 hx0
    | succ i ih =>
      intro hi j hjk hle
      have hr := Hrow (i + 1) (by omega) hi
      simp only [Nat.add_sub_cancel] at hr
      rw [atMostKPrefixTrueCount_succ] at hle
      by_cases hxr : x (i + 1) = true
      · rw [hxr, Bool.toNat_true] at hle
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · subst h0
          exact hr.1 hxr
        · have hprev := ih (by omega) (j - 1) (by omega) (by omega)
          exact hr.2.1 j hpos hjk hxr hprev
      · have hf : x (i + 1) = false := by simpa using hxr
        rw [hf, Bool.toNat_false, Nat.add_zero] at hle
        exact hr.2.2.1 j hjk (ih (by omega) j hjk hle)
  have R : ∀ r, 1 ≤ r → r + 1 ≤ n → x r = true → s (r - 1) (k - 1) = false := by
    intro r hr1 hrn hxr
    by_cases h2 : r + 2 ≤ n
    · exact (Hrow r hr1 h2).2.2.2 hxr
    · have e1 : n - 1 = r := by omega
      have e2 : n - 2 = r - 1 := by omega
      have h3 := Hlast (by rw [e1]; exact hxr)
      rw [e2] at h3
      exact h3
  have Q : ∀ m, m ≤ n → atMostKPrefixTrueCount x m ≤ k := by
    intro m
    induction m with
    | zero => intro _; simp [atMostKPrefixTrueCount]
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      rw [atMostKPrefixTrueCount_succ]
      by_cases hxm : x m = true
      · rw [hxm, Bool.toNat_true]
        refine Decidable.byContradiction fun hcon => ?_
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · subst h0
          simp [atMostKPrefixTrueCount] at hcon
          omega
        · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
          have hP := P q (by omega) (k - 1) (by omega) (by omega)
          have hR := R (q + 1) (by omega) (by omega) hxm
          simp only [Nat.add_sub_cancel] at hR
          rw [hR] at hP
          exact absurd hP (by decide)
      · have hf : x m = false := by simpa using hxm
        rw [hf, Bool.toNat_false, Nat.add_zero]
        exact ih'
  exact Q n (Nat.le_refl _)

/-- Soundness of the Sinz counter: if its clauses are satisfied by `a`, at most `k` inputs are counted. -/
theorem atMostKSinzClauses_satisfied_impliesCountAtMost (xs : List Nat) (p : Bool) (k base : Nat) (a : Nat → Bool) (hk : 1 ≤ k)
    (h : ∀ c ∈ atMostKSinzClauses xs p k base, Std.Sat.CNF.Clause.eval a c = true) :
    xs.countP (fun v => a v == p) ≤ k := by
  have hA : Std.Sat.CNF.Clause.ofLiterals [(xs.getD 0 0, !p), positiveLiteral (base + 0 * k + 0)] ∈ atMostKSinzClauses xs p k base := by
    unfold atMostKSinzClauses
    simp
  have hD : Std.Sat.CNF.Clause.ofLiterals [(xs.getD (xs.length - 1) 0, !p), negativeLiteral (base + (xs.length - 2) * k + (k - 1))] ∈
      atMostKSinzClauses xs p k base := by
    unfold atMostKSinzClauses
    simp
  have hpref : atMostKPrefixTrueCount (fun i => (a (xs.getD i 0) == p)) xs.length ≤ k := by
    refine atMostKSinzAbstractCounter_satisfied_impliesCountAtMost (fun i => (a (xs.getD i 0) == p)) (fun i j => a (base + i * k + j)) k
      xs.length hk ?_ ?_ ?_
    · intro hx
      rcases (twoLiteralClause_satisfied_iff_someLiteralTrue a _ _ _ _).mp (h _ hA) with h1 | h1
      · have h2 := (negatedCountedLiteral_true_iff_countedLiteralFalse _ _ _).mp h1
        exact absurd hx (by simp only [h2, Bool.false_eq_true, not_false_eq_true])
      · simpa using h1
    · intro r hr1 hr2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hx
        have hm : Std.Sat.CNF.Clause.ofLiterals [(xs.getD r 0, !p), positiveLiteral (base + r * k + 0)] ∈ atMostKSinzCounterRow xs p k base r := by
          rw [atMostKSinzCounterRow_membership]
          exact Or.inl rfl
        rcases (twoLiteralClause_satisfied_iff_someLiteralTrue a _ _ _ _).mp (h _ (atMostKSinzCounterRow_mem_of_validPosition xs p k base r _ hr1 hr2 hm)) with
          h1 | h1
        · have h2 := (negatedCountedLiteral_true_iff_countedLiteralFalse _ _ _).mp h1
          exact absurd hx (by simp only [h2, Bool.false_eq_true, not_false_eq_true])
        · simpa using h1
      · intro j hj1 hjk hx hs
        have hm : Std.Sat.CNF.Clause.ofLiterals [(xs.getD r 0, !p), negativeLiteral (base + (r - 1) * k + (j - 1)),
            positiveLiteral (base + r * k + j)] ∈ atMostKSinzCounterRow xs p k base r := by
          rw [atMostKSinzCounterRow_membership]
          exact Or.inr (Or.inl ⟨j, hj1, hjk, rfl⟩)
        rcases (threeLiteralClause_satisfied_iff_someLiteralTrue a _ _ _ _ _ _).mp (h _ (atMostKSinzCounterRow_mem_of_validPosition xs p k base r _ hr1 hr2 hm)) with
          h1 | h1 | h1
        · have h2 := (negatedCountedLiteral_true_iff_countedLiteralFalse _ _ _).mp h1
          exact absurd hx (by simp only [h2, Bool.false_eq_true, not_false_eq_true])
        · have h2 := (boolEquality_true_iff_equal _ _).mp h1
          exact absurd hs (by simp only [h2, Bool.false_eq_true, not_false_eq_true])
        · simpa using h1
      · intro j hjk hs
        have hm : Std.Sat.CNF.Clause.ofLiterals [negativeLiteral (base + (r - 1) * k + j), positiveLiteral (base + r * k + j)] ∈
            atMostKSinzCounterRow xs p k base r := by
          rw [atMostKSinzCounterRow_membership]
          exact Or.inr (Or.inr (Or.inl ⟨j, hjk, rfl⟩))
        rcases (twoLiteralClause_satisfied_iff_someLiteralTrue a _ _ _ _).mp (h _ (atMostKSinzCounterRow_mem_of_validPosition xs p k base r _ hr1 hr2 hm)) with
          h1 | h1
        · have h2 := (boolEquality_true_iff_equal _ _).mp h1
          exact absurd hs (by simp only [h2, Bool.false_eq_true, not_false_eq_true])
        · simpa using h1
      · intro hx
        have hm : Std.Sat.CNF.Clause.ofLiterals [(xs.getD r 0, !p), negativeLiteral (base + (r - 1) * k + (k - 1))] ∈
            atMostKSinzCounterRow xs p k base r := by
          rw [atMostKSinzCounterRow_membership]
          exact Or.inr (Or.inr (Or.inr rfl))
        rcases (twoLiteralClause_satisfied_iff_someLiteralTrue a _ _ _ _).mp (h _ (atMostKSinzCounterRow_mem_of_validPosition xs p k base r _ hr1 hr2 hm)) with
          h1 | h1
        · have h2 := (negatedCountedLiteral_true_iff_countedLiteralFalse _ _ _).mp h1
          exact absurd hx (by simp only [h2, Bool.false_eq_true, not_false_eq_true])
        · exact (boolEquality_true_iff_equal _ _).mp h1
    · intro hx
      rcases (twoLiteralClause_satisfied_iff_someLiteralTrue a _ _ _ _).mp (h _ hD) with h1 | h1
      · have h2 := (negatedCountedLiteral_true_iff_countedLiteralFalse _ _ _).mp h1
        exact absurd hx (by simp only [h2, Bool.false_eq_true, not_false_eq_true])
      · exact (boolEquality_true_iff_equal _ _).mp h1
  rw [atMostKPrefixTrueCount_eq_countInListPrefix xs a p xs.length (Nat.le_refl _), List.take_length] at hpref
  exact hpref

/-! ## Completeness -/

/-- The cell `base + i * k + j` with `j < k` (`k > 0`): its index and column are `i` and `j`. -/
theorem atMostKCounterCellIndex_divMod (k i j : Nat) (hk : 0 < k) (hj : j < k) :
    (i * k + j) / k = i ∧ (i * k + j) % k = j := by
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- A counter cell `base + i * k + j` with `i + 2 <= xs.length` and `j < k` lies in the cell range of
`atMostKSinzClauses`. -/
theorem atMostKCounterCellVariableBounds (xs : List Nat) (k base i j : Nat) (hi : i + 2 ≤ xs.length) (hj : j < k) :
    base ≤ base + i * k + j ∧ base + i * k + j < base + (xs.length - 1) * k := by
  have h1 : (i + 1) * k ≤ (xs.length - 1) * k := Nat.mul_le_mul_right k (by omega)
  have h2 : (i + 1) * k = i * k + k := Nat.succ_mul i k
  constructor <;> omega

/-- Completeness of the Sinz counter: with at most `k` counted inputs, the assignment `b` that agrees with `a`
below `base` and sets the cell `(i, j)` to "at least `j + 1` of the first `i + 1` inputs are counted"
satisfies every clause; all literals are below `base + (n - 1) * k`. -/
theorem atMostKSinzClauses_extendAssignment_withVariableBounds (xs : List Nat) (p : Bool) (k base : Nat) (a : Nat → Bool) (hk : 1 ≤ k)
    (hn : 2 ≤ xs.length) (hx : ∀ v ∈ xs, v < base) (hc : xs.countP (fun v => a v == p) ≤ k) :
    ∃ b : Nat → Bool, (∀ v, v < base → b v = a v) ∧
      (∀ c ∈ atMostKSinzClauses xs p k base, ∀ l ∈ c, l.1 < base + (xs.length - 1) * k) ∧
      ∀ c ∈ atMostKSinzClauses xs p k base, Std.Sat.CNF.Clause.eval b c = true := by
  have hk0 : 0 < k := hk
  have hc' : atMostKPrefixTrueCount (fun i => (a (xs.getD i 0) == p)) xs.length ≤ k := by
    rw [atMostKPrefixTrueCount_eq_countInListPrefix xs a p xs.length (Nat.le_refl _), List.take_length]
    exact hc
  obtain ⟨x, hxdef⟩ : ∃ x : Nat → Bool, x = fun i => (a (xs.getD i 0) == p) := ⟨_, rfl⟩
  rw [← hxdef] at hc'
  have hxget : ∀ i, x i = (a (xs.getD i 0) == p) := fun i => by rw [hxdef]
  have hmem : ∀ i (hi : i < xs.length), xs.getD i 0 < base := fun i hi =>
    hx _ (atMostKInputAtPosition_mem_of_positionInBounds xs i hi)
  obtain ⟨b, hbdef⟩ : ∃ b : Nat → Bool, b = fun v => if v < base then a v else
      decide ((v - base) % k + 1 ≤ atMostKPrefixTrueCount x ((v - base) / k + 1)) := ⟨_, rfl⟩
  have hb0 : ∀ v, v < base → b v = a v := fun v hv => by
    rw [hbdef]
    simp [hv]
  have hbx : ∀ i (hi : i < xs.length), (b (xs.getD i 0) == p) = x i := fun i hi => by
    rw [hb0 _ (hmem i hi), hxget]
  have hb : ∀ i j, j < k → b (base + i * k + j) = decide (j + 1 ≤ atMostKPrefixTrueCount x (i + 1)) := by
    intro i j hj
    have hnlt : ¬ (base + i * k + j < base) :=
      Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right base (i * k)) (Nat.le_add_right _ j))
    rw [hbdef]
    dsimp only
    rw [ite_eq_right hnlt, Nat.add_assoc, Nat.add_sub_cancel_left, (atMostKCounterCellIndex_divMod k i j hk0 hj).1,
      (atMostKCounterCellIndex_divMod k i j hk0 hj).2]
  have hcap : ∀ m, m ≤ xs.length → atMostKPrefixTrueCount x m ≤ k := fun m hm =>
    Nat.le_trans (atMostKPrefixTrueCount_monotone x hm) hc'
  have hone : atMostKPrefixTrueCount x (0 + 1) ≤ 1 := by
    rw [atMostKPrefixTrueCount_succ]
    simp only [atMostKPrefixTrueCount, Nat.zero_add]
    cases x 0 <;> simp
  have hall : ∀ c ∈ atMostKSinzClauses xs p k base, Std.Sat.CNF.Clause.eval b c = true ∧
      ∀ l ∈ c, l.1 < base + (xs.length - 1) * k := by
    intro c hc'
    rcases atMostKSinzClauses_membership xs p k base c hc' with rfl | ⟨j, hj1, hjk, rfl⟩ | ⟨r, hr1, hr2, hcr⟩ | rfl
    · -- the input clause of row 0
      refine ⟨(twoLiteralClause_satisfied_iff_someLiteralTrue b _ _ _ _).mpr ?_, ?_⟩
      · rw [negatedCountedLiteral_true_iff_countedLiteralFalse, hbx 0 (by omega), hb 0 0 hk0]
        by_cases h0 : x 0 = true
        · right
          rw [boolEquality_true_iff_equal, decide_eq_true_eq]
          simp [atMostKPrefixTrueCount, h0]
        · left
          simpa using h0
      · intro l hl
        simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact Nat.lt_of_lt_of_le (hmem 0 (by omega)) (by omega)
        · exact (atMostKCounterCellVariableBounds xs k base 0 0 (by omega) hk0).2
    · -- a unit of row 0
      refine ⟨(oneLiteralClause_satisfied_iff_literalTrue b _ _).mpr ?_, ?_⟩
      · rw [hb 0 j hjk, boolEquality_true_iff_equal, decide_eq_false_iff_not]
        intro h
        omega
      · intro l hl
        simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_singleton] at hl
        rw [hl]
        exact (atMostKCounterCellVariableBounds xs k base 0 j (by omega) hjk).2
    · rcases (atMostKSinzCounterRow_membership xs p k base r c).mp hcr with rfl | ⟨j, hj1, hjk, rfl⟩ | ⟨j, hjk, rfl⟩ | rfl
      · -- the input clause of row r
        refine ⟨(twoLiteralClause_satisfied_iff_someLiteralTrue b _ _ _ _).mpr ?_, ?_⟩
        · rw [negatedCountedLiteral_true_iff_countedLiteralFalse, hbx r (by omega), hb r 0 hk0]
          by_cases hxr : x r = true
          · right
            rw [boolEquality_true_iff_equal, decide_eq_true_eq, atMostKPrefixTrueCount_succ, hxr, Bool.toNat_true]
            omega
          · left
            simpa using hxr
        · intro l hl
          simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact Nat.lt_of_lt_of_le (hmem r (by omega)) (by omega)
          · exact (atMostKCounterCellVariableBounds xs k base r 0 hr2 hk0).2
      · -- the increment clause of row r
        have hA := hb (r - 1) (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega, show r - 1 + 1 = r by omega] at hA
        have hB := hb r j hjk
        refine ⟨(threeLiteralClause_satisfied_iff_someLiteralTrue b _ _ _ _ _ _).mpr ?_, ?_⟩
        · rw [negatedCountedLiteral_true_iff_countedLiteralFalse, hbx r (by omega), hA, hB]
          by_cases hxr : x r = true
          · by_cases hpj : j ≤ atMostKPrefixTrueCount x r
            · right
              right
              rw [boolEquality_true_iff_equal, decide_eq_true_eq, atMostKPrefixTrueCount_succ, hxr, Bool.toNat_true]
              omega
            · right
              left
              rw [boolEquality_true_iff_equal, decide_eq_false_iff_not]
              exact hpj
          · left
            simpa using hxr
        · intro l hl
          simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact Nat.lt_of_lt_of_le (hmem r (by omega)) (by omega)
          · exact (atMostKCounterCellVariableBounds xs k base (r - 1) (j - 1) (by omega) (by omega)).2
          · exact (atMostKCounterCellVariableBounds xs k base r j hr2 hjk).2
      · -- the monotone clause of row r
        have hA := hb (r - 1) j hjk
        rw [show r - 1 + 1 = r by omega] at hA
        have hB := hb r j hjk
        refine ⟨(twoLiteralClause_satisfied_iff_someLiteralTrue b _ _ _ _).mpr ?_, ?_⟩
        · rw [hA, hB]
          by_cases hpj : j + 1 ≤ atMostKPrefixTrueCount x r
          · right
            rw [boolEquality_true_iff_equal, decide_eq_true_eq]
            exact Nat.le_trans hpj (atMostKPrefixTrueCount_monotone x (Nat.le_succ r))
          · left
            rw [boolEquality_true_iff_equal, decide_eq_false_iff_not]
            exact hpj
        · intro l hl
          simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact (atMostKCounterCellVariableBounds xs k base (r - 1) j (by omega) hjk).2
          · exact (atMostKCounterCellVariableBounds xs k base r j hr2 hjk).2
      · -- the refutation of a (k+1)-st input in row r
        have hA := hb (r - 1) (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega, show r - 1 + 1 = r by omega] at hA
        refine ⟨(twoLiteralClause_satisfied_iff_someLiteralTrue b _ _ _ _).mpr ?_, ?_⟩
        · rw [negatedCountedLiteral_true_iff_countedLiteralFalse, hbx r (by omega), hA]
          by_cases hxr : x r = true
          · right
            rw [boolEquality_true_iff_equal, decide_eq_false_iff_not]
            have h1 := atMostKPrefixTrueCount_succ x r
            have h3 := hcap (r + 1) (by omega)
            rw [hxr, Bool.toNat_true] at h1
            omega
          · left
            simpa using hxr
        · intro l hl
          simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact Nat.lt_of_lt_of_le (hmem r (by omega)) (by omega)
          · exact (atMostKCounterCellVariableBounds xs k base (r - 1) (k - 1) (by omega) (by omega)).2
    · -- the last input clause
      have hA := hb (xs.length - 2) (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, show xs.length - 2 + 1 = xs.length - 1 by omega] at hA
      refine ⟨(twoLiteralClause_satisfied_iff_someLiteralTrue b _ _ _ _).mpr ?_, ?_⟩
      · rw [negatedCountedLiteral_true_iff_countedLiteralFalse, hbx (xs.length - 1) (by omega), hA]
        by_cases hxr : x (xs.length - 1) = true
        · right
          rw [boolEquality_true_iff_equal, decide_eq_false_iff_not]
          have h1 := atMostKPrefixTrueCount_succ x (xs.length - 1)
          rw [show xs.length - 1 + 1 = xs.length by omega, hxr, Bool.toNat_true] at h1
          omega
        · left
          simpa using hxr
      · intro l hl
        simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact Nat.lt_of_lt_of_le (hmem (xs.length - 1) (by omega)) (by omega)
        · exact (atMostKCounterCellVariableBounds xs k base (xs.length - 2) (k - 1) (by omega) (by omega)).2
  exact ⟨b, hb0, fun c hc' l hl => (hall c hc').2 l hl, fun c hc' => (hall c hc').1⟩

/-! ## Literal ranges -/

/-- Every literal of the Sinz counter is an input or a counter cell. -/
theorem atMostKSinzClauses_variablesAreInputsOrCounterCells (xs : List Nat) (p : Bool) (k base : Nat) (hn : 2 ≤ xs.length) (hk : 1 ≤ k) :
    ∀ c ∈ atMostKSinzClauses xs p k base, ∀ l ∈ c,
      l.1 ∈ xs ∨ (base ≤ l.1 ∧ l.1 < base + (xs.length - 1) * k) := by
  intro c hc l hl
  rcases atMostKSinzClauses_membership xs p k base c hc with rfl | ⟨j, hj1, hjk, rfl⟩ | ⟨r, hr1, hr2, hcr⟩ | rfl
  · simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl (atMostKInputAtPosition_mem_of_positionInBounds xs 0 (by omega))
    · exact Or.inr (atMostKCounterCellVariableBounds xs k base 0 0 (by omega) (by omega))
  · simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_singleton] at hl
    rw [hl]
    exact Or.inr (atMostKCounterCellVariableBounds xs k base 0 j (by omega) hjk)
  · rcases (atMostKSinzCounterRow_membership xs p k base r c).mp hcr with rfl | ⟨j, hj1, hjk, rfl⟩ | ⟨j, hjk, rfl⟩ | rfl
    · simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inl (atMostKInputAtPosition_mem_of_positionInBounds xs r (by omega))
      · exact Or.inr (atMostKCounterCellVariableBounds xs k base r 0 hr2 (by omega))
    · simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl (atMostKInputAtPosition_mem_of_positionInBounds xs r (by omega))
      · exact Or.inr (atMostKCounterCellVariableBounds xs k base (r - 1) (j - 1) (by omega) (by omega))
      · exact Or.inr (atMostKCounterCellVariableBounds xs k base r j hr2 hjk)
    · simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inr (atMostKCounterCellVariableBounds xs k base (r - 1) j (by omega) hjk)
      · exact Or.inr (atMostKCounterCellVariableBounds xs k base r j hr2 hjk)
    · simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inl (atMostKInputAtPosition_mem_of_positionInBounds xs r (by omega))
      · exact Or.inr (atMostKCounterCellVariableBounds xs k base (r - 1) (k - 1) (by omega) (by omega))
  · simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl (atMostKInputAtPosition_mem_of_positionInBounds xs (xs.length - 1) (by omega))
    · exact Or.inr (atMostKCounterCellVariableBounds xs k base (xs.length - 2) (k - 1) (by omega) (by omega))

end Cubic.Sat.Spec
