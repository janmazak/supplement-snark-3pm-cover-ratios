module

public import Cubic.Sat.Spec.Clauses

@[expose] public section

/-!
# Pairwise cardinality clauses over literal lists

The generators use positional subsets, preserving their recursive list order. A literal `(v, b)` is
true under `a` iff `a v = b`; each selected set contributes the clause containing the negation of
each selected literal.
-/

namespace Cubic.Sat.Spec

/-- Sublists with exactly `j` elements, enumerated in order by positions. -/
def choosePositionSubsets {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | j + 1, x :: xs =>
    (choosePositionSubsets j xs).map (x :: ·) ++ choosePositionSubsets (j + 1) xs

/-- Clauses saying that at most `k` of `lits` are true: for each `k + 1` positions, one of their
literals is false. No clauses are generated when `lits.length ≤ k`. -/
def atMostLiteralPositionClauses (lits : List (Nat × Bool)) (k : Nat) :
    List (Std.Sat.CNF.Clause Nat) :=
  (choosePositionSubsets (k + 1) lits).map fun S : List (Nat × Bool) =>
    Std.Sat.CNF.Clause.ofLiterals (S.map fun l => (l.1, !l.2))

/-- Every selection of `j` positions is a sublist. -/
theorem choosePositionSubsets_areSublists {α : Type} :
    ∀ (ls : List α) (j : Nat) (S : List α), S ∈ choosePositionSubsets j ls → List.Sublist S ls
  | _, 0, S, h => by
    simp only [choosePositionSubsets, List.mem_singleton] at h
    subst h
    exact List.nil_sublist _
  | [], j + 1, S, h => by simp [choosePositionSubsets] at h
  | x :: xs, j + 1, S, h => by
    simp only [choosePositionSubsets, List.mem_append, List.mem_map] at h
    rcases h with ⟨T, hT, rfl⟩ | h
    · exact List.Sublist.cons_cons x (choosePositionSubsets_areSublists xs j T hT)
    · exact List.Sublist.cons x (choosePositionSubsets_areSublists xs (j + 1) S h)

/-- Every selection of `j` positions has exactly `j` elements. -/
theorem choosePositionSubsets_haveRequestedLength {α : Type} :
    ∀ (ls : List α) (j : Nat) (S : List α), S ∈ choosePositionSubsets j ls → S.length = j
  | _, 0, S, h => by
    simp only [choosePositionSubsets, List.mem_singleton] at h
    subst h
    rfl
  | [], j + 1, S, h => by simp [choosePositionSubsets] at h
  | x :: xs, j + 1, S, h => by
    simp only [choosePositionSubsets, List.mem_append, List.mem_map] at h
    rcases h with ⟨T, hT, rfl⟩ | h
    · simp [choosePositionSubsets_haveRequestedLength xs j T hT]
    · exact choosePositionSubsets_haveRequestedLength xs (j + 1) S h

/-- If at least `j` elements satisfy `P`, some selection of `j` positions satisfies `P` on all of
its elements. -/
theorem existsChoosePositionSubset_satisfyingPredicate (P : Nat × Bool → Bool) :
    ∀ (ls : List (Nat × Bool)) (j : Nat), j ≤ ls.countP P →
      ∃ S, S ∈ choosePositionSubsets j ls ∧ ∀ l ∈ S, P l = true
  | _, 0, _ => ⟨[], by simp [choosePositionSubsets], by simp⟩
  | [], j + 1, h => by simp at h
  | x :: xs, j + 1, h => by
    by_cases hx : P x = true
    · rw [List.countP_cons, ite_eq_left hx] at h
      obtain ⟨T, hT, hTP⟩ := existsChoosePositionSubset_satisfyingPredicate P xs j (by omega)
      refine ⟨x :: T, ?_, ?_⟩
      · simp only [choosePositionSubsets, List.mem_append, List.mem_map]
        exact Or.inl ⟨T, hT, rfl⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hx
        · exact hTP l hl
    · rw [List.countP_cons, ite_eq_right hx] at h
      obtain ⟨S, hS, hSP⟩ := existsChoosePositionSubset_satisfyingPredicate P xs (j + 1) h
      refine ⟨S, ?_, hSP⟩
      simp only [choosePositionSubsets, List.mem_append]
      exact Or.inr hS

/-- A clause is satisfied iff one of its literals is true. -/
theorem clauseSatisfied_iff_someLiteralTrue (a : Nat → Bool) :
    ∀ c : Std.Sat.CNF.Clause Nat,
      Std.Sat.CNF.Clause.eval a c = true ↔ ∃ l ∈ c, (a l.1 == l.2) = true
  | c => by
    rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
    simp

/-- The pairwise at-most-`k` clauses are satisfied iff at most `k` input literal positions are
true. Repeated variables or literals are counted once per occurrence in `lits`. -/
theorem atMostLiteralPositionClauses_satisfied_iff_truePositionCountAtMost
    (a : Nat → Bool) (lits : List (Nat × Bool)) (k : Nat) :
    (∀ c ∈ atMostLiteralPositionClauses lits k, Std.Sat.CNF.Clause.eval a c = true) ↔
      lits.countP (fun l => a l.1 == l.2) ≤ k := by
  constructor
  · intro h
    refine Decidable.byContradiction fun hgt => ?_
    obtain ⟨S, hS, hSP⟩ :=
      existsChoosePositionSubset_satisfyingPredicate (fun l => a l.1 == l.2) lits (k + 1) (by omega)
    have hc := h (Std.Sat.CNF.Clause.ofLiterals (S.map fun l => (l.1, !l.2)))
      (List.mem_map.mpr ⟨S, hS, rfl⟩)
    obtain ⟨x, hx, hxt⟩ := (clauseSatisfied_iff_someLiteralTrue a _).mp hc
    have hx' : x ∈ S.map fun l => (l.1, !l.2) := by
      simpa [← Std.Sat.CNF.Clause.mem_literals_iff] using hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx'
    have h1 := hSP l hl
    revert hxt h1
    cases h2 : a l.1 <;> cases h3 : l.2 <;> simp
  · intro hle c hc
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hc
    rw [clauseSatisfied_iff_someLiteralTrue]
    have hex : ∃ l ∈ S, (a l.1 == l.2) = false := by
      refine Decidable.byContradiction fun hall => ?_
      have hall' : ∀ l ∈ S, (a l.1 == l.2) = true := by
        intro l hl
        refine Decidable.byContradiction fun hne => ?_
        exact hall ⟨l, hl, by simpa using hne⟩
      have hcount : S.countP (fun l => a l.1 == l.2) = S.length :=
        List.countP_eq_length.mpr hall'
      have hsub : S.countP (fun l => a l.1 == l.2) ≤ lits.countP (fun l => a l.1 == l.2) :=
        List.Sublist.countP_le (choosePositionSubsets_areSublists lits (k + 1) S hS)
      have hlen := choosePositionSubsets_haveRequestedLength lits (k + 1) S hS
      omega
    obtain ⟨l, hl, hf⟩ := hex
    refine ⟨(l.1, !l.2), ?_, ?_⟩
    · rw [← Std.Sat.CNF.Clause.mem_literals_iff]
      simpa using (List.mem_map.mpr ⟨l, hl, rfl⟩ : (l.1, !l.2) ∈
        (S.map fun l => (l.1, !l.2)))
    revert hf
    cases h2 : a l.1 <;> cases h3 : l.2 <;> simp

/-- The one-element selections are the singleton sublists of `lits`, in list order. -/
theorem chooseOnePositionSubsets (lits : List (Nat × Bool)) :
    choosePositionSubsets 1 lits = lits.map fun l => [l] := by
  induction lits with
  | nil => rfl
  | cons x xs ih =>
    simp only [choosePositionSubsets, List.map_cons, ih]
    rfl

/-- The pairwise at-most-zero clauses are unit clauses containing the negated literals. -/
theorem atMostZeroLiteralPositionClauses (lits : List (Nat × Bool)) :
    atMostLiteralPositionClauses lits 0 =
      lits.map fun l => Std.Sat.CNF.Clause.ofLiterals [(l.1, !l.2)] := by
  unfold atMostLiteralPositionClauses
  rw [chooseOnePositionSubsets, List.map_map]
  rfl

/-- With at most `k` input literals, the pairwise at-most-`k` clauses are empty. -/
theorem atMostLiteralPositionClauses_empty_of_inputLengthAtMostBound
    (lits : List (Nat × Bool)) (k : Nat) (h : lits.length ≤ k) :
    atMostLiteralPositionClauses lits k = [] := by
  have hS : choosePositionSubsets (k + 1) lits = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro S hS
    have h1 := choosePositionSubsets_haveRequestedLength lits (k + 1) S hS
    have h2 := (choosePositionSubsets_areSublists lits (k + 1) S hS).length_le
    omega
  unfold atMostLiteralPositionClauses
  rw [hS]
  rfl

/-- Every literal of a pairwise at-most-`k` clause uses a variable occurring in `lits`. -/
theorem atMostLiteralPositionClauses_literalsComeFromInputs (lits : List (Nat × Bool)) (k : Nat) :
    ∀ c ∈ atMostLiteralPositionClauses lits k, ∀ l ∈ c, ∃ m ∈ lits, l.1 = m.1 := by
  intro c hc l hl
  unfold atMostLiteralPositionClauses at hc
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hc
  have hl' : l ∈ S.map fun l => (l.1, !l.2) := by
    simpa [← Std.Sat.CNF.Clause.mem_literals_iff] using hl
  obtain ⟨l', hlS, hmap⟩ := List.mem_map.mp hl'
  refine ⟨l', (choosePositionSubsets_areSublists lits (k + 1) S hS).subset hlS, ?_⟩
  exact (congrArg Prod.fst hmap).symm

/-- At-most-one clauses of positive literals are the pairwise at-most-one clauses. -/
theorem atMostOnePositiveLiteralPositionClauses_eq_pairwise (xs : List Nat) :
    atMostLiteralPositionClauses (xs.map positiveLiteral) 1 = atMostOnePairwiseClauses xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    unfold atMostLiteralPositionClauses at ih ⊢
    simp only [choosePositionSubsets, chooseOnePositionSubsets, List.map_cons, List.map_append,
      List.map_map, Function.comp_def] at ih ⊢
    rw [show atMostOnePairwiseClauses (v :: vs) =
      vs.map (fun w => Std.Sat.CNF.Clause.ofLiterals
        [negativeLiteral v, negativeLiteral w]) ++
        atMostOnePairwiseClauses vs from rfl, ← ih]
    simp [positiveLiteral, negativeLiteral]

end Cubic.Sat.Spec
