module

public import Mathlib.Logic.Equiv.Basic

@[expose] public section


/-!
# Colour symmetry break for the free-dangling-edge CNF (task D4)

Assignment-level lemmas behind the symmetry break of the free-dangling-edge
certificate (W1-1): if the plain CNF `F` is unsatisfiable, then `F` together
with the two clauses `symbreakClauses = [[1, -2], [1, -3]]` is unsatisfiable,
provided the global colour permutations of the assignment map satisfying
assignments of `F` to satisfying assignments.

Literals are DIMACS-style `Int`s, variables are `Nat`s from `1`, and
`Sat F a` means every clause of `F` has a true literal under `a`.

## Abstract statements

* `symbreak_sat_of_sat`: if `F` is satisfiable and colour permutations
  preserve satisfaction of `F`, then `F ++ symbreakClauses` is satisfiable.
* `unsat_symbreak_imp_unsat`: the contrapositive, with the abstract action.

## Concrete action (connection to `cc6_free_port_cnf.py`)

The concrete action is a variable map `pv s : Nat -> Nat` for a colour
permutation `s : Equiv.Perm (Fin 3)`. It permutes the three colour bits of
every colour triple (base `b`, bits `b, b+1, b+2`) by `s` and fixes all other
variables. Literals are mapped by `permLit (pv s)`, assignments by
`actAssign (pv s) a = fun v => a (pv s v)`.

The hypotheses of `unsat_free_of_symbreak_unsat` are:

* `hpv`: `pv s (i + 1) = s i + 1` for the colour bits of inner edge 0
  (direction used by `symbreak_sat_of_sat`);
* `hclosed`: for every `s` and every clause `C` of `F` there is a clause
  `C' ∈ F` that is a permutation of `C.map (permLit (pv s))`.

`hclosed` is the statement that the core clause multiset of `F` is fixed by
all six colour permutations. It is NOT proved in Lean; it is checked by the
Python script `cc6_cut/symbreak/check_d40.py` (part (b)), which compares the
clause multisets (sorted literal tuples) of the generated CNF under all six
permutations. That check is a trust boundary of the symmetry break: it is a
finite Python check, not a kernel-checked statement about the Lean data. The
proof here uses only `hpv` and `hclosed`.

## CNF layout recorded from check D4.0 (`gluing_free_port_sat.build_cnf`)

Recorded by `cc6_cut/symbreak/check_d40.py` for kinds P (`n_inner = 588`,
`|V| = 396`) and N (`n_inner = 108`, `|V| = 76`); both have 6 in-dangling edges and
6 out-dangling edges, so 12 dangling-edge rows.

* Inner colour triples: edge `i`, colour `b` is DIMACS variable `3 i + b + 1`
  (edge 0 uses variables 1, 2, 3 for colours 0, 1, 2).
* Selector variables `u[i] = 3 n_inner + i + 1` (P: 1765..2352; N: 325..432).
* Dangling-edge-row colour triples: row `r` (0..11), colour `b` is `2353 + 3 r + b`
  for kind P and `433 + 3 r + b` for kind N (in-dangling edges are rows 0..5, out-dangling edges
  rows 6..11). The triples of dangling-edge rows and inner edges are disjoint.
* Out-zero variables `z` come last (P: 2389..2394; N: 469..474), and the
  objective is `u[n_inner] + z`-sum.
* The cardinality encoder adds no auxiliary variables in this configuration
  (`equals_aux_present = False`). The core clauses (including the definitions
  of `z`) are invariant under all six colour permutations applied to all
  colour triples simultaneously, selectors and `z` fixed.
* Spot check: 200 random assignments with `s = (1, 2, 0)`, identical SAT
  status of `F` and of its permuted assignment.
* The symmetry-break clauses `[[1, -2], [1, -3]]` say
  `x_{0,1} -> x_{0,0}` and `x_{0,2} -> x_{0,0}` (DIMACS 2 -> 1 and 3 -> 1),
  i.e. colour 1 and colour 2 of edge 0 imply colour 0. They are appended by
  `cc6_free_port_cnf.py --symbreak`.
-/

namespace SnarkBounds.CC6PairedSymbreak

/-- Satisfaction of a DIMACS-style CNF by a total Boolean assignment. -/
def Sat (F : List (List Int)) (a : Nat → Bool) : Prop :=
  ∀ C ∈ F, ∃ l ∈ C, (0 < l ∧ a l.toNat = true) ∨ (l < 0 ∧ a (-l).toNat = false)

/-- The two symmetry-break clauses on the colour bits of inner edge 0. -/
def symbreakClauses : List (List Int) := [[1, -2], [1, -3]]

/-- Appending two satisfied blocks preserves satisfaction. -/
theorem sat_append_of_sat {b : Nat → Bool} {F : List (List Int)}
    (hF : Sat F b) (hS : Sat symbreakClauses b) :
    Sat (F ++ symbreakClauses) b := by
  intro C hC
  rw [List.mem_append] at hC
  rcases hC with h | h
  · exact hF C h
  · exact hS C h

/-- If the first colour bit is true, both break clauses hold via `1`. -/
theorem sat_symbreak_of_first_true {b : Nat → Bool} (h : b 1 = true) :
    Sat symbreakClauses b := by
  intro C hC
  have hC' : C = [1, -2] ∨ C = [1, -3] := by simpa [symbreakClauses] using hC
  rcases hC' with rfl | rfl
  · exact ⟨1, by decide, Or.inl ⟨by decide, by simpa using h⟩⟩
  · exact ⟨1, by decide, Or.inl ⟨by decide, by simpa using h⟩⟩

/-- If the last two colour bits are false, both break clauses hold via `-2`/`-3`. -/
theorem sat_symbreak_of_all_false {b : Nat → Bool}
    (h2 : b 2 = false) (h3 : b 3 = false) :
    Sat symbreakClauses b := by
  intro C hC
  have hC' : C = [1, -2] ∨ C = [1, -3] := by simpa [symbreakClauses] using hC
  rcases hC' with rfl | rfl
  · exact ⟨-2, by decide, Or.inr ⟨by decide, by simpa using h2⟩⟩
  · exact ⟨-3, by decide, Or.inr ⟨by decide, by simpa using h3⟩⟩

/-- Evaluation of the abstract action on a colour bit: `act s a n = a j` whenever
`n = i + 1` and `j = s i + 1` for a colour index `i`. -/
theorem act_val
    {act : Equiv.Perm (Fin 3) → (Nat → Bool) → (Nat → Bool)}
    (hcol : ∀ (s : Equiv.Perm (Fin 3)) (a : Nat → Bool) (i : Fin 3),
      act s a (i.val + 1) = a ((s i).val + 1))
    (s : Equiv.Perm (Fin 3)) (a : Nat → Bool) (i : Fin 3) (n j : Nat)
    (hn : i.val + 1 = n) (hj : (s i).val + 1 = j) : act s a n = a j := by
  subst hn
  subst hj
  exact hcol s a i

/-- Symmetry break is satisfiable whenever `F` is: move a true bit to position 1. -/
theorem symbreak_sat_of_sat {F : List (List Int)}
    {act : Equiv.Perm (Fin 3) → (Nat → Bool) → (Nat → Bool)}
    (hcol : ∀ (s : Equiv.Perm (Fin 3)) (a : Nat → Bool) (i : Fin 3),
      act s a (i.val + 1) = a ((s i).val + 1))
    (hinv : ∀ (s : Equiv.Perm (Fin 3)) (a : Nat → Bool),
      Sat F a → Sat F (act s a))
    {a : Nat → Bool} (ha : Sat F a) :
    ∃ b, Sat (F ++ symbreakClauses) b := by
  by_cases h1 : a 1 = true
  · -- The first bit is true: use the identity permutation.
    have hb1 : act (Equiv.refl (Fin 3)) a 1 = true := by
      rw [act_val hcol _ a 0 1 1 rfl (by decide)]
      exact h1
    exact ⟨act (Equiv.refl (Fin 3)) a,
      sat_append_of_sat (hinv (Equiv.refl (Fin 3)) _ ha)
        (sat_symbreak_of_first_true hb1)⟩
  · by_cases h2 : a 2 = true
    · -- The second bit is true: swap colours 0 and 1.
      have hb1 : act (Equiv.swap (0 : Fin 3) (1 : Fin 3)) a 1 = true := by
        rw [act_val hcol _ a 0 1 2 rfl (by decide)]
        exact h2
      exact ⟨act (Equiv.swap (0 : Fin 3) (1 : Fin 3)) a,
        sat_append_of_sat (hinv (Equiv.swap (0 : Fin 3) (1 : Fin 3)) _ ha)
          (sat_symbreak_of_first_true hb1)⟩
    · by_cases h3 : a 3 = true
      · -- The third bit is true: swap colours 0 and 2.
        have hb1 : act (Equiv.swap (0 : Fin 3) (2 : Fin 3)) a 1 = true := by
          rw [act_val hcol _ a 0 1 3 rfl (by decide)]
          exact h3
        exact ⟨act (Equiv.swap (0 : Fin 3) (2 : Fin 3)) a,
          sat_append_of_sat (hinv (Equiv.swap (0 : Fin 3) (2 : Fin 3)) _ ha)
            (sat_symbreak_of_first_true hb1)⟩
      · -- All three bits are false: use the identity permutation.
        have hb2 : act (Equiv.refl (Fin 3)) a 2 = false := by
          rw [act_val hcol _ a 1 2 2 rfl (by decide)]
          simpa using h2
        have hb3 : act (Equiv.refl (Fin 3)) a 3 = false := by
          rw [act_val hcol _ a 2 3 3 rfl (by decide)]
          simpa using h3
        exact ⟨act (Equiv.refl (Fin 3)) a,
          sat_append_of_sat (hinv (Equiv.refl (Fin 3)) _ ha)
            (sat_symbreak_of_all_false hb2 hb3)⟩

/-- Unsatisfiability transfers from the symmetry-broken CNF to the plain CNF
(abstract action). -/
theorem unsat_symbreak_imp_unsat {F : List (List Int)}
    {act : Equiv.Perm (Fin 3) → (Nat → Bool) → (Nat → Bool)}
    (hcol : ∀ (s : Equiv.Perm (Fin 3)) (a : Nat → Bool) (i : Fin 3),
      act s a (i.val + 1) = a ((s i).val + 1))
    (hinv : ∀ (s : Equiv.Perm (Fin 3)) (a : Nat → Bool),
      Sat F a → Sat F (act s a))
    (hU : ¬ ∃ b, Sat (F ++ symbreakClauses) b) :
    ¬ ∃ a, Sat F a := by
  rintro ⟨a, ha⟩
  exact hU (symbreak_sat_of_sat hcol hinv ha)

/-! ### Concrete action: colour permutation of a variable map -/

/-- Literal map induced by a variable map `pv` (the literal `0` is fixed). -/
def permLit (pv : Nat → Nat) (l : Int) : Int :=
  if 0 < l then ((pv l.toNat : Nat) : Int)
  else if l < 0 then -((pv (-l).toNat : Nat) : Int)
  else 0

/-- Assignment action of a variable map: `(actAssign pv a) v = a (pv v)`. -/
def actAssign (pv : Nat → Nat) (a : Nat → Bool) : Nat → Bool := fun v => a (pv v)

/-- A variable-level colour permutation preserves satisfaction of `F` when
the clause set is closed under the induced literal map (up to reordering of
literals inside a clause). -/
theorem sat_act_of_closed {F : List (List Int)} {pv : Nat → Nat} {a : Nat → Bool}
    (hclosed : ∀ C ∈ F, ∃ C' ∈ F, C'.Perm (C.map (permLit pv)))
    (ha : Sat F a) : Sat F (actAssign pv a) := by
  intro C hC
  obtain ⟨C', hC'F, hperm⟩ := hclosed C hC
  obtain ⟨l', hl'C', hl'⟩ := ha C' hC'F
  obtain ⟨l, hlC, rfl⟩ := List.mem_map.mp ((hperm.mem_iff).mp hl'C')
  refine ⟨l, hlC, ?_⟩
  by_cases hneg : l < 0
  · have hL : permLit pv l = -((pv (-l).toNat : Nat) : Int) := by
      unfold permLit
      rw [ite_eq_right (by omega), ite_eq_left hneg]
    rw [hL] at hl'
    rcases hl' with ⟨h1, _⟩ | ⟨_, h2⟩
    · exfalso
      omega
    · refine Or.inr ⟨hneg, ?_⟩
      have e : (-(-((pv (-l).toNat : Nat) : Int))).toNat = pv (-l).toNat := by
        simp
      rw [e] at h2
      exact h2
  · by_cases hpos : 0 < l
    · have hL : permLit pv l = ((pv l.toNat : Nat) : Int) := by
        unfold permLit
        rw [ite_eq_left hpos]
      rw [hL] at hl'
      rcases hl' with ⟨_, h2⟩ | ⟨h1, _⟩
      · refine Or.inl ⟨hpos, ?_⟩
        have e : ((pv l.toNat : Nat) : Int).toNat = pv l.toNat := by simp
        rw [e] at h2
        exact h2
      · exfalso
        omega
    · have hzero : l = 0 := by omega
      subst hzero
      have hz : permLit pv 0 = 0 := by
        unfold permLit
        simp
      rw [hz] at hl'
      rcases hl' with ⟨h1, _⟩ | ⟨h1, _⟩
      · omega
      · omega

/-- Unsatisfiability of the symmetry-broken CNF implies unsatisfiability of the
plain CNF, for the concrete colour-permutation action `pv`. The hypotheses are
`hpv` (edge-0 colour bits move as `s`) and `hclosed` (see the module doc:
checked by Python `check_d40.py`, part (b), not in Lean). -/
theorem unsat_free_of_symbreak_unsat {F : List (List Int)}
    {pv : Equiv.Perm (Fin 3) → Nat → Nat}
    (hpv : ∀ (s : Equiv.Perm (Fin 3)) (i : Fin 3), pv s (i.val + 1) = (s i).val + 1)
    (hclosed : ∀ (s : Equiv.Perm (Fin 3)), ∀ C ∈ F,
      ∃ C' ∈ F, C'.Perm (C.map (permLit (pv s))))
    (hU : ¬ ∃ b, Sat (F ++ symbreakClauses) b) :
    ¬ ∃ a, Sat F a := by
  refine unsat_symbreak_imp_unsat (act := fun s a => actAssign (pv s) a) ?_ ?_ hU
  · intro s a i
    show a (pv s (i.val + 1)) = a ((s i).val + 1)
    rw [hpv s i]
  · intro s a ha
    exact sat_act_of_closed (hclosed s) ha

end SnarkBounds.CC6PairedSymbreak
