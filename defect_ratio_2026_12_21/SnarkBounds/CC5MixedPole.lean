module

@[expose] public section

/-
# Pole-level local shores of the CC5 mixed cut automaton

A column of the cyclic word is a paired pole: two copies `A`, `B` of a pole
(`D` for active columns, `N` for neutral columns). A pole subset is encoded as
a natural number whose bit `i` is the membership of vertex `i`. The internal
boundary of a pole subset is the number of pole edges with exactly one end in
it. `localShores P B` enumerates every pole mask with internal boundary at most
`B` (a depth-first search over the vertex order), and `localShores_complete`
shows that every such mask occurs in the output. Only completeness is needed:
the automaton checks range over this finite list.
-/

namespace SnarkBounds
namespace CC5MixedPole

/-- Pole data: vertex count, internal edges, and the terminal indices. -/
structure Pole where
  n : Nat
  edges : List (Nat × Nat)
  tu : Nat
  tv : Nat
  tw : Nat
  tx : Nat
  ty : Nat

/-- The active (`D`) pole: 25 vertices, 35 internal edges. -/
def poleA : Pole where
  n := 25
  edges := [(9, 13), (9, 14), (10, 11), (10, 13), (11, 15), (12, 10), (12, 14), (14, 15), (0, 1), (0, 7), (1, 3), (1, 6), (2, 5), (2, 6), (3, 4), (3, 5), (4, 8), (5, 7), (6, 8), (7, 9), (13, 16), (15, 19), (8, 11), (4, 24), (16, 17), (16, 23), (17, 21), (17, 22), (18, 22), (18, 19), (19, 24), (20, 18), (20, 21), (20, 23), (21, 24)]
  tu := 0
  tv := 2
  tw := 12
  tx := 23
  ty := 22

/-- The neutral (`N`) pole: 7 vertices, 8 internal edges. -/
def poleN : Pole where
  n := 7
  edges := [(0, 1), (0, 5), (1, 6), (2, 4), (2, 5), (3, 5), (3, 6), (4, 6)]
  tu := 1
  tv := 2
  tw := 3
  tx := 4
  ty := 0

/-- Pole of a column kind (`true` = active, `false` = neutral). -/
def pole : Bool → Pole
  | true => poleA
  | false => poleN

/-- Internal boundary of the mask `m`, counting only edges with both ends below `i`. -/
def cutUpTo (P : Pole) (i m : Nat) : Nat :=
  P.edges.countP (fun e => decide (max e.1 e.2 < i) && (m.testBit e.1 != m.testBit e.2))

/-- Depth-first enumeration of masks with internal boundary at most `B`:
at depth `f` remaining, vertex `i` is decided, with prefix `m`. -/
def enumAux (P : Pole) (B : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, m => [m]
  | f + 1, i, m =>
    (if cutUpTo P (i + 1) (m ||| 2 ^ i) ≤ B then enumAux P B f (i + 1) (m ||| 2 ^ i) else []) ++
    (if cutUpTo P (i + 1) m ≤ B then enumAux P B f (i + 1) m else [])

/-- All pole masks of internal boundary at most `B`. -/
def localShores (P : Pole) (B : Nat) : List Nat := enumAux P B P.n 0 0

theorem cutUpTo_congr (P : Pole) (i m M : Nat)
    (h : ∀ j, j < i → m.testBit j = M.testBit j) :
    cutUpTo P i m = cutUpTo P i M := by
  unfold cutUpTo
  apply List.countP_congr
  intro e _
  by_cases hlt : max e.1 e.2 < i
  · have h1 : e.1 < i := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hlt
    have h2 : e.2 < i := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hlt
    simp [hlt, h e.1 h1, h e.2 h2]
  · simp [hlt]

theorem cutUpTo_mono (P : Pole) (i k M : Nat) (hik : i ≤ k) :
    cutUpTo P i M ≤ cutUpTo P k M := by
  unfold cutUpTo
  apply List.countP_mono_left
  intro e _ he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢
  exact ⟨Nat.lt_of_lt_of_le he.1 hik, he.2⟩

theorem enumAux_complete (P : Pole) (B M : Nat)
    (hM : ∀ j, P.n ≤ j → M.testBit j = false) (hB : cutUpTo P P.n M ≤ B) :
    ∀ (f i m : Nat), i + f = P.n → (∀ j, j < i → m.testBit j = M.testBit j) →
      (∀ j, i ≤ j → m.testBit j = false) → cutUpTo P i m ≤ B →
      M ∈ enumAux P B f i m := by
  intro f
  induction f with
  | zero =>
    intro i m hif hlow hhigh _
    have hi : i = P.n := by omega
    simp only [enumAux, List.mem_singleton]
    apply Nat.eq_of_testBit_eq
    intro j
    rcases Nat.lt_or_ge j i with hj | hj
    · exact (hlow j hj).symm
    · rw [hhigh j hj]
      by_cases hn : P.n ≤ j
      · exact hM j hn
      · exact absurd hj (by omega)
  | succ f ih =>
    intro i m hif hlow hhigh hc
    by_cases hbit : M.testBit i = true
    · have hagree : ∀ j, j < i + 1 → (m ||| 2 ^ i).testBit j = M.testBit j := by
        intro j hj
        rw [Nat.testBit_or, Nat.testBit_two_pow]
        rcases Nat.lt_or_ge j i with h | h
        · simp [hlow j h, show i ≠ j by omega]
        · have hji : j = i := by omega
          subst hji
          simp [hbit, hhigh j (Nat.le_refl _)]
      have hhigh' : ∀ j, i + 1 ≤ j → (m ||| 2 ^ i).testBit j = false := by
        intro j hj
        rw [Nat.testBit_or, Nat.testBit_two_pow]
        simp [hhigh j (by omega), show i ≠ j by omega]
      have hc' : cutUpTo P (i + 1) (m ||| 2 ^ i) ≤ B := by
        rw [cutUpTo_congr P (i + 1) (m ||| 2 ^ i) M hagree]
        exact Nat.le_trans (cutUpTo_mono P (i + 1) P.n M (by omega)) hB
      have ihr := ih (i + 1) (m ||| 2 ^ i) (by omega) hagree hhigh' hc'
      simp only [enumAux]
      rw [ite_eq_left hc']
      exact List.mem_append_left _ ihr
    · have hbit' : M.testBit i = false := by simpa using hbit
      have hagree : ∀ j, j < i + 1 → m.testBit j = M.testBit j := by
        intro j hj
        rcases Nat.lt_or_ge j i with h | h
        · exact hlow j h
        · have hji : j = i := by omega
          subst hji
          rw [hhigh j (Nat.le_refl _), hbit']
      have hhigh' : ∀ j, i + 1 ≤ j → m.testBit j = false := fun j hj => hhigh j (by omega)
      have hc' : cutUpTo P (i + 1) m ≤ B := by
        rw [cutUpTo_congr P (i + 1) m M hagree]
        exact Nat.le_trans (cutUpTo_mono P (i + 1) P.n M (by omega)) hB
      have ihr := ih (i + 1) m (by omega) hagree hhigh' hc'
      simp only [enumAux]
      rw [ite_eq_left hc']
      exact List.mem_append_right _ ihr

/-- The depth-first enumeration splits at any depth: the tail search is run
independently below every prefix produced by the head search. -/
theorem enumAux_split (P : Pole) (B : Nat) :
    ∀ (f g i m : Nat), enumAux P B (f + g) i m =
      (enumAux P B f i m).flatMap (fun p => enumAux P B g (i + f) p) := by
  intro f
  induction f with
  | zero =>
    intro g i m
    simp [enumAux]
  | succ f ih =>
    intro g i m
    have h1 : f + 1 + g = (f + g) + 1 := by omega
    rw [h1]
    simp only [enumAux]
    rw [List.flatMap_append]
    have key : ∀ m' : Nat, (if cutUpTo P (i + 1) m' ≤ B then enumAux P B (f + g) (i + 1) m' else [])
        = (if cutUpTo P (i + 1) m' ≤ B then enumAux P B f (i + 1) m' else []).flatMap
            (fun p => enumAux P B g (i + (f + 1)) p) := by
      intro m'
      have h2 : i + 1 + f = i + (f + 1) := by omega
      by_cases hc : cutUpTo P (i + 1) m' ≤ B
      · rw [ite_eq_left hc, ite_eq_left hc, ih g (i + 1) m', h2]
      · rw [ite_eq_right hc, ite_eq_right hc]; rfl
    rw [← key (m ||| 2 ^ i), ← key m]

/-- Every pole mask of boundary at most `B` is enumerated. -/
theorem localShores_complete (P : Pole) (B M : Nat)
    (hM : ∀ j, P.n ≤ j → M.testBit j = false) (hB : cutUpTo P P.n M ≤ B) :
    M ∈ localShores P B := by
  apply enumAux_complete P B M hM hB P.n 0 0 (by omega)
  · intro j hj; exact absurd hj (Nat.not_lt_zero _)
  · intro j _; simp
  · simp [cutUpTo]

end CC5MixedPole
end SnarkBounds
