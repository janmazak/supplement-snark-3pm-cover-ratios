module

public import SnarkBounds.CC5PackedLinks

@[expose] public section


namespace SnarkBounds

/-!
# Search-style completeness for the 146 D-pole rows

A matching word is `t = x + 2 ^ 35 * m` with `x` the 35 edge bits and `m` the
5 exposure bits (positions `0 .. 39`). The D-pole validity predicate is the
conjunction of 25 constraints `consN t (M, P)`: the bits `t &&& M` form a
one-hot word when `t &&& P = 0`, and are zero otherwise (`P = 0` makes a
constraint unconditional).

The search decides the bit positions in the order `searchOrder` (chosen so
that constraints close early and few partial words survive). `searchO k`
lists the partial words `w ⊆ maskBelow k` that satisfy every constraint whose
bits lie in `maskBelow k`. Completeness: the restriction of every valid word
to `maskBelow k` is listed. A kernel check of the list at level 40 shows each
listed word is one of the 146 packed rows.
-/

/-- One-hot test on naturals (the `BitVec` test `bvOneHot`, read on `Nat`). -/
def onehotN (y : Nat) : Bool :=
  y != 0 && (y &&& (y - 1)) == 0

/-- The 25 constraints `(M, P)` of the D-pole certificate. -/
def searchCons : List (Nat × Nat) :=
  [(0x300, 2 ^ 35), (0xd00, 0), (0x3000, 2 ^ 36), (0xc400, 0), (0x814000, 0),
    (0x29000, 0), (0x42800, 0), (0xa0200, 0), (0x450000, 0), (0x80003, 0),
    (0x2c, 0), (0x400014, 0), (0x60, 2 ^ 37), (0x100009, 0), (0xc2, 0),
    (0x200090, 0), (0x3100000, 0), (0xd000000, 0), (0xb0000000, 0),
    (0x60200000, 0), (0x380000000, 0), (0x504000000, 0), (0x18000000, 2 ^ 39),
    (0x202000000, 2 ^ 38), (0x440800000, 0)]

/-- One constraint on a combined word. -/
def consN (t : Nat) (c : Nat × Nat) : Bool :=
  if t &&& c.2 = 0 then onehotN (t &&& c.1) else (t &&& c.1 == 0)

/-- The bit positions in the order they are decided by the search. -/
def searchOrder : List Nat :=
  [4, 18, 5, 19, 13, 11, 12, 36, 20, 35, 21, 7, 1, 0, 6, 37, 3, 2, 22, 16, 34,
    9, 17, 8, 15, 10, 14, 23, 30, 29, 31, 28, 32, 26, 33, 24, 27, 39, 25, 38]

/-- The position decided at level `k`. -/
def posAt (k : Nat) : Nat :=
  searchOrder.getD k 0

/-- The bits decided before level `k`. -/
def maskBelow (k : Nat) : Nat :=
  ((searchOrder.take k).map (fun p => 2 ^ p)).sum

/-- The constraints whose bits are all decided by level `k`. -/
def consAt (k : Nat) : List (Nat × Nat) :=
  searchCons.filter (fun c => decide ((c.1 ||| c.2) &&& maskBelow k = c.1 ||| c.2))

/-- Every constraint decided by level `k` holds on `t`. -/
def levelOK (k t : Nat) : Bool :=
  (consAt k).all (fun c => consN t c)

/-- Partial words after deciding `k` positions: each candidate extends a word
by the next position, and is kept when the constraints it decides hold. -/
def searchO : Nat → List Nat
  | 0 => [0]
  | k + 1 => (searchO k).flatMap (fun w => [w, w ||| 2 ^ posAt k].filter (levelOK (k + 1)))

/-- Disjoint, increasing decision masks, checked on the 40 levels. -/
theorem maskBelow_facts :
    rangeAll (fun k => decide (maskBelow (k + 1) = maskBelow k ||| 2 ^ posAt k ∧
      maskBelow k &&& 2 ^ posAt k = 0)) 0 40 = true := by
  decide +kernel

theorem maskBelow_zero : maskBelow 0 = 0 := rfl

theorem maskBelow_full : maskBelow 40 = 2 ^ 40 - 1 := by
  decide +kernel

/-- A mask inside a larger mask: the bits of `A` below `S` are `A` itself. -/
theorem and_sub_of_or (A B S : Nat) (h : (A ||| B) &&& S = A ||| B) : A &&& S = A := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_or] at hi ⊢
  cases hA : A.testBit i <;> cases hB : B.testBit i <;> cases hS : S.testBit i <;>
    simp_all

theorem and_absorb (t S A : Nat) (h : A &&& S = A) : (t &&& S) &&& A = t &&& A := by
  rw [Nat.and_assoc, Nat.and_comm S A, h]

/-- A constraint whose bits lie in `S` reads the same on `t &&& S`. -/
theorem consN_and (t S : Nat) (c : Nat × Nat) (h : (c.1 ||| c.2) &&& S = c.1 ||| c.2) :
    consN (t &&& S) c = consN t c := by
  have hM : c.1 &&& S = c.1 := and_sub_of_or c.1 c.2 S h
  have hP : c.2 &&& S = c.2 := and_sub_of_or c.2 c.1 S (by rw [Nat.or_comm c.2 c.1]; exact h)
  unfold consN
  rw [and_absorb t S c.2 hP, and_absorb t S c.1 hM]

/-- Each bit is either absent from `t` or present, as a mask. -/
theorem and_pow_cases (t p : Nat) : t &&& 2 ^ p = 0 ∨ t &&& 2 ^ p = 2 ^ p := by
  by_cases hb : t.testBit p = true
  · right
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : p = i
    · subst hi; simp [hb]
    · simp [hi]
  · left
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : p = i
    · subst hi; simp at hb; simp [hb]
    · simp [hi]

/-- The level-`k` filter holds on the restriction of a valid word. -/
theorem levelOK_valid (k t : Nat) (hv : ∀ c ∈ searchCons, consN t c = true) :
    levelOK k (t &&& maskBelow k) = true := by
  unfold levelOK
  rw [List.all_eq_true]
  intro c hc
  have hc' := List.mem_filter.mp hc
  rw [decide_eq_true_eq] at hc'
  rw [consN_and t (maskBelow k) c hc'.2]
  exact hv c hc'.1

/-- Completeness of the search: the restriction of a valid word to the first
`k` decided positions is a listed partial word. -/
theorem searchO_complete (t : Nat) (hv : ∀ c ∈ searchCons, consN t c = true) :
    ∀ k, k ≤ 40 → t &&& maskBelow k ∈ searchO k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [maskBelow_zero, Nat.and_zero]
    simp [searchO]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hf := of_decide_eq_true (rangeAll_spec _ 0 40 maskBelow_facts k (Nat.zero_le _)
      (by omega))
    obtain ⟨hsucc, _⟩ := hf
    have hz : t &&& maskBelow (k + 1) = (t &&& maskBelow k) ||| (t &&& 2 ^ posAt k) := by
      rw [hsucc, Nat.and_or_distrib_left]
    unfold searchO
    apply List.mem_flatMap.mpr
    refine ⟨t &&& maskBelow k, ih', ?_⟩
    have hok := levelOK_valid (k + 1) t hv
    rcases and_pow_cases t (posAt k) with h0 | h1
    · have heq : t &&& maskBelow k = t &&& maskBelow (k + 1) := by
        rw [hz, h0, Nat.or_zero]
      rw [heq]
      exact List.mem_filter.mpr ⟨List.mem_cons_self, hok⟩
    · have hmem : t &&& maskBelow (k + 1) = (t &&& maskBelow k) ||| 2 ^ posAt k := by
        rw [hz, h1]
      rw [hmem]
      exact List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _), by
        rw [← hmem]; exact hok⟩

/-- Every valid word below `2 ^ 40` is a listed word of the final level. -/
theorem mem_searchO_of_valid (t : Nat) (ht : t < 2 ^ 40)
    (hv : ∀ c ∈ searchCons, consN t c = true) : t ∈ searchO 40 := by
  have h := searchO_complete t hv 40 (Nat.le_refl 40)
  rw [maskBelow_full, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ht] at h
  exact h

/-- Disjunctive range check: some index in `[a, a + k)` satisfies `p`. -/
def rangeAny (p : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => false
  | a, k + 1 => p a || rangeAny p (a + 1) k

theorem rangeAny_exists (p : Nat → Bool) (a k : Nat) (h : rangeAny p a k = true) :
    ∃ i, a ≤ i ∧ i < a + k ∧ p i = true := by
  induction k generalizing a with
  | zero => simp [rangeAny] at h
  | succ k ih =>
    simp only [rangeAny, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, Nat.le_refl a, by omega, h⟩
    · obtain ⟨i, h1, h2, h3⟩ := ih (a + 1) h
      exact ⟨i, by omega, by omega, h3⟩

/-- The combined word of row `i` of the packed table. -/
def rowNat (i : Nat) : Nat :=
  rowEn i + 2 ^ 35 * rowMn i

end SnarkBounds
