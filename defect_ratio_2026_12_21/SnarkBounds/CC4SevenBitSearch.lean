module

@[expose] public section

/-!
# Bit-level constraint search for the cc4 poles

A word `t : Nat` encodes a subset of positions `0, 1, 2, ...` (bit `p` set iff
position `p` is chosen).  A constraint `(ps, exact)` lists positions `ps` and
counts the chosen ones among them: `exact = true` demands exactly one, and
`exact = false` demands at most one.


-/

namespace SnarkBounds.CC4SevenBits

/-- Number of chosen positions among `ps`. -/
def cntB (t : Nat) (ps : List Nat) : Nat := ps.countP (fun p => t.testBit p)

/-- One constraint on a word. -/
def consB (t : Nat) (c : List Nat × Bool) : Bool :=
  if c.2 then decide (cntB t c.1 = 1) else decide (cntB t c.1 ≤ 1)

/-- Constraints touching position `k`: the only checks that change at level `k`. -/
def touched (cons : List (List Nat × Bool)) (k : Nat) : List (List Nat × Bool) :=
  cons.filter (fun c => c.1.contains k)

/-- Check of the constraints touched at level `k` on a word whose bits lie below `k + 1`:
the count is at most one, and a constraint with no position above `k` is exact. -/
def stepOK (k : Nat) (cs : List (List Nat × Bool)) (w : Nat) : Bool :=
  cs.all (fun c => decide (cntB w c.1 ≤ 1) &&
    (!c.2 || c.1.any (fun p => decide (k < p)) || decide (cntB w c.1 = 1)))

/-- One search level: decide position `k` for every surviving partial word. -/
def stepLevel (cons : List (List Nat × Bool)) (k : Nat) (S : List Nat) : List Nat :=
  S.flatMap (fun w => [w, w ||| 2 ^ k].filter (stepOK k (touched cons k)))

/-- Run the levels `a, ..., a + n - 1` starting from the partial words `S`. -/
def levelsFrom (cons : List (List Nat × Bool)) : Nat → Nat → List Nat → List Nat
  | _, 0, S => S
  | a, n + 1, S => levelsFrom cons (a + 1) n (stepLevel cons a S)

/-- The count of chosen positions can only shrink when the word is restricted. -/
theorem cntB_restrict_le (x k : Nat) (ps : List Nat) :
    cntB (x &&& (2 ^ k - 1)) ps ≤ cntB x ps := by
  unfold cntB
  apply List.countP_mono_left
  intro p _ hp
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true] at hp
  exact hp.1

/-- Positions below `k` see the same bits in the restriction. -/
theorem cntB_restrict_eq (x k : Nat) (ps : List Nat) (hps : ps.all (fun p => decide (p < k))
    = true) : cntB (x &&& (2 ^ k - 1)) ps = cntB x ps := by
  unfold cntB
  apply List.countP_congr
  intro p hp
  have hpk : p < k := by
    have := List.all_eq_true.mp hps p hp
    exact of_decide_eq_true this
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  simp [hpk]

/-- Bits of the restriction to `k + 1` positions: the low `k` bits together with bit `k`. -/
theorem and_succ_split (x k : Nat) :
    x &&& (2 ^ (k + 1) - 1) = (x &&& (2 ^ k - 1)) ||| (x &&& 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases h1 : i < k
  · simp [h1, show i < k + 1 by omega, show k ≠ i by omega]
  · by_cases h2 : i = k
    · subst h2
      simp
    · simp [h1, show ¬ i < k + 1 by omega, show k ≠ i by omega]

/-- Bit `k` of `x` is either absent or present, as a mask. -/
theorem and_pow_cases (x k : Nat) : x &&& 2 ^ k = 0 ∨ x &&& 2 ^ k = 2 ^ k := by
  cases hb : x.testBit k
  · left
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : k = i
    · subst hi; simp [hb]
    · simp [hi]
  · right
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : k = i
    · subst hi; simp [hb]
    · simp [hi]

/-- A valid constraint has at most one chosen position. -/
theorem consB_le (x : Nat) (c : List Nat × Bool) (h : consB x c = true) : cntB x c.1 ≤ 1 := by
  unfold consB at h
  split at h
  · have := of_decide_eq_true h
    omega
  · exact of_decide_eq_true h

/-- A constraint with all positions below `k` reads the same on the `k`-bit restriction. -/
theorem consB_restrict (x k : Nat) (c : List Nat × Bool)
    (h : c.1.all (fun p => decide (p < k)) = true) :
    consB (x &&& (2 ^ k - 1)) c = consB x c := by
  unfold consB
  rw [cntB_restrict_eq x k c.1 h]

/-- A constraint touching position `k` with all positions below `k + 1` is decided. -/
theorem stepOK_of_valid (cons : List (List Nat × Bool)) (x k : Nat)
    (hv : ∀ c ∈ cons, consB x c = true) :
    stepOK k (touched cons k) (x &&& (2 ^ (k + 1) - 1)) = true := by
  unfold stepOK
  rw [List.all_eq_true]
  intro c hc
  have hc' := List.mem_filter.mp hc
  have hvc := hv c hc'.1
  have hle := consB_le x c hvc
  have hres := cntB_restrict_le x (k + 1) c.1
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true (by omega), ?_⟩
  cases hex : c.2 with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_or]
    by_cases hany : c.1.any (fun p => decide (k < p)) = true
    · simp [hany]
    · simp only [Bool.not_eq_true] at hany
      have hall : c.1.all (fun p => decide (p < k + 1)) = true := by
        rw [List.all_eq_true]
        intro p hp
        have h3 := List.any_eq_false.mp hany p hp
        have h4 : ¬ (k < p) := by simpa using h3
        exact decide_eq_true (by omega)
      have hEq := cntB_restrict_eq x (k + 1) c.1 hall
      have hvc' : cntB x c.1 = 1 := by
        unfold consB at hvc
        rw [ite_eq_left (by simpa using hex)] at hvc
        exact of_decide_eq_true hvc
      simp only [hany, Bool.false_or, decide_eq_true_eq]
      rw [hEq, hvc']

/-- One level preserves the restriction of a valid word. -/
theorem stepLevel_mem (cons : List (List Nat × Bool)) (x k : Nat) (S : List Nat)
    (hS : x &&& (2 ^ k - 1) ∈ S) (hv : ∀ c ∈ cons, consB x c = true) :
    x &&& (2 ^ (k + 1) - 1) ∈ stepLevel cons k S := by
  unfold stepLevel
  apply List.mem_flatMap.mpr
  refine ⟨x &&& (2 ^ k - 1), hS, ?_⟩
  have hok := stepOK_of_valid cons x k hv
  rcases and_pow_cases x k with h0 | h1
  · have e : x &&& (2 ^ (k + 1) - 1) = x &&& (2 ^ k - 1) := by
      rw [and_succ_split, h0, Nat.or_zero]
    exact List.mem_filter.mpr ⟨by rw [e]; exact List.mem_cons_self, hok⟩
  · have e : x &&& (2 ^ (k + 1) - 1) = (x &&& (2 ^ k - 1)) ||| 2 ^ k := by
      rw [and_succ_split, h1]
    exact List.mem_filter.mpr
      ⟨by rw [e]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _), hok⟩

/-- Completeness of a run of levels: if the restriction to `a` bits is listed, so is
the restriction to `a + n` bits in the output of the run. -/
theorem levelsFrom_mem (cons : List (List Nat × Bool)) (x : Nat)
    (hv : ∀ c ∈ cons, consB x c = true) :
    ∀ n a S, x &&& (2 ^ a - 1) ∈ S → x &&& (2 ^ (a + n) - 1) ∈ levelsFrom cons a n S
  | 0, a, S, hS => by
      simpa [levelsFrom] using hS
  | n + 1, a, S, hS => by
      have h := levelsFrom_mem cons x hv n (a + 1) (stepLevel cons a S)
        (stepLevel_mem cons x a S hS hv)
      have e : a + (n + 1) = a + 1 + n := by omega
      rw [e]
      unfold levelsFrom
      exact h

/-- Completeness from the empty word: the restriction to `n` bits of a valid word
below `2 ^ n` is listed by the run of all `n` levels. -/
theorem mem_levelsFrom_of_valid (cons : List (List Nat × Bool)) (x n : Nat) (hx : x < 2 ^ n)
    (hv : ∀ c ∈ cons, consB x c = true) : x ∈ levelsFrom cons 0 n [0] := by
  have h := levelsFrom_mem cons x hv n 0 [0] (by simp)
  have e : (2 : Nat) ^ 0 - 1 = 0 := rfl
  rw [Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx] at h
  exact h

/-- A run of levels, started from a listed restriction, lists the restriction to the
later levels (the output `T` is the run computed by a kernel check). -/
theorem chunk_mem (cons : List (List Nat × Bool)) (x a n : Nat) (S T : List Nat)
    (hv : ∀ c ∈ cons, consB x c = true) (hS : x &&& (2 ^ a - 1) ∈ S)
    (hT : levelsFrom cons a n S = T) : x &&& (2 ^ (a + n) - 1) ∈ T := by
  rw [← hT]
  exact levelsFrom_mem cons x hv n a S hS

end SnarkBounds.CC4SevenBits
