module

@[expose] public section

namespace SnarkBounds

/-!
# Structural popcount for the CC5 finite certificates

`popcountFuel k n` counts the set bits of `n` among the low `k` positions by
structural recursion on `k`, so the kernel reduces it (the former `while`
loop was stuck for the kernel). `popcount64 w` counts the bits of a 64-bit
word. Lemmas here are core-only; the finite-set transfer lives in
`SnarkBounds.CC5PopcountBits`.
-/

/-- Number of set bits of `n` among positions `0 .. k-1`. -/
def popcountFuel : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => n % 2 + popcountFuel k (n / 2)

/-- Population count of a 64-bit word. -/
def popcount64 (w : UInt64) : Nat :=
  popcountFuel 64 w.toNat

theorem popcountFuel_zero_right (k : Nat) : popcountFuel k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [popcountFuel, ih]

theorem popcountFuel_succ (k n : Nat) :
    popcountFuel (k + 1) n = n % 2 + popcountFuel k (n / 2) := rfl

/-- Splitting the fuel: the low `a` positions and the positions from `a` on. -/
theorem popcountFuel_add (a b n : Nat) :
    popcountFuel (a + b) n = popcountFuel a n + popcountFuel b (n / 2 ^ a) := by
  induction a generalizing n with
  | zero => simp [popcountFuel]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    have h2 : n / 2 ^ (a + 1) = n / 2 / 2 ^ a := by
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rw [h1, popcountFuel_succ, ih, popcountFuel_succ, h2]
    omega

/-- An 8-bit window: only the low eight bits count. -/
theorem popcountFuel_eight_mod (n : Nat) :
    popcountFuel 8 n = popcountFuel 8 (n % 256) := by
  simp only [popcountFuel]
  omega

/-- A 64-bit word with no bits at positions `35 ..` counts its low 35 bits. -/
theorem popcount64_eq_fuel35 (w : UInt64) (h : w.toNat < 2 ^ 35) :
    popcount64 w = popcountFuel 35 w.toNat := by
  unfold popcount64
  have h64 : (64 : Nat) = 35 + 29 := rfl
  rw [h64, popcountFuel_add]
  have hz : w.toNat / 2 ^ 35 = 0 := Nat.div_eq_of_lt h
  rw [hz, popcountFuel_zero_right, Nat.add_zero]

end SnarkBounds
