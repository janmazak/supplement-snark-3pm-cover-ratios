module

public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel

@[expose] public section

namespace SnarkBounds

/-- In cyclic order, a step from inside a proper interval to outside it
must land at its right endpoint, unless the step wraps around the index 0. -/
lemma smallCut_nat_strip_exit {N len u v : ℕ}
    (hlen : len < N) (hu : u < len) (hv : len ≤ v)
    (huN : u < N) (hvN : v < N)
    (hadj : v = (u+1) % N ∨ u = (v+1) % N) :
    v = len ∨ v + 1 = N := by
  rcases hadj with h | h
  · by_cases hwrap : u+1 < N
    · rw [Nat.mod_eq_of_lt hwrap] at h
      left
      omega
    · have : u+1 = N := by omega
      have : u < len := hu
      omega
  · by_cases hwrap : v+1 < N
    · rw [Nat.mod_eq_of_lt hwrap] at h
      have : v < len := by omega
      omega
    · right
      have : v+1 = N := by omega
      exact this

/-- A step leaving a proper cyclic interval exits at its left or right end. -/
lemma smallCut_strip_exit {n len : ℕ} (start i j : Fin (n+1))
    (hlen : len < n+1) (hi : (i-start).val < len)
    (hj : ¬ (j-start).val < len)
    (hadj : j = i+1 ∨ i = j+1) :
    j = start-1 ∨ j = start + (⟨len, hlen⟩ : Fin (n+1)) := by
  have hN : 1 < n+1 := by omega
  let u := (i-start).val
  let v := (j-start).val
  have huN : u < n+1 := (i-start).isLt
  have hvN : v < n+1 := (j-start).isLt
  have hu : u < len := hi
  have hv : len ≤ v := by omega
  have hsteps : v = (u+1) % (n+1) ∨ u = (v+1) % (n+1) := by
    rcases hadj with h | h
    · have hrel : j-start = (i-start)+1 := by rw [h]; abel
      left
      have hval := congrArg Fin.val hrel
      have hval1 : (1 : Fin (n+1)).val = 1 := by
        simp [Nat.mod_eq_of_lt hN]
      simpa [u, v, Fin.val_add, hval1] using hval
    · have hrel : i-start = (j-start)+1 := by rw [h]; abel
      right
      have hval := congrArg Fin.val hrel
      have hval1 : (1 : Fin (n+1)).val = 1 := by
        simp [Nat.mod_eq_of_lt hN]
      simpa [u, v, Fin.val_add, hval1] using hval
  have hexit := smallCut_nat_strip_exit hlen hu hv huN hvN hsteps
  rcases hexit with hright | hleft
  · right
    have hEq : j-start = (⟨len, hlen⟩ : Fin (n+1)) := Fin.ext (by simpa [v] using hright)
    calc
      j = start + (j-start) := by abel
      _ = start + (⟨len, hlen⟩ : Fin (n+1)) := by rw [hEq]
  · left
    have hjn : v = n := by omega
    have hEq : j-start = -1 := Fin.ext (by simpa [v, Fin.coe_neg_one] using hjn)
    calc
      j = start + (j-start) := by abel
      _ = start - 1 := by rw [hEq]; abel

end SnarkBounds
