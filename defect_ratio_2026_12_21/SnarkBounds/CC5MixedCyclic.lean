module

public import SnarkBounds.CC5MixedCycle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section


/-!
# Cyclic path costs of periodic column words

A cyclic word of `N` columns is a function `wd : ℕ → Q` read on `range N`. Its
closed path cost is a sum over the consecutive pairs, and for a transition cost
of the form `conn s t + loc t` the closed cost splits into a transition sum and
a column sum.
-/

namespace SnarkBounds
namespace CC5MixedCyclic

open SnarkBounds.CC5MixedCycle

variable {Q : Type}

theorem pc_snoc_pair (cost : Q → Q → Nat) (x : List Q) (a b : Q) :
    pc cost (x ++ [a, b]) = pc cost (x ++ [a]) + cost a b := by
  have h := pc_append_cons cost x a [b]
  have h2 : pc cost (a :: [b]) = cost a b := by simp [pc]
  simpa [h2] using h

theorem pc_range_sum (cost : Q → Q → Nat) (f : Nat → Q) :
    ∀ k : Nat, pc cost ((List.range k).map f ++ [f k]) =
      ∑ i ∈ Finset.range k, cost (f i) (f (i + 1))
  | 0 => by simp [pc]
  | k + 1 => by
    have ih := pc_range_sum cost f k
    rw [List.range_succ, List.map_append, List.map_singleton, Finset.sum_range_succ, ← ih]
    rw [List.append_assoc]
    simpa using pc_snoc_pair cost ((List.range k).map f) (f k) (f (k + 1))

theorem sum_shift_mod (g : Nat → Nat) (N : Nat) (hN : 0 < N) :
    ∑ i ∈ Finset.range N, g ((i + 1) % N) = ∑ i ∈ Finset.range N, g i := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ (fun i => g ((i + 1) % (k + 1))), Finset.sum_range_succ' g,
    Nat.mod_self]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The closed path cost of a periodic word of `N` columns is the sum of the
transition costs around the cycle. -/
theorem cyc_periodic (cost : Q → Q → Nat) (wd : Nat → Q) (N : Nat) (hN : 0 < N) :
    cyc cost ((List.range N).map wd) =
      ∑ i ∈ Finset.range N, cost (wd i) (wd ((i + 1) % N)) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  let f : Nat → Q := fun i => wd (i % (k + 1))
  have hmap : (List.range (k + 1)).map wd = (List.range (k + 1)).map f := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp [f, Nat.mod_eq_of_lt hi]
  have htake : ((List.range (k + 1)).map wd).take 1 = [wd 0] := by
    simp [List.range_succ_eq_map]
  have hclose : wd 0 = f (k + 1) := by simp [f]
  unfold cyc
  rw [htake, hmap, hclose, pc_range_sum cost f (k + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  simp [f, Nat.mod_eq_of_lt hi]

/-- Closed cost of a cost of the form `conn s t + loc t`: the transition part plus
the column part. -/
theorem cyc_split (c : Q → Q → Nat) (l : Q → Nat) (wd : Nat → Q) (N : Nat) (hN : 0 < N) :
    cyc (fun s t => c s t + l t) ((List.range N).map wd) =
      ∑ i ∈ Finset.range N, c (wd i) (wd ((i + 1) % N)) +
        ∑ i ∈ Finset.range N, l (wd i) := by
  rw [cyc_periodic _ wd N hN]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact sum_shift_mod (fun i => l (wd i)) N hN

end CC5MixedCyclic
end SnarkBounds
