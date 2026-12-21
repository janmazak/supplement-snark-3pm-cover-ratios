module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


set_option maxRecDepth 500000
set_option maxHeartbeats 1000000

open Finset

namespace SnarkBounds

-- Work Package 6B: Generic max-plus potential certificate for transfer matrices (Lemma lem:potential).

/-- The circular successor in Fin n for n > 0. -/
def finNext (n : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Telescoping lemma: in any circular state walk on a finite ring of size n,
    the sum of differences h(w(next(i))) - h(w(i)) is exactly zero. -/
theorem telescoping_potential_sum {α : Type*} (h : α → ℤ) (n : ℕ) [NeZero n]
    (w : Fin n → α) :
    (∑ i : Fin n, (h (w (finNext n i)) - h (w i))) = 0 := by
  have h_split : (∑ i : Fin n, (h (w (finNext n i)) - h (w i))) =
      (∑ i : Fin n, h (w (finNext n i))) - (∑ i : Fin n, h (w i)) := by
    rw [← sum_sub_distrib]
  rw [h_split]
  have h_bij : (∑ i : Fin n, h (w (finNext n i))) = (∑ i : Fin n, h (w i)) := by
    let f : Fin n ≃ Fin n := {
      toFun := finNext n
      invFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
      left_inv := by
        intro ⟨x, hx⟩
        dsimp [finNext]
        ext
        dsimp
        have hn : n > 0 := NeZero.pos n
        have : ((x + 1) % n + n - 1) % n = x := by
          by_cases hx_max : x + 1 = n
          · rw [hx_max, Nat.mod_self, zero_add]
            have : n - 1 < n := Nat.sub_lt hn (by omega)
            rw [Nat.mod_eq_of_lt this]
            omega
          · have h_lt : x + 1 < n := by omega
            rw [Nat.mod_eq_of_lt h_lt]
            have : x + 1 + n - 1 = x + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        exact this
      right_inv := by
        intro ⟨x, hx⟩
        dsimp [finNext]
        ext
        dsimp
        have hn : n > 0 := NeZero.pos n
        have : ((x + n - 1) % n + 1) % n = x := by
          by_cases hx0 : x = 0
          · subst hx0
            have : (0 + n - 1) = n - 1 := by omega
            rw [this]
            have h_sub_lt : n - 1 < n := Nat.sub_lt hn (by omega)
            rw [Nat.mod_eq_of_lt h_sub_lt]
            have : n - 1 + 1 = n := by omega
            rw [this, Nat.mod_self]
          · have : x + n - 1 = (x - 1) + n := by omega
            rw [this, Nat.add_mod_right]
            have h_lt : x - 1 < n := by omega
            rw [Nat.mod_eq_of_lt h_lt]
            have : x - 1 + 1 = x := by omega
            rw [this, Nat.mod_eq_of_lt hx]
        exact this
    }
    exact Equiv.sum_comp f (fun y => h (w y))
  rw [h_bij, sub_self]

/-- Lemma lem:potential (Potential certificate lower bound):
    If block transition matrices T_i satisfy T_i(s, t) <= e_i - d_i + h(t) - h(s) for all transitions,
    then the total coverage along any closed state walk is bounded above by ∑ e_i - ∑ d_i,
    certifying that the defect is at least ∑ d_i. -/
theorem potential_certificate_bound {α : Type*} (h : α → ℤ) (n : ℕ) [NeZero n]
    (T : Fin n → α → α → ℤ) (e d : Fin n → ℤ)
    (h_trans : ∀ (i : Fin n) (s t : α), T i s t ≤ e i - d i + h t - h s)
    (w : Fin n → α) :
    (∑ i : Fin n, T i (w i) (w (finNext n i))) ≤ (∑ i : Fin n, e i) - (∑ i : Fin n, d i) := by
  have h_step : (∑ i : Fin n, T i (w i) (w (finNext n i))) ≤
      ∑ i : Fin n, (e i - d i + (h (w (finNext n i)) - h (w i))) := by
    apply sum_le_sum
    intro i _
    have := h_trans i (w i) (w (finNext n i))
    linarith
  have h_alg : (∑ i : Fin n, (e i - d i + (h (w (finNext n i)) - h (w i)))) =
      (∑ i : Fin n, e i) - (∑ i : Fin n, d i) + (∑ i : Fin n, (h (w (finNext n i)) - h (w i))) := by
    rw [sum_add_distrib, sum_sub_distrib]
  rw [h_alg, telescoping_potential_sum h n w, add_zero] at h_step
  exact h_step

/-- Lemma lem:potential (Tight equality walk):
    If a closed state walk attains equality at every step, then the total coverage
    equals exactly ∑ e_i - ∑ d_i, attaining the exact defect bound. -/
theorem potential_certificate_exact {α : Type*} (h : α → ℤ) (n : ℕ) [NeZero n]
    (T : Fin n → α → α → ℤ) (e d : Fin n → ℤ)
    (w : Fin n → α)
    (h_tight : ∀ i : Fin n, T i (w i) (w (finNext n i)) = e i - d i + h (w (finNext n i)) - h (w i)) :
    (∑ i : Fin n, T i (w i) (w (finNext n i))) = (∑ i : Fin n, e i) - (∑ i : Fin n, d i) := by
  have h_sum : (∑ i : Fin n, T i (w i) (w (finNext n i))) =
      ∑ i : Fin n, (e i - d i + (h (w (finNext n i)) - h (w i))) := by
    apply sum_congr rfl
    intro i _
    have h_eq : e i - d i + h (w (finNext n i)) - h (w i) = e i - d i + (h (w (finNext n i)) - h (w i)) := by ring
    rw [h_tight i, h_eq]
  have h_alg : (∑ i : Fin n, (e i - d i + (h (w (finNext n i)) - h (w i)))) =
      (∑ i : Fin n, e i) - (∑ i : Fin n, d i) + (∑ i : Fin n, (h (w (finNext n i)) - h (w i))) := by
    rw [sum_add_distrib, sum_sub_distrib]
  rw [h_sum, h_alg, telescoping_potential_sum h n w, add_zero]

def d_TB_array : Array (Array (Option Int)) := #[
  #[some 24, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 19],
  #[none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none],
  #[none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 24, none, none],
  #[none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, some 25, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, some 25, none, none, none, none, none, none, some 25, none, none, none],
  #[none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, some 24, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 24, none, none, none, none],
  #[none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, some 25, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, some 25, none, none, none, none, none],
  #[none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 25, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 25, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some 18, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, some 25, none, none, none, none, none, none, some 22, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 22, none],
  #[some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21],
  #[none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none],
  #[none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 24, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none],
  #[none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, some 24, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 24, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, some 21, none, none, none, none, none, none, none, none, some 21, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 22, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none],
  #[some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21],
  #[none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none],
  #[none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, some 24, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 24, none, none, none, none],
  #[none, none, none, none, none, some 21, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, some 24, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 22, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21, none, none],
  #[none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 21, none],
  #[some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none],
  #[none, none, none, none, some 21, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, none, none, some 21, some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 22, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, some 25, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none],
  #[some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21],
  #[none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none],
  #[none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 25, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, some 25, none, none, none, none, none, none, none, none, some 24, none, none],
  #[none, none, none, some 21, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 22, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 21, none],
  #[some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21],
  #[none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none],
  #[none, none, some 21, none, none, none, none, none, none, none, none, some 21, none, none, none, none, some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, none, none, some 21, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 22, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, some 24, none, none, none],
  #[some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21],
  #[none, some 21, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, some 21, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 18, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 21, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, some 21, none, none],
  #[none, none, none, none, none, none, none, none, some 23, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 24, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 21, none],
  #[some 17, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, none, none, some 21, none, none, none, none, none, none, none, none, some 18]
]

def d_RR_array : Array (Array (Option Int)) := #[
  #[some 4, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 3],
  #[none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none],
  #[none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some 2, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none],
  #[some 4, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 3],
  #[none, none, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, some 4, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none],
  #[some 4, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 3],
  #[none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none],
  #[none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none],
  #[some 3, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 3],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, some 3, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[some 4, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 3],
  #[none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none],
  #[none, none, some 4, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none],
  #[some 3, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 3],
  #[none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, some 3, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none],
  #[some 3, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 5, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 3],
  #[none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 2, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 3, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none],
  #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, some 3, none, none],
  #[none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none],
  #[some 1, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, some 2]
]

def d_TB (s t : Fin 64) : Option Int :=
  (d_TB_array.getD s.val #[]).getD t.val none
def d_RR (s t : Fin 64) : Option Int :=
  (d_RR_array.getD s.val #[]).getD t.val none

def optionIntLe (x : Option Int) (y : Int) : Prop :=
  match x with
  | none => True
  | some z => z ≤ y

def optionIntLeB (x : Option Int) (y : Int) : Bool :=
  match x with
  | none => true
  | some z => decide (z ≤ y)



def tbrrGeneratorPotentialArray : Array ℤ := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1,
  1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1,
  1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1,
  0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1
]

/-- The integer-valued state correction on the 64 boundary states. It is the
    negative of the generator's stored potential so that the transfer bound is
    written as `h t - h s`, in the same orientation as `lem:tbrrtransfer`. -/
def tbrrStateCorrection (s : Fin 64) : ℤ :=
  -(tbrrGeneratorPotentialArray.getD s.val 0)

/-- The nine common tight diagonal states from Lemma lem:tbrrtransfer:
    9, 10, 12, 17, 18, 20, 33, 34, 36. -/
def tbrrTightStates : List (Fin 64) := [
  ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩,
  ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩,
  ⟨33, by decide⟩, ⟨34, by decide⟩, ⟨36, by decide⟩
]

/-- Lemma `lem:tbrrtransfer` in `an earlier extended-results draft` (TB transfer bound).
    Every entry satisfies `D_TB(s,t) <= 24 + h(t) - h(s)`, where `h` is
    `tbrrStateCorrection`. -/
theorem tbrr_transfer_tb_bound (s t : Fin 64) :
    optionIntLe (d_TB s t) (24 + tbrrStateCorrection t - tbrrStateCorrection s) := by
  have h : ∀ s t : Fin 64,
      optionIntLeB (d_TB s t)
        (24 + tbrrStateCorrection t - tbrrStateCorrection s) = true := by
    decide +kernel
  have hst := h s t
  cases hd : d_TB s t <;> simp [optionIntLe, optionIntLeB, hd] at hst ⊢
  exact hst

/-- Lemma `lem:tbrrtransfer` in `an earlier extended-results draft` (RR transfer bound).
    Every entry satisfies `D_RR(s,t) <= 6 + h(t) - h(s)`. -/
theorem tbrr_transfer_rr_bound (s t : Fin 64) :
    optionIntLe (d_RR s t) (6 + tbrrStateCorrection t - tbrrStateCorrection s) := by
  have h : ∀ s t : Fin 64,
      optionIntLeB (d_RR s t)
        (6 + tbrrStateCorrection t - tbrrStateCorrection s) = true := by
    decide +kernel
  have hst := h s t
  cases hd : d_RR s t <;> simp [optionIntLe, optionIntLeB, hd] at hst ⊢
  exact hst

/-- Lemma lem:tbrrtransfer (TB tight diagonal states):
    Each of the 9 states attains exact coverage 24 on the diagonal transition in D_TB. -/
theorem tbrr_tight_states_tb_exact (s : Fin 64) (hs : s ∈ tbrrTightStates) :
    d_TB s s = some 24 := by
  revert s hs
  decide +kernel

/-- Lemma lem:tbrrtransfer (RR tight diagonal states):
    Each of the 9 states attains exact coverage 6 on the diagonal transition in D_RR. -/
theorem tbrr_tight_states_rr_exact (s : Fin 64) (hs : s ∈ tbrrTightStates) :
    d_RR s s = some 6 := by
  revert s hs
  decide +kernel

/-- Arithmetic sum of a listed tight diagonal TB entry. This is not yet the
    graph-theoretic endpoint corollary: that requires proving that the table is
    generated by the ladder matching states and that its entries are exact
    maximum coverages. -/
theorem tbrr_diagonal_sum_arithmetic (n : ℕ) (s : Fin 64) (hs : s ∈ tbrrTightStates) :
    (∑ _i : Fin n, (d_TB s s).getD 0) = 24 * (n : ℤ) ∧
      (30 * (n : ℤ) - 24 * (n : ℤ) = 6 * (n : ℤ)) := by
  have h_tb := tbrr_tight_states_tb_exact s hs
  constructor
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h_tb]
    simp
    ring
  · ring

end SnarkBounds
