module

public import SnarkBounds.PrismSubstitution.Host
public import SnarkBounds.SmallCuts.Variation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace SnarkBounds.PrismSubstitution

open Finset

/-- The three attachment colours of the even prism. The rung preserves
the column, and the rim edges go to the next and previous columns. -/
def prismJoin (n : ℕ) (c : Fin 3) : Fin n ≃ Fin n :=
  ![Equiv.refl _, finRotate n, (finRotate n).symm] c

/-- A prism column has distinct neighbours along its three host edges. -/
theorem prismJoin_injective {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    Function.Injective (fun c => prismJoin n c i) := by
  have : NeZero n := i.neZero
  let offset (c : Fin 3) : Fin n := ![0, 1, -1] c
  have happly (c : Fin 3) : prismJoin n c i = i + offset c := by
    fin_cases c
    · exact (add_zero i).symm
    · exact finRotate_apply i
    · change (finRotate n).symm i = i + (-(1 : Fin n))
      simpa only [sub_eq_add_neg] using finRotate_symm_apply i
  have hval (c : Fin 3) : (offset c).val = ![0, 1, n - 1] c := by
    have hOne : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
    fin_cases c
    · rfl
    · exact hOne
    · change (-(1 : Fin n)).val = n - 1
      cases n with
      | zero => omega
      | succ n => exact Fin.coe_neg_one
  intro a b h
  have hoff := add_left_cancel ((happly a).symm.trans (h.trans (happly b)))
  have hv := congrArg Fin.val hoff
  rw [hval, hval] at hv
  fin_cases a <;> fin_cases b
  · rfl
  · change (0 : ℕ) = 1 at hv; omega
  · change 0 = n - 1 at hv; omega
  · change (1 : ℕ) = 0 at hv; omega
  · rfl
  · change 1 = n - 1 at hv; omega
  · change n - 1 = 0 at hv; omega
  · change n - 1 = 1 at hv; omega
  · rfl

private def crossing (x y : Bool) : ℕ := if x = y then 0 else 1

private theorem crossing_comm (x y : Bool) : crossing x y = crossing y x := by
  simp [crossing, eq_comm]

private theorem crossing_rim_ge_two {n : ℕ} (f : Fin (n + 1) → Bool)
    (h : ∃ i j, f i ≠ f j) : 2 ≤ ∑ i, crossing (f i) (f (finRotate _ i)) := by
  let a (i : Fin (n + 1)) : ℕ := (f i).toNat
  let w (i : Fin (n + 1)) := crossing (f i) (f (finRotate _ i))
  have hup (i : Fin (n + 1)) : a (i + 1) ≤ a i + w i := by
    simp only [a, w, finRotate_apply]
    cases f i <;> cases f (i + 1) <;> decide
  have hdown (i : Fin (n + 1)) : a i ≤ a (i + 1) + w i := by
    simp only [a, w, finRotate_apply]
    cases f i <;> cases f (i + 1) <;> decide
  obtain ⟨i, j, hij⟩ := h
  have hrs : (∃ i, a i = 0) ∧ (∃ i, a i = 1) := by
    cases hi : f i <;> cases hj : f j
    · exact (hij (hi.trans hj.symm)).elim
    · exact ⟨⟨i, by simp [a, hi]⟩, ⟨j, by simp [a, hj]⟩⟩
    · exact ⟨⟨j, by simp [a, hj]⟩, ⟨i, by simp [a, hi]⟩⟩
    · exact (hij (hi.trans hj.symm)).elim
  exact smallCut_cyclic_variation a w hup hdown hrs.1 hrs.2

private theorem rotation_flips_parity {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (heven : n % 2 = 0) (i : Fin n) :
    (finRotate n i).val % 2 = 0 ↔ i.val % 2 ≠ 0 := by
  have hone : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
  rw [finRotate_apply, Fin.val_add, hone]
  have hi := i.isLt
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self]
    omega

/-- The two rims are read by alternating the bipartition class with the
parity of the column. A split rim contributes at least two edges, and any
cut splitting just one rim also contains a rung. -/
theorem prismJoin_threeEdgeConnected {n : ℕ} (hn : 4 ≤ n) (heven : n % 2 = 0) :
    HostThreeEdgeConnected (prismJoin n) := by
  cases n with
  | zero => omega
  | succ n =>
    intro side hnontrivial
    let A (i : Fin (n + 1)) := if i.val % 2 = 0 then side (.inl i) else side (.inr i)
    let B (i : Fin (n + 1)) := if i.val % 2 = 0 then side (.inr i) else side (.inl i)
    let rung (i : Fin (n + 1)) := crossing (A i) (B i)
    let rimA (i : Fin (n + 1)) := crossing (A i) (A (finRotate _ i))
    let rimB (i : Fin (n + 1)) := crossing (B i) (B (finRotate _ i))
    let R := finRotate (n + 1)
    have hrung (i : Fin (n + 1)) : crossing (side (.inl i)) (side (.inr i)) = rung i := by
      by_cases hi : i.val % 2 = 0 <;> simp [rung, A, B, hi, crossing_comm]
    have hrims (i : Fin (n + 1)) :
        crossing (side (.inl i)) (side (.inr (R i))) +
          crossing (side (.inl (R i))) (side (.inr i)) = rimA i + rimB i := by
      have hflip := rotation_flips_parity hn heven i
      change (R i).val % 2 = 0 ↔ i.val % 2 ≠ 0 at hflip
      change _ = crossing (A i) (A (R i)) + crossing (B i) (B (R i))
      by_cases hi : i.val % 2 = 0
      · have hj : (R i).val % 2 ≠ 0 := fun hj => (hflip.mp hj) hi
        simp only [A, B, hi, hj, ite_true, ite_false]
        rw [crossing_comm (side (.inr i))]
      · have hj : (R i).val % 2 = 0 := hflip.mpr hi
        simp only [A, B, hi, hj, ite_true, ite_false]
        rw [crossing_comm (side (.inr i)), Nat.add_comm]
    have hcount : (hostCut (prismJoin (n + 1)) side).card =
        (∑ i, rung i) + (∑ i, rimA i) + (∑ i, rimB i) := by
      rw [hostCut, Finset.card_filter, Fintype.sum_prod_type]
      have hite (x y : Bool) : (if x ≠ y then 1 else 0 : ℕ) = crossing x y := by
        by_cases h : x = y <;> simp [crossing, h]
      simp only [Fin.sum_univ_three, hite]
      change (∑ i, (crossing (side (.inl i)) (side (.inr i)) +
        crossing (side (.inl i)) (side (.inr (R i))) +
        crossing (side (.inl i)) (side (.inr (R.symm i))))) = _
      simp only [Finset.sum_add_distrib]
      have hrotate : (∑ i, crossing (side (.inl i)) (side (.inr (R.symm i)))) =
          ∑ i, crossing (side (.inl (R i))) (side (.inr i)) := by
        symm
        simpa using (Equiv.sum_comp R (fun i => crossing (side (.inl i)) (side (.inr (R.symm i)))))
      rw [hrotate]
      calc
        _ = (∑ i, crossing (side (.inl i)) (side (.inr i))) +
            ∑ i, (crossing (side (.inl i)) (side (.inr (R i))) +
              crossing (side (.inl (R i))) (side (.inr i))) := by rw [Finset.sum_add_distrib, Nat.add_assoc]
        _ = _ := by simp only [hrung, hrims, Finset.sum_add_distrib, Nat.add_assoc]
    rw [hcount]
    have hrungpos (i : Fin (n + 1)) (hi : A i ≠ B i) : 1 ≤ ∑ j, rung j := by
      have hle := Finset.single_le_sum (s := (univ : Finset (Fin (n + 1))))
        (f := rung) (fun _ _ => Nat.zero_le _) (mem_univ i)
      simpa [rung, crossing, hi] using hle
    by_cases ha : ∃ i j, A i ≠ A j
    · have ha2 := crossing_rim_ge_two A ha
      by_cases hb : ∃ i j, B i ≠ B j
      · have hb2 := crossing_rim_ge_two B hb
        change 2 ≤ ∑ i, rimA i at ha2
        change 2 ≤ ∑ i, rimB i at hb2
        omega
      · push Not at hb
        obtain ⟨i, j, hneq⟩ := ha
        have hrs : ∃ k, A k ≠ B k := by
          by_contra! hEq
          exact hneq ((hEq i).trans ((hb i j).trans (hEq j).symm))
        obtain ⟨k, hk⟩ := hrs
        have := hrungpos k hk
        change 2 ≤ ∑ i, rimA i at ha2
        omega
    · push Not at ha
      by_cases hb : ∃ i j, B i ≠ B j
      · have hb2 := crossing_rim_ge_two B hb
        obtain ⟨i, j, hneq⟩ := hb
        have hrs : ∃ k, A k ≠ B k := by
          by_contra! hEq
          exact hneq ((hEq i).symm.trans ((ha i j).trans (hEq j)))
        obtain ⟨k, hk⟩ := hrs
        have := hrungpos k hk
        change 2 ≤ ∑ i, rimB i at hb2
        omega
      · push Not at hb
        have hne : A 0 ≠ B 0 := by
          intro heq
          have hs (x : Fin (n + 1) ⊕ Fin (n + 1)) : side x = A 0 := by
            cases x with
            | inl i =>
              by_cases hi : i.val % 2 = 0
              · simpa [A, hi] using ha i 0
              · simpa [B, hi] using (hb i 0).trans heq.symm
            | inr i =>
              by_cases hi : i.val % 2 = 0
              · simpa [B, hi] using (hb i 0).trans heq.symm
              · simpa [A, hi] using ha i 0
          obtain ⟨x, y, hxy⟩ := hnontrivial
          exact hxy ((hs x).trans (hs y).symm)
        have hall : ∀ i, rung i = 1 := by
          intro i
          simp [rung, crossing, show A i ≠ B i from fun heq =>
            hne ((ha i 0).symm.trans (heq.trans (hb i 0)))]
        have hlarge : (∑ i, rung i) = n + 1 := by simp [hall]
        omega

end SnarkBounds.PrismSubstitution
