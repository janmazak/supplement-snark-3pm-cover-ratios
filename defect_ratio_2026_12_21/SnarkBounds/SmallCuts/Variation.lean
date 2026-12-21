module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace SnarkBounds

open Finset

private def scIndex (n k : ℕ) : Fin (n + 1) :=
  ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

private def scValue {n : ℕ} (f : Fin (n + 1) → ℕ) (k : ℕ) : ℕ :=
  f (scIndex n k)

private def scWeight {n : ℕ} (w : Fin (n + 1) → ℕ) (k : ℕ) : ℕ :=
  w (scIndex n k)

private theorem scIndex_step {n k : ℕ} (hk : k < n) :
    scIndex n (k + 1) = scIndex n k + 1 := by
  apply Fin.ext
  simp [scIndex, Fin.val_add, Nat.mod_eq_of_lt (show k < n + 1 by omega)]

private theorem scPath {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (F W : ℕ → ℕ) (hstep : ∀ k, k < n → F (k + 1) ≤ F k + W k) :
    F b ≤ F a + ∑ k ∈ Finset.Ico a b, W k := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | @succ b hab ih =>
      rw [Finset.sum_Ico_succ_top hab]
      calc
        F (b + 1) ≤ F b + W b := hstep b (by omega)
        _ ≤ (F a + ∑ k ∈ Finset.Ico a b, W k) + W b := by omega
        _ = F a + (∑ k ∈ Finset.Ico a b, W k + W b) := by omega

private theorem scPathDown {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (F W : ℕ → ℕ) (hstep : ∀ k, k < n → F k ≤ F (k + 1) + W k) :
    F a ≤ F b + ∑ k ∈ Finset.Ico a b, W k := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | @succ b hab ih =>
      rw [Finset.sum_Ico_succ_top hab]
      calc
        F a ≤ F b + ∑ k ∈ Finset.Ico a b, W k := ih (by omega)
        _ ≤ F (b + 1) + W b + ∑ k ∈ Finset.Ico a b, W k := by
          exact Nat.add_le_add_right (hstep b (by omega)) _
        _ = F (b + 1) + (∑ k ∈ Finset.Ico a b, W k + W b) := by omega

theorem smallCut_cyclic_variation {n m : ℕ} (f w : Fin (n + 1) → ℕ)
    (hup : ∀ i, f (i + 1) ≤ f i + w i)
    (hdown : ∀ i, f i ≤ f (i + 1) + w i)
    (hz : ∃ i, f i = 0) (hm : ∃ i, f i = m) :
    2 * m ≤ ∑ i, w i := by
  classical
  let F := scValue f
  let W := scWeight w
  have hidx (k : ℕ) (hk : k ≤ n) : scIndex n k = ⟨k, by omega⟩ := by
    apply Fin.ext
    simp [scIndex, Nat.mod_eq_of_lt (by omega : k < n + 1)]
  have hstepUp : ∀ k, k < n → F (k + 1) ≤ F k + W k := by
    intro k hk
    change f (scIndex n (k + 1)) ≤ f (scIndex n k) + w (scIndex n k)
    rw [scIndex_step hk]
    exact hup (scIndex n k)
  have hstepDown : ∀ k, k < n → F k ≤ F (k + 1) + W k := by
    intro k hk
    change f (scIndex n k) ≤ f (scIndex n (k + 1)) + w (scIndex n k)
    rw [scIndex_step hk]
    exact hdown (scIndex n k)
  have hwrapUp : F 0 ≤ F n + W n := by
    have hn := hidx n (le_rfl)
    have h0 := hidx 0 (Nat.zero_le n)
    change f (scIndex n 0) ≤ f (scIndex n n) + w (scIndex n n)
    rw [h0, hn]
    have hlast : (⟨n, by omega⟩ : Fin (n + 1)) + 1 = (⟨0, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_self]
    simpa [hlast] using hup (⟨n, by omega⟩ : Fin (n + 1))
  have hwrapDown : F n ≤ F 0 + W n := by
    have hn := hidx n (le_rfl)
    have h0 := hidx 0 (Nat.zero_le n)
    change f (scIndex n n) ≤ f (scIndex n 0) + w (scIndex n n)
    rw [hn, h0]
    have hlast : (⟨n, by omega⟩ : Fin (n + 1)) + 1 = (⟨0, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_self]
    simpa [hlast] using hdown (⟨n, by omega⟩ : Fin (n + 1))
  rcases hz with ⟨lo, hlo⟩
  rcases hm with ⟨hi, hhi⟩
  let a := lo.val
  let b := hi.val
  have ha : a ≤ n := Nat.le_of_lt_succ lo.is_lt
  have hb : b ≤ n := Nat.le_of_lt_succ hi.is_lt
  have hF_a : F a = 0 := by
    change f (scIndex n a) = 0
    rw [hidx a ha]
    exact hlo
  have hF_b : F b = m := by
    change f (scIndex n b) = m
    rw [hidx b hb]
    exact hhi
  have hsum : (∑ i, w i) = ∑ k ∈ Finset.range (n + 1), W k := by
    calc
      ∑ i, w i = ∑ i : Fin (n + 1), W i.val := by
        apply Finset.sum_congr rfl
        intro i hi
        have hidx' : scIndex n i.val = i := by
          apply Fin.ext
          simp [scIndex, Nat.mod_eq_of_lt i.is_lt]
        change w i = w (scIndex n i.val)
        rw [hidx']
      _ = ∑ k ∈ Finset.range (n + 1), W k := by
        rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => W k)]
  rcases le_total a b with hab | hba
  · have hone := scPath hab hb F W hstepUp
    have htwo₁ := scPathDown (show b ≤ n from hb) (show n ≤ n from le_rfl)
      F W hstepDown
    have htwo₂ := scPathDown (show 0 ≤ a from Nat.zero_le a) ha F W hstepDown
    have hwrap : F b ≤ F a + (∑ k ∈ Finset.Ico b (n + 1), W k +
        ∑ k ∈ Finset.Ico 0 a, W k) := by
      rw [Finset.sum_Ico_succ_top (show b ≤ n by exact hb)]
      omega
    have hdecomp : (∑ k ∈ Finset.Ico a b, W k) +
        (∑ k ∈ Finset.Ico b (n + 1), W k + ∑ k ∈ Finset.Ico 0 a, W k) =
        ∑ k ∈ Finset.range (n + 1), W k := by
      calc
        _ = (∑ k ∈ Finset.Ico 0 a, W k) + (∑ k ∈ Finset.Ico a b, W k) +
            ∑ k ∈ Finset.Ico b (n + 1), W k := by ac_rfl
        _ = (∑ k ∈ Finset.Ico 0 b, W k) + ∑ k ∈ Finset.Ico b (n + 1), W k := by
          rw [Finset.sum_Ico_consecutive W (Nat.zero_le a) hab]
        _ = ∑ k ∈ Finset.Ico 0 (n + 1), W k := by
          rw [Finset.sum_Ico_consecutive W (Nat.zero_le b) (by omega : b ≤ n + 1)]
        _ = ∑ k ∈ Finset.range (n + 1), W k := by rw [Finset.range_eq_Ico]
    rw [hsum]
    rw [hF_a, hF_b] at hone hwrap
    omega
  · have hone := scPathDown hba ha F W hstepDown
    have hwrap : F b ≤ F a + (∑ k ∈ Finset.Ico a (n + 1), W k +
        ∑ k ∈ Finset.Ico 0 b, W k) := by
      have hfirst := scPath ha (Nat.le_refl n) F W hstepUp
      have hzero := scPath (Nat.zero_le b) hb F W hstepUp
      rw [Finset.sum_Ico_succ_top (show a ≤ n by exact ha)]
      omega
    have hdecomp : (∑ k ∈ Finset.Ico b a, W k) +
        (∑ k ∈ Finset.Ico a (n + 1), W k + ∑ k ∈ Finset.Ico 0 b, W k) =
        ∑ k ∈ Finset.range (n + 1), W k := by
      calc
        _ = (∑ k ∈ Finset.Ico 0 b, W k) + (∑ k ∈ Finset.Ico b a, W k) +
            ∑ k ∈ Finset.Ico a (n + 1), W k := by ac_rfl
        _ = (∑ k ∈ Finset.Ico 0 a, W k) + ∑ k ∈ Finset.Ico a (n + 1), W k := by
          rw [Finset.sum_Ico_consecutive W (Nat.zero_le b) hba]
        _ = ∑ k ∈ Finset.Ico 0 (n + 1), W k := by
          rw [Finset.sum_Ico_consecutive W (Nat.zero_le a) (by omega : a ≤ n + 1)]
        _ = ∑ k ∈ Finset.range (n + 1), W k := by rw [Finset.range_eq_Ico]
    rw [hsum]
    rw [hF_a, hF_b] at hone hwrap
    omega

end SnarkBounds
