module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel

@[expose] public section

namespace SnarkBounds

open Fin.NatCast

/-- A nonempty proper consecutive set of cyclic indices containing a prescribed
index can be extended until both of its ends are outside the given set. -/
theorem smallCut_exists_split_strip {n : ℕ} (B : Finset (Fin (n+1)))
    (base i : Fin (n+1)) (hbase : base ∉ B) (hi : i ∈ B) :
    ∃ (start : Fin (n+1)) (len : ℕ), 0 < len ∧ len ≤ B.card ∧ len < n+1 ∧
      (i-start).val < len ∧ (∀ j, (j-start).val < len → j ∈ B) ∧
      start - 1 ∉ B ∧ start + (len : Fin (n+1)) ∉ B := by
  classical
  let N := n + 1
  have hN : 0 < N := by dsimp [N]; omega
  let rank : ℕ → Fin N := fun s => ⟨s % N, Nat.mod_lt _ hN⟩
  have hrank (s : ℕ) (hs : s < N) : rank s = ⟨s, hs⟩ := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt hs
  have hrank_add (s t : ℕ) : rank (s+t) = rank s + rank t := by
    apply Fin.ext
    exact Nat.add_mod s t N
  let P : ℕ → Prop := fun s => base + rank s ∈ B
  let r := (i - base).val
  have hrN : r < N := by dsimp [r, N]; exact (i - base).isLt
  have hPr : P r := by
    dsimp [P, r]
    rw [hrank _ (i - base).isLt]
    have hsub : (⟨(i-base).val, (i-base).isLt⟩ : Fin N) = i-base := Fin.ext rfl
    rw [hsub]
    simpa using hi
  have hPzero : ¬ P 0 := by
    dsimp [P]
    rw [hrank 0 (by omega)]
    simpa using hbase
  have hrpos : 0 < r := by
    by_contra h
    have : r = 0 := by omega
    have hsub : i - base = 0 := by
      apply Fin.ext
      simpa [r] using this
    have hieq : i = base := sub_eq_zero.mp hsub
    subst i
    exact hbase hi
  have hPN : ¬ P N := by
    dsimp [P]
    have hcast : rank N = 0 := by
      apply Fin.ext
      simp [rank, N]
    rw [hcast]
    simpa using hbase

  let L : Finset ℕ := (Finset.range (r + 1)).filter (fun t => ¬ P t)
  have hL : L.Nonempty := by
    refine ⟨0, ?_⟩
    simp [L, hPzero]
  let a := L.max' hL
  have haL : a ∈ L := Finset.max'_mem L hL
  have haLt : a < r := by
    have haRange : a < r + 1 := Finset.mem_range.mp (Finset.mem_filter.mp haL).1
    have haAbsent : ¬ P a := (Finset.mem_filter.mp haL).2
    have haLe : a ≤ r := by omega
    by_contra h
    have heq : a = r := by omega
    rw [heq] at haAbsent
    exact haAbsent hPr
  have hmax : ∀ t, t < r + 1 → ¬ P t → t ≤ a := by
    intro t ht hnot
    exact Finset.le_max' L t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hnot⟩)

  let U : Finset ℕ := (Finset.range (N + 1)).filter (fun t => r < t ∧ ¬ P t)
  have hU : U.Nonempty := by
    refine ⟨N, ?_⟩
    simp only [U, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hrN, hPN⟩
  let b := U.min' hU
  have hbU : b ∈ U := Finset.min'_mem U hU
  have hrLt : r < b := (Finset.mem_filter.mp hbU).2.1
  have hbN : b ≤ N := by
    have hNmem : N ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hrN, hPN⟩
    exact Finset.min'_le U N hNmem
  have hbAbsent : ¬ P b := (Finset.mem_filter.mp hbU).2.2
  have hmin : ∀ t, r < t → t < N + 1 → ¬ P t → b ≤ t := by
    intro t hrt ht hnot
    exact Finset.min'_le U t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hrt, hnot⟩)

  let lo := a + 1
  let len := b - lo
  have hloN : lo < N := by omega
  let start : Fin N := base + rank lo
  have hlole : lo ≤ b := by omega
  have hlenPos : 0 < len := by dsimp [len, lo]; omega
  have hlenN : len < N := by dsimp [len, lo]; omega
  have hinterval : ∀ t ∈ Finset.Ico lo b, P t := by
    intro t ht
    have htl := (Finset.mem_Ico.mp ht).1
    have htu := (Finset.mem_Ico.mp ht).2
    by_contra hnot
    by_cases htr : t ≤ r
    · have htRange : t < r + 1 := by omega
      have hta := hmax t htRange hnot
      omega
    · have htr' : r < t := by omega
      have htRange : t < N + 1 := by omega
      have hbt := hmin t htr' htRange hnot
      omega

  have hlenCard : len ≤ B.card := by
    have hmaps : Set.MapsTo (fun t : ℕ => base + rank t)
        (Finset.Ico lo b : Set ℕ) (B : Set (Fin N)) := by
      intro t ht
      change t ∈ Finset.Ico lo b at ht
      exact hinterval t ht
    have hinj : Set.InjOn (fun t : ℕ => base + rank t) (Finset.Ico lo b : Set ℕ) := by
      intro x hx y hy heq
      have hcast : rank x = rank y := add_left_cancel heq
      have hxN : x < N := by
        change x ∈ Finset.Ico lo b at hx
        have : x < b := (Finset.mem_Ico.mp hx).2
        omega
      have hyN : y < N := by
        change y ∈ Finset.Ico lo b at hy
        have : y < b := (Finset.mem_Ico.mp hy).2
        omega
      have hval := congrArg Fin.val hcast
      rw [hrank x hxN, hrank y hyN] at hval
      exact hval
    have hcard := Finset.card_le_card_of_injOn (fun t : ℕ => base + rank t)
      hmaps hinj
    simpa [len, lo, Nat.card_Ico] using hcard

  have hcoord (j : Fin N) : base + rank (j-base).val = j := by
    rw [hrank _ (j-base).isLt]
    have hcast : (⟨(j-base).val, (j-base).isLt⟩ : Fin N) = j-base := Fin.ext rfl
    rw [hcast]
    abel

  have hiIndex : (i-start).val < len := by
    have hq : r - lo < N := by omega
    have hiEq : i = start + rank (r-lo) := by
      have hcoordi : base + rank r = i := by simpa [r] using (hcoord i)
      calc
        i = base + rank r := hcoordi.symm
        _ = base + rank (lo + (r-lo)) := by congr 2; omega
        _ = base + (rank lo + rank (r-lo)) := by rw [hrank_add]
        _ = start + rank (r-lo) := by rw [show start = base + rank lo from rfl]; abel
    have hdiff : i-start = rank (r-lo) := by
      calc
        i-start = (start + rank (r-lo))-start := by rw [hiEq]
        _ = rank (r-lo) := by abel
    rw [hdiff, hrank _ hq]
    dsimp [len]
    omega

  have hcontains : ∀ j : Fin N, (j-start).val < len → j ∈ B := by
    intro j hj
    let t := (j-start).val
    have ht : t < len := hj
    have htn : t < N := by omega
    have hstartcoord : start + rank t = j := by
      have hcast : rank t = j-start := by
        dsimp [t]
        exact hrank _ (j-start).isLt
      calc
        start + rank t = start + (j-start) := by rw [hcast]
        _ = j := by abel
    have hbound : lo + t < b := by
      dsimp [len] at ht
      omega
    have hmem := hinterval (lo+t) (Finset.mem_Ico.mpr ⟨by omega, hbound⟩)
    have hcoord' : base + rank (lo+t) = j := by
      calc
        base + rank (lo+t) = base + (rank lo + rank t) := by rw [hrank_add]
        _ = start + rank t := by dsimp [start]; abel
        _ = j := hstartcoord
    dsimp [P] at hmem
    rw [hcoord'] at hmem
    exact hmem

  have hleft : start - 1 ∉ B := by
    intro hmem
    change (base + rank lo) - 1 ∈ B at hmem
    have hlo' : rank lo = rank a + 1 := by
      change rank (a+1) = _
      rw [hrank_add]
      have h1N : 1 < N := by omega
      have hcast1 : rank 1 = (1 : Fin N) := by
        apply Fin.ext
        simp [rank, Nat.mod_eq_of_lt h1N]
      rw [hcast1]
    rw [hlo'] at hmem
    have hrew : (base + (rank a + 1)) - 1 = base + rank a := by abel
    rw [hrew] at hmem
    have : P a := by
      exact hmem
    exact (Finset.mem_filter.mp haL).2 this

  have hright : start + (len : Fin N) ∉ B := by
    intro hmem
    change (base + rank lo) + rank len ∈ B at hmem
    have hlenEq : lo + len = b := by dsimp [len]; omega
    rw [add_assoc, ← hrank_add lo len, hlenEq] at hmem
    have : P b := by
      exact hmem
    exact hbAbsent this

  refine ⟨start, len, hlenPos, hlenCard, hlenN, hiIndex, hcontains, hleft, hright⟩

end SnarkBounds
