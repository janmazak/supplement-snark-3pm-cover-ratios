module

public import SnarkBounds.CC5DilutionCanonicalFamily
public import SnarkBounds.CC5DilutionChargeCorrespondence
public import SnarkBounds.CC5NeutralColumn
public import Cubic.Matching.External.Edmonds

@[expose] public section


/-! # CC5 dilution: uncovered lower bound for arbitrary neutral count

Proves `dilutionDefect cc5DilutionData x t <= uncovered3Card` for
`cc5DilutionGraph x y t` with arbitrary `y` (circular word `D^(4tx) N^(2ty)`).
Follows `lem:potential` with `k = 2`: each active block contributes `22`
through the existing four-column certificate (`hcharge` from
`d5g02Hcharge_proved`, block units from `d5lFamBlock_compat_units_proved`),
each neutral column contributes `0 <= 2c_N + h(in) - h(out)` through
`cc5NeutralColumn_potential_bound`, and the potential `h` telescopes around
the circle (seam agreement from `d5lAdjSeam_agree_proved`). -/

namespace SnarkBounds

namespace D5LGeneralLower

open Finset SimpleGraph
open D5LGlobalSummation

/-- Column masks of every column: active columns take the block family,
neutral columns take the masks of the three matchings. -/
noncomputable def colMasks (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) : D5LColMasks_proved :=
  if h : c.val < 4 * t * x then
    d5g03Tfam_proved x y t hx ht M0 M1 M2 (c.val / 4)
      (Nat.div_lt_of_lt_mul (by rw [← Nat.mul_assoc]; exact h))
      ⟨c.val % 4, Nat.mod_lt _ (by norm_num)⟩
  else neutralMasks_proved x y t M0 M1 M2 c

/-- Family arguments that agree as numbers give the same family value. -/
theorem tfam_congr {n : Nat} (F : (b : Nat) → b < n → Fin 4 → D5LColMasks_proved)
    {b b' : Nat} (hb : b < n) (hb' : b' < n) {r r' : Fin 4}
    (hbb : b = b') (hrr : r.val = r'.val) : F b hb r = F b' hb' r' := by
  subst hbb
  have : r = r' := Fin.ext hrr
  subst this
  rfl

theorem colMasks_active (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (hc : c.val < 4 * t * x)
    (b : Nat) (hb : b < t * x) (r : Fin 4) (hcb : c.val = 4 * b + r.val) :
    colMasks x y t hx ht M0 M1 M2 c = d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r := by
  unfold colMasks
  rw [dite_eq_left hc]
  exact tfam_congr (d5g03Tfam_proved x y t hx ht M0 M1 M2) _ hb
    (by omega) (by show c.val % 4 = r.val; omega)

theorem colMasks_neutral (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (hc : ¬ c.val < 4 * t * x) :
    colMasks x y t hx ht M0 M1 M2 c = neutralMasks_proved x y t M0 M1 M2 c := by
  unfold colMasks
  rw [dite_eq_right hc]

theorem colMasks_masks (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    (colMasks x y t hx ht M0 M1 M2 c).a0 = d5lAMask_proved x y t M0 c ∧
    (colMasks x y t hx ht M0 M1 M2 c).a1 = d5lAMask_proved x y t M1 c ∧
    (colMasks x y t hx ht M0 M1 M2 c).a2 = d5lAMask_proved x y t M2 c ∧
    (colMasks x y t hx ht M0 M1 M2 c).b0 = d5lBMask_proved x y t M0 c ∧
    (colMasks x y t hx ht M0 M1 M2 c).b1 = d5lBMask_proved x y t M1 c ∧
    (colMasks x y t hx ht M0 M1 M2 c).b2 = d5lBMask_proved x y t M2 c := by
  by_cases hc : c.val < 4 * t * x
  · have hb : c.val / 4 < t * x := Nat.div_lt_of_lt_mul (by rw [← Nat.mul_assoc]; exact hc)
    have hr : c.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hcol : d5lBlockCol_proved x y t (c.val / 4) (c.val % 4) hb hr = c := by
      apply Fin.ext
      rw [d5lBlockCol_val_proved]
      omega
    have hmask := d5g03Hproj_proved x y t hx ht M0 M1 M2 (c.val / 4) hb ⟨c.val % 4, hr⟩
    rw [colMasks_active x y t hx ht M0 M1 M2 c hc (c.val / 4) hb ⟨c.val % 4, hr⟩
      (by show c.val = 4 * (c.val / 4) + c.val % 4; omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hmask.1.trans (by rw [hcol])
    · exact hmask.2.1.trans (by rw [hcol])
    · exact hmask.2.2.1.trans (by rw [hcol])
    · exact hmask.2.2.2.1.trans (by rw [hcol])
    · exact hmask.2.2.2.2.1.trans (by rw [hcol])
    · exact hmask.2.2.2.2.2.trans (by rw [hcol])
  · rw [colMasks_neutral x y t hx ht M0 M1 M2 c hc]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem colMasks_seam (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lColOut_proved (colMasks x y t hx ht M0 M1 M2 c) =
      d5lColIn_proved (colMasks x y t hx ht M0 M1 M2 (cc5DilutionNext x y t c)) := by
  obtain ⟨a0, a1, a2, b0, b1, b2⟩ := colMasks_masks x y t hx ht M0 M1 M2 c
  obtain ⟨a0', a1', a2', b0', b1', b2'⟩ :=
    colMasks_masks x y t hx ht M0 M1 M2 (cc5DilutionNext x y t c)
  exact d5lAdjSeam_agree_proved x y t M0 M1 M2 c _ rfl _ _
    a0 a1 a2 b0 b1 b2 a0' a1' a2' b0' b1' b2'

/-- Residue-free potential sequence on the naturals. -/
noncomputable def potSeq (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (i : Nat) : Int :=
  d5lPotAt_proved (d5lColIn_proved (colMasks x y t hx ht M0 M1 M2
    ⟨i % cc5DilutionColumnCount x y t, Nat.mod_lt _ (NeZero.pos _)⟩))




theorem sum_range_four_blocks (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (4 * n), f i = ∑ b ∈ range n, ∑ r ∈ range 4, f (4 * b + r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 4 by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun b => ∑ r ∈ range 4, f (4 * b + r)) n]

/-- Telescoping over the circular word: the potential terms cancel and the
block and neutral inequalities add up to `22 * tx`. -/
theorem circular_lower_bound_nat (tx ty : ℕ) (cc low : ℕ → ℕ) (g : ℕ → ℤ)
    (hLow : ∀ i, i < 4 * tx → low i ≤ cc i)
    (hBlock : ∀ b, b < tx →
      (44 : ℤ) ≤ 2 * ((∑ r ∈ range 4, low (4 * b + r) : ℕ) : ℤ) + g (4 * b) - g (4 * b + 4))
    (hNeu : ∀ k, k < 2 * ty →
      (0 : ℤ) ≤ 2 * (cc (4 * tx + k) : ℤ) + g (4 * tx + k) - g (4 * tx + k + 1))
    (hgL : g (4 * tx + 2 * ty) = g 0) :
    22 * tx ≤ ∑ i ∈ range (4 * tx + 2 * ty), cc i := by
  rw [Finset.sum_range_add]
  have hact : ∑ i ∈ range (4 * tx), low i ≤ ∑ i ∈ range (4 * tx), cc i :=
    Finset.sum_le_sum fun i hi => hLow i (Finset.mem_range.mp hi)
  rw [sum_range_four_blocks low tx] at hact
  -- potential telescopes
  have hteleB : ∑ b ∈ range tx, (g (4 * b) - g (4 * b + 4)) = g 0 - g (4 * tx) := by
    have h := Finset.sum_range_sub' (fun b => g (4 * b)) tx
    have e : ∀ b, 4 * (b + 1) = 4 * b + 4 := fun b => by omega
    simp only [e] at h
    simpa using h
  have hteleN : ∑ k ∈ range (2 * ty), (g (4 * tx + k) - g (4 * tx + k + 1)) =
      g (4 * tx) - g (4 * tx + 2 * ty) := by
    have h := Finset.sum_range_sub' (fun k => g (4 * tx + k)) (2 * ty)
    have e : ∀ k, 4 * tx + (k + 1) = 4 * tx + k + 1 := fun k => by omega
    simp only [e] at h
    simpa using h
  -- block inequalities summed
  have hsumB : (44 : ℤ) * tx ≤ ∑ b ∈ range tx,
      (2 * ((∑ r ∈ range 4, low (4 * b + r) : ℕ) : ℤ) + g (4 * b) - g (4 * b + 4)) := by
    have := Finset.sum_le_sum fun b (hb : b ∈ range tx) => hBlock b (Finset.mem_range.mp hb)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have hsumN : (0 : ℤ) ≤ ∑ k ∈ range (2 * ty),
      (2 * (cc (4 * tx + k) : ℤ) + g (4 * tx + k) - g (4 * tx + k + 1)) :=
    Finset.sum_nonneg fun k hk => hNeu k (Finset.mem_range.mp hk)
  have hsplitB : ∑ b ∈ range tx,
      (2 * ((∑ r ∈ range 4, low (4 * b + r) : ℕ) : ℤ) + g (4 * b) - g (4 * b + 4)) =
      2 * ((∑ b ∈ range tx, ∑ r ∈ range 4, low (4 * b + r) : ℕ) : ℤ) + (g 0 - g (4 * tx)) := by
    have e1 : ∑ b ∈ range tx,
        (2 * ((∑ r ∈ range 4, low (4 * b + r) : ℕ) : ℤ) + g (4 * b) - g (4 * b + 4)) =
        ∑ b ∈ range tx, (2 * ((∑ r ∈ range 4, low (4 * b + r) : ℕ) : ℤ)) +
          ∑ b ∈ range tx, (g (4 * b) - g (4 * b + 4)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e1, hteleB, ← Finset.mul_sum]
    push_cast
    ring
  have hsplitN : ∑ k ∈ range (2 * ty),
      (2 * (cc (4 * tx + k) : ℤ) + g (4 * tx + k) - g (4 * tx + k + 1)) =
      2 * ((∑ k ∈ range (2 * ty), cc (4 * tx + k) : ℕ) : ℤ) +
        (g (4 * tx) - g (4 * tx + 2 * ty)) := by
    have e1 : ∑ k ∈ range (2 * ty),
        (2 * (cc (4 * tx + k) : ℤ) + g (4 * tx + k) - g (4 * tx + k + 1)) =
        ∑ k ∈ range (2 * ty), (2 * (cc (4 * tx + k) : ℤ)) +
          ∑ k ∈ range (2 * ty), (g (4 * tx + k) - g (4 * tx + k + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, hteleN, ← Finset.mul_sum]
    push_cast
    ring
  have hfin : (22 * tx : ℤ) ≤ ((∑ b ∈ range tx, ∑ r ∈ range 4, low (4 * b + r) : ℕ) : ℤ) +
      ((∑ k ∈ range (2 * ty), cc (4 * tx + k) : ℕ) : ℤ) := by
    linarith [hsumB, hsplitB, hsumN, hsplitN, hgL]
  have hact' : ((∑ b ∈ range tx, ∑ r ∈ range 4, low (4 * b + r) : ℕ) : ℤ) ≤
      ((∑ i ∈ range (4 * tx), cc i : ℕ) : ℤ) := by
    exact_mod_cast hact
  have hz : (22 * tx : ℤ) ≤ ((∑ i ∈ range (4 * tx), cc i +
      ∑ k ∈ range (2 * ty), cc (4 * tx + k) : ℕ) : ℤ) := by
    rw [Nat.cast_add]
    linarith
  exact_mod_cast hz



/-- `potSeq` depends only on the residue of the index. -/
theorem potSeq_congr (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (i j : Nat) (h : i % cc5DilutionColumnCount x y t = j % cc5DilutionColumnCount x y t) :
    potSeq x y t hx ht M0 M1 M2 i = potSeq x y t hx ht M0 M1 M2 j := by
  unfold potSeq
  congr 3
  exact Fin.ext h

theorem potSeq_lt (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (i : Nat) (h : i < cc5DilutionColumnCount x y t) :
    potSeq x y t hx ht M0 M1 M2 i =
      d5lPotAt_proved (d5lColIn_proved (colMasks x y t hx ht M0 M1 M2 ⟨i, h⟩)) := by
  unfold potSeq
  congr 3
  exact Fin.ext (Nat.mod_eq_of_lt h)

end D5LGeneralLower

open Finset SimpleGraph D5LGlobalSummation D5LGeneralLower

/-- The uncovered lower bound for every neutral count `y`. -/
theorem cc5DilutionGraph_uncovered_lower (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) :
    dilutionDefect cc5DilutionData x t ≤ uncovered3Card (cc5DilutionGraph x y t) M0 M1 M2 := by
  have : NeZero (cc5DilutionColumnCount x y t) := ⟨(cc5DilutionColumnCount_pos x y t hx ht).ne'⟩
  have hproj := d5g03Hproj_proved x y t hx ht M0 M1 M2
  have hadm := d5g03Hadm_proved x y t hx ht M0 M1 M2
  have hwFam := d5g03HwFam_proved x y t hx ht M0 M1 M2
  have hexactFam := d5g03HexactFam_proved x y t hx ht M0 M1 M2
  have hcharge := d5g02Hcharge_proved x y t hx ht M0 M1 M2 _ hproj hwFam hexactFam
  have hLeq : cc5DilutionColumnCount x y t = 4 * (t * x) + 2 * (t * y) := by
    unfold cc5DilutionColumnCount
    ring
  let cc : ℕ → ℕ := fun i =>
    if h : i < cc5DilutionColumnCount x y t then
      ((cc5D5LChargedCol_proved x y t ⟨i, h⟩) \ (M0.val ∪ M1.val ∪ M2.val)).card
    else 0
  let low : ℕ → ℕ := fun i =>
    if h : i < cc5DilutionColumnCount x y t then
      d5lColCharge_proved (colMasks x y t hx ht M0 M1 M2 ⟨i, h⟩)
    else 0
  let g : ℕ → ℤ := potSeq x y t hx ht M0 M1 M2
  -- the uncovered count is the sum of the charged column counts
  have hU : uncovered3Card (cc5DilutionGraph x y t) M0 M1 M2 =
      ∑ i ∈ range (4 * (t * x) + 2 * (t * y)), cc i := by
    rw [cc5Dilution_uncovered_eq_sum_charged_proved x y t hx ht M0 M1 M2, ← hLeq,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [cc, dite_eq_left c.isLt]
  -- an active column has lower charge at most its uncovered count
  have hLow : ∀ i, i < 4 * (t * x) → low i ≤ cc i := by
    intro i hi
    have hiL : i < cc5DilutionColumnCount x y t := by rw [hLeq]; omega
    have hc : i < 4 * t * x := by
      rw [show 4 * t * x = 4 * (t * x) by ring]
      exact hi
    have hb : i / 4 < t * x := Nat.div_lt_of_lt_mul hi
    have hr : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hcol : d5lBlockCol_proved x y t (i / 4) (i % 4) hb hr = ⟨i, hiL⟩ :=
      Fin.ext (by rw [d5lBlockCol_val_proved]; show 4 * (i / 4) + i % 4 = i; omega)
    have hmask : colMasks x y t hx ht M0 M1 M2 ⟨i, hiL⟩ =
        d5g03Tfam_proved x y t hx ht M0 M1 M2 (i / 4) hb ⟨i % 4, hr⟩ :=
      colMasks_active x y t hx ht M0 M1 M2 ⟨i, hiL⟩ hc (i / 4) hb ⟨i % 4, hr⟩
        (by simp only; omega)
    have hch : d5lColCharge_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 (i / 4) hb ⟨i % 4, hr⟩) ≤
        ((cc5D5LChargedCol_proved x y t
          (d5lBlockCol_proved x y t (i / 4) (i % 4) hb hr)) \ (M0.val ∪ M1.val ∪ M2.val)).card :=
      hcharge (i / 4) hb ⟨i % 4, hr⟩
    have hch' : d5lColCharge_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 (i / 4) hb ⟨i % 4, hr⟩) ≤
        ((cc5D5LChargedCol_proved x y t ⟨i, hiL⟩) \ (M0.val ∪ M1.val ∪ M2.val)).card := by
      rw [hcol] at hch
      exact hch
    simp only [low, cc, dite_eq_left hiL]
    rw [hmask]
    exact hch'
  -- the lower charge of block `b` is the sum of its four column charges
  have hlowAt : ∀ (b : Nat) (hb : b < t * x) (r : Nat) (hr : r < 4),
      low (4 * b + r) = d5lColCharge_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb ⟨r, hr⟩) := by
    intro b hb r hr
    have hiL : 4 * b + r < cc5DilutionColumnCount x y t := by rw [hLeq]; omega
    have hc : 4 * b + r < 4 * t * x := by
      rw [show 4 * t * x = 4 * (t * x) by ring]
      omega
    simp only [low, dite_eq_left hiL]
    rw [colMasks_active x y t hx ht M0 M1 M2 ⟨4 * b + r, hiL⟩ hc b hb ⟨r, hr⟩ rfl]
  -- potential values at block boundaries
  have hpotIn : ∀ (b : Nat) (hb : b < t * x),
      d5lPotAt_proved (d5lColIn_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb ⟨0, by norm_num⟩))
        = g (4 * b) := by
    intro b hb
    have hiL : 4 * b < cc5DilutionColumnCount x y t := by rw [hLeq]; omega
    have hc : 4 * b < 4 * t * x := by
      rw [show 4 * t * x = 4 * (t * x) by ring]
      omega
    show _ = potSeq x y t hx ht M0 M1 M2 (4 * b)
    rw [potSeq_lt x y t hx ht M0 M1 M2 (4 * b) hiL,
      colMasks_active x y t hx ht M0 M1 M2 ⟨4 * b, hiL⟩ hc b hb ⟨0, by norm_num⟩ rfl]
  have hpotOut : ∀ (b : Nat) (hb : b < t * x),
      d5lPotAt_proved (d5lColOut_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb ⟨3, by norm_num⟩))
        = g (4 * b + 4) := by
    intro b hb
    have hiL : 4 * b + 3 < cc5DilutionColumnCount x y t := by rw [hLeq]; omega
    have hc : 4 * b + 3 < 4 * t * x := by
      rw [show 4 * t * x = 4 * (t * x) by ring]
      omega
    have hmask : colMasks x y t hx ht M0 M1 M2 ⟨4 * b + 3, hiL⟩ =
        d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb ⟨3, by norm_num⟩ :=
      colMasks_active x y t hx ht M0 M1 M2 ⟨4 * b + 3, hiL⟩ hc b hb ⟨3, by norm_num⟩ rfl
    have hseam := colMasks_seam x y t hx ht M0 M1 M2 ⟨4 * b + 3, hiL⟩
    have hnext : cc5DilutionNext x y t ⟨4 * b + 3, hiL⟩ =
        ⟨(4 * b + 4) % cc5DilutionColumnCount x y t, Nat.mod_lt _ (NeZero.pos _)⟩ := by
      apply Fin.ext
      show (4 * b + 3 + 1) % cc5DilutionColumnCount x y t = (4 * b + 4) % cc5DilutionColumnCount x y t
      rfl
    rw [← hmask, hseam, hnext]
    rfl
  -- block inequality
  have hBlock : ∀ b, b < t * x →
      (44 : ℤ) ≤ 2 * ((∑ r ∈ range 4, low (4 * b + r) : ℕ) : ℤ) + g (4 * b) - g (4 * b + 4) := by
    intro b hb
    have hBU := d5lFamBlock_compat_units_proved x y t M0 M1 M2
      (d5g03Tfam_proved x y t hx ht M0 M1 M2) hproj hadm ⟨b, hb⟩
    obtain ⟨_, hu, hlow⟩ := hBU
    have hsum : (∑ r ∈ range 4, low (4 * b + r)) =
        d5lBlockLower_proved (d5lFamBlock_proved x y t (d5g03Tfam_proved x y t hx ht M0 M1 M2) ⟨b, hb⟩) := by
      rw [hlow]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hlowAt b hb 0 (by norm_num), hlowAt b hb 1 (by norm_num), hlowAt b hb 2 (by norm_num),
        hlowAt b hb 3 (by norm_num)]
    unfold d5lBlockUnits_proved at hu
    have hT0 : (d5lFamBlock_proved x y t (d5g03Tfam_proved x y t hx ht M0 M1 M2) ⟨b, hb⟩).T0 =
        d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb ⟨0, by norm_num⟩ := rfl
    have hT3 : (d5lFamBlock_proved x y t (d5g03Tfam_proved x y t hx ht M0 M1 M2) ⟨b, hb⟩).T3 =
        d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb ⟨3, by norm_num⟩ := rfl
    rw [hT0, hT3, ← hsum] at hu
    have hin := hpotIn b hb
    have hout := hpotOut b hb
    rw [← hin, ← hout]
    generalize d5lPotAt_proved (d5lColIn_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb ⟨0, by norm_num⟩)) = pIn at hu ⊢
    generalize d5lPotAt_proved (d5lColOut_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb ⟨3, by norm_num⟩)) = pOut at hu ⊢
    generalize (∑ r ∈ range 4, low (4 * b + r)) = Lw at hu ⊢
    omega
  -- neutral inequality
  have hNeu : ∀ k, k < 2 * (t * y) →
      (0 : ℤ) ≤ 2 * (cc (4 * (t * x) + k) : ℤ) + g (4 * (t * x) + k) - g (4 * (t * x) + k + 1) := by
    intro k hk
    have hiL : 4 * (t * x) + k < cc5DilutionColumnCount x y t := by rw [hLeq]; omega
    have hnot : ¬ (4 * (t * x) + k) < 4 * t * x := by
      rw [show 4 * t * x = 4 * (t * x) by ring]
      omega
    have hk' : cc5DilutionWord x y t ⟨4 * (t * x) + k, hiL⟩ = .neutral := by
      simp [cc5DilutionWord, hnot]
    have hb := cc5NeutralColumn_potential_bound x y t hx ht M0 M1 M2 ⟨4 * (t * x) + k, hiL⟩ hk'
    have hmask := colMasks_neutral x y t hx ht M0 M1 M2 ⟨4 * (t * x) + k, hiL⟩ hnot
    rw [← hmask] at hb
    have hgi := potSeq_lt x y t hx ht M0 M1 M2 (4 * (t * x) + k) hiL
    have hgi1 : g (4 * (t * x) + k + 1) =
        d5lPotAt_proved (d5lColOut_proved (colMasks x y t hx ht M0 M1 M2 ⟨4 * (t * x) + k, hiL⟩)) := by
      rw [colMasks_seam x y t hx ht M0 M1 M2 ⟨4 * (t * x) + k, hiL⟩]
      show potSeq x y t hx ht M0 M1 M2 (4 * (t * x) + k + 1) = _
      rfl
    have hcc : cc (4 * (t * x) + k) =
        ((cc5D5LChargedCol_proved x y t ⟨4 * (t * x) + k, hiL⟩) \ (M0.val ∪ M1.val ∪ M2.val)).card := by
      simp only [cc, dite_eq_left hiL]
    rw [hcc, hgi1]
    have hgi' : g (4 * (t * x) + k) = d5lPotAt_proved (d5lColIn_proved (colMasks x y t hx ht M0 M1 M2 ⟨4 * (t * x) + k, hiL⟩)) := hgi
    rw [hgi']
    exact hb
  -- the circular word closes
  have hgL : g (4 * (t * x) + 2 * (t * y)) = g 0 := by
    show potSeq x y t hx ht M0 M1 M2 _ = potSeq x y t hx ht M0 M1 M2 _
    apply potSeq_congr
    rw [← hLeq]
    simp
  clear_value g low cc
  have key := circular_lower_bound_nat (t * x) (t * y) cc low g hLow hBlock hNeu hgL
  rw [cc5dilutionDefect_eq_22_proved, hU]
  exact key

theorem cc5DilutionGraph_defect_lower (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) :
    covered3Card (cc5DilutionGraph x y t) M1 M2 M3 <=
      dilutionCoverage cc5DilutionData x y t := by
  have hcovered := covered3Card_le_edge_card_sub_of_uncovered3Card_ge
    (cc5DilutionGraph x y t) M1 M2 M3
    (dilutionDefect cc5DilutionData x t)
    (cc5DilutionGraph_uncovered_lower x y t hx ht M1 M2 M3)
  rw [cc5DilutionGraph_edge_card x y t hx ht] at hcovered
  have hsum := dilution_coverage_add_defect cc5DilutionData x y t
  omega

end SnarkBounds
