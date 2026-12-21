module

public import SnarkBounds.CC5Dilution

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph

/-! # D5L-01: active-block index arithmetic for the CC5 dilution.

The dilution word is `cc5DilutionWord x y t i =
if i.val < 4 * t * x then .active else .neutral` over
`cc5DilutionColumnCount x y t = 4 * t * x + 2 * t * y`.
The active prefix `{k | k < 4 * t * x}` decomposes into exactly `t * x`
consecutive four-column blocks `4 * b + r` with `b < t * x` and `r < 4`.

Parameterized arithmetic is discharged by `omega`; finite reduction
(`fin_cases`) is used only for the fixed residue type `Fin 4`.
This file never cites the canonical uncovered lower bound or its defect
wrapper. -/

/-- Block index: block `b` and residue `r` give column `4 * b + r`. -/
def cc5ActiveBlockIdx_proved (b r : Nat) : Nat := 4 * b + r

/-- The active prefix fits inside the column count. -/
theorem cc5ActivePrefix_le_columnCount_proved (x y t : Nat) :
    4 * t * x <= cc5DilutionColumnCount x y t := by
  unfold cc5DilutionColumnCount
  omega

/-- Every block column lies in the active prefix. -/
theorem cc5ActiveBlockIdx_lt_prefix_proved (x t b r : Nat)
    (hb : b < t * x) (hr : r < 4) :
    4 * b + r < 4 * t * x := by
  have h4 : 4 * t * x = 4 * (t * x) := by ring
  omega

/-- Block columns lie inside the column count. -/
theorem cc5ActiveBlockIdx_lt_columnCount_proved (x y t b r : Nat)
    (hb : b < t * x) (hr : r < 4) :
    4 * b + r < cc5DilutionColumnCount x y t := by
  have hpre := cc5ActiveBlockIdx_lt_prefix_proved x t b r hb hr
  have hle := cc5ActivePrefix_le_columnCount_proved x y t
  omega

/-- Membership in the active prefix is equivalent to the `.active` word. -/
theorem cc5DilutionWord_active_iff_proved (x y t : Nat)
    (i : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionWord x y t i = .active <-> i.val < 4 * t * x := by
  dsimp [cc5DilutionWord]
  by_cases h : i.val < 4 * t * x
  · simp [h]
  · simp [h]

/-- Each block column carries the `.active` column word. -/
theorem cc5ActiveBlockWord_active_proved (x y t b r : Nat)
    (hb : b < t * x) (hr : r < 4)
    (i : Fin (cc5DilutionColumnCount x y t))
    (hi : i.val = 4 * b + r) :
    cc5DilutionWord x y t i = .active := by
  rw [cc5DilutionWord_active_iff_proved]
  have hlt := cc5ActiveBlockIdx_lt_prefix_proved x t b r hb hr
  omega

/-- Every active-prefix index belongs to some four-column block. -/
theorem cc5ActivePrefix_decomp_exists_proved (x t k : Nat)
    (hk : k < 4 * t * x) :
    Exists (fun b => Exists (fun r => b < t * x /\ r < 4 /\ k = 4 * b + r)) := by
  have h4 : 4 * t * x = 4 * (t * x) := by ring
  refine ⟨k / 4, k % 4, by omega, by omega, by omega⟩

/-- Block indices are injective on residues below four. -/
theorem cc5ActiveBlockIdx_injective_proved (b1 r1 b2 r2 : Nat)
    (hr1 : r1 < 4) (hr2 : r2 < 4)
    (heq : 4 * b1 + r1 = 4 * b2 + r2) :
    b1 = b2 /\ r1 = r2 := by
  omega

/-- Fixed-residue classification by finite reduction. -/
theorem cc5ActiveResidue_cases_proved (r : Fin 4) :
    r.val = 0 \/ r.val = 1 \/ r.val = 2 \/ r.val = 3 := by
  fin_cases r <;> simp

/-- Residue values below four classified by finite reduction. -/
theorem cc5ActiveResidue_nat_cases_proved (r : Nat) (hr : r < 4) :
    r = 0 \/ r = 1 \/ r = 2 \/ r = 3 := by
  omega

/-- Distinct blocks are disjoint. -/
theorem cc5ActiveBlocks_disjoint_proved (b1 b2 r1 r2 : Nat)
    (hr1 : r1 < 4) (hr2 : r2 < 4)
    (hne : b1 ≠ b2)
    (heq : 4 * b1 + r1 = 4 * b2 + r2) :
    False := by
  have hpair := cc5ActiveBlockIdx_injective_proved b1 r1 b2 r2 hr1 hr2 heq
  exact hne hpair.1

/-- The active prefix has `4 * t * x` Nat indices. -/
theorem cc5ActivePrefix_card_proved (x t : Nat) :
    (Finset.range (4 * t * x)).card = 4 * t * x := by
  exact Finset.card_range _

/-- There are exactly `t * x` blocks. -/
theorem cc5ActiveBlockCount_proved (x t : Nat) :
    (Finset.range (t * x)).card = t * x := by
  exact Finset.card_range _

/-- Consecutive blocks tile without gap: successor of a block column. -/
theorem cc5ActiveBlock_succ_proved (b r : Nat) (hr : r < 3) :
    4 * b + r + 1 = 4 * b + (r + 1) := by
  have _ := hr
  omega

/-- Block boundary steps to the next block. -/
theorem cc5ActiveBlock_next_proved (b : Nat) :
    4 * b + 3 + 1 = 4 * (b + 1) + 0 := by
  omega
















end SnarkBounds
