module

public import SnarkBounds.CC5TransferTables
public import SnarkBounds.CC5PackedData

@[expose] public section


set_option maxRecDepth 100000

namespace SnarkBounds

/-!
# Links between the packed CC5 tables and their sources

Each packed table of `SnarkBounds.CC5PackedData` is checked against the array
it was generated from. The 4096-entry arrays are split into sixteen
256-entry parts, so every kernel check touches one part only. Pointwise
facts are obtained from the part checks through the generic append lemmas
below.
-/

theorem rangeAll_spec (p : Nat → Bool) (a k : Nat) (h : rangeAll p a k = true) :
    ∀ i, a ≤ i → i < a + k → p i = true := by
  induction k generalizing a with
  | zero => intro i h1 h2; omega
  | succ k ih =>
    simp only [rangeAll, Bool.and_eq_true] at h
    intro i h1 h2
    by_cases hi : i = a
    · subst hi; exact h.1
    · exact ih (a + 1) h.2 i (by omega) (by omega)

theorem getD_app_left {α : Type} (A B : Array α) (d : α) (i : Nat) (hi : i < A.size) :
    (A ++ B).getD i d = A.getD i d := by
  unfold Array.getD
  rw [dite_eq_left hi, dite_eq_left (by simp only [Array.size_append]; omega)]
  exact Array.getElem_append_left hi

theorem getD_app_right {α : Type} (A B : Array α) (d : α) (i : Nat) (hi : A.size ≤ i) :
    (A ++ B).getD i d = B.getD (i - A.size) d := by
  unfold Array.getD
  by_cases h : i - A.size < B.size
  · rw [dite_eq_left (by simp only [Array.size_append]; omega), dite_eq_left h]
    exact Array.getElem_append_right hi
  · rw [dite_eq_right (by simp only [Array.size_append]; omega), dite_eq_right h]

theorem certTransferPotentialPart00_size : certTransferPotentialPart00.size = 256 := by rfl
theorem certTransferPotentialPart01_size : certTransferPotentialPart01.size = 256 := by rfl
theorem certTransferPotentialPart02_size : certTransferPotentialPart02.size = 256 := by rfl
theorem certTransferPotentialPart03_size : certTransferPotentialPart03.size = 256 := by rfl
theorem certTransferPotentialPart04_size : certTransferPotentialPart04.size = 256 := by rfl
theorem certTransferPotentialPart05_size : certTransferPotentialPart05.size = 256 := by rfl
theorem certTransferPotentialPart06_size : certTransferPotentialPart06.size = 256 := by rfl
theorem certTransferPotentialPart07_size : certTransferPotentialPart07.size = 256 := by rfl
theorem certTransferPotentialPart08_size : certTransferPotentialPart08.size = 256 := by rfl
theorem certTransferPotentialPart09_size : certTransferPotentialPart09.size = 256 := by rfl
theorem certTransferPotentialPart10_size : certTransferPotentialPart10.size = 256 := by rfl
theorem certTransferPotentialPart11_size : certTransferPotentialPart11.size = 256 := by rfl
theorem certTransferPotentialPart12_size : certTransferPotentialPart12.size = 256 := by rfl
theorem certTransferPotentialPart13_size : certTransferPotentialPart13.size = 256 := by rfl
theorem certTransferPotentialPart14_size : certTransferPotentialPart14.size = 256 := by rfl
theorem certTransferPotentialPart15_size : certTransferPotentialPart15.size = 256 := by rfl

/-! ## Chunked checks: one declaration per 256-entry part -/

theorem link_cost_00 :
    rangeAll (fun j => decide ((certProfileCostDataPart00.getD j 0).toNat =
      costP (0 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_00 :
    rangeAll (fun j => decide (certTransferPotentialPart00.getD j 0 =
      -((negPotP (0 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_01 :
    rangeAll (fun j => decide ((certProfileCostDataPart01.getD j 0).toNat =
      costP (256 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_01 :
    rangeAll (fun j => decide (certTransferPotentialPart01.getD j 0 =
      -((negPotP (256 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_02 :
    rangeAll (fun j => decide ((certProfileCostDataPart02.getD j 0).toNat =
      costP (512 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_02 :
    rangeAll (fun j => decide (certTransferPotentialPart02.getD j 0 =
      -((negPotP (512 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_03 :
    rangeAll (fun j => decide ((certProfileCostDataPart03.getD j 0).toNat =
      costP (768 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_03 :
    rangeAll (fun j => decide (certTransferPotentialPart03.getD j 0 =
      -((negPotP (768 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_04 :
    rangeAll (fun j => decide ((certProfileCostDataPart04.getD j 0).toNat =
      costP (1024 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_04 :
    rangeAll (fun j => decide (certTransferPotentialPart04.getD j 0 =
      -((negPotP (1024 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_05 :
    rangeAll (fun j => decide ((certProfileCostDataPart05.getD j 0).toNat =
      costP (1280 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_05 :
    rangeAll (fun j => decide (certTransferPotentialPart05.getD j 0 =
      -((negPotP (1280 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_06 :
    rangeAll (fun j => decide ((certProfileCostDataPart06.getD j 0).toNat =
      costP (1536 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_06 :
    rangeAll (fun j => decide (certTransferPotentialPart06.getD j 0 =
      -((negPotP (1536 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_07 :
    rangeAll (fun j => decide ((certProfileCostDataPart07.getD j 0).toNat =
      costP (1792 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_07 :
    rangeAll (fun j => decide (certTransferPotentialPart07.getD j 0 =
      -((negPotP (1792 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_08 :
    rangeAll (fun j => decide ((certProfileCostDataPart08.getD j 0).toNat =
      costP (2048 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_08 :
    rangeAll (fun j => decide (certTransferPotentialPart08.getD j 0 =
      -((negPotP (2048 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_09 :
    rangeAll (fun j => decide ((certProfileCostDataPart09.getD j 0).toNat =
      costP (2304 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_09 :
    rangeAll (fun j => decide (certTransferPotentialPart09.getD j 0 =
      -((negPotP (2304 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_10 :
    rangeAll (fun j => decide ((certProfileCostDataPart10.getD j 0).toNat =
      costP (2560 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_10 :
    rangeAll (fun j => decide (certTransferPotentialPart10.getD j 0 =
      -((negPotP (2560 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_11 :
    rangeAll (fun j => decide ((certProfileCostDataPart11.getD j 0).toNat =
      costP (2816 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_11 :
    rangeAll (fun j => decide (certTransferPotentialPart11.getD j 0 =
      -((negPotP (2816 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_12 :
    rangeAll (fun j => decide ((certProfileCostDataPart12.getD j 0).toNat =
      costP (3072 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_12 :
    rangeAll (fun j => decide (certTransferPotentialPart12.getD j 0 =
      -((negPotP (3072 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_13 :
    rangeAll (fun j => decide ((certProfileCostDataPart13.getD j 0).toNat =
      costP (3328 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_13 :
    rangeAll (fun j => decide (certTransferPotentialPart13.getD j 0 =
      -((negPotP (3328 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_14 :
    rangeAll (fun j => decide ((certProfileCostDataPart14.getD j 0).toNat =
      costP (3584 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_14 :
    rangeAll (fun j => decide (certTransferPotentialPart14.getD j 0 =
      -((negPotP (3584 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

theorem link_cost_15 :
    rangeAll (fun j => decide ((certProfileCostDataPart15.getD j 0).toNat =
      costP (3840 + j))) 0 256 = true := by
  decide +kernel

theorem link_pot_15 :
    rangeAll (fun j => decide (certTransferPotentialPart15.getD j 0 =
      -((negPotP (3840 + j) : Nat) : Int))) 0 256 = true := by
  decide +kernel

/-! ## Part lookup: the arrays are the concatenation of their parts -/

theorem costParts_00 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (0 + j) 0 = certProfileCostDataPart00.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left]
  rw [Nat.zero_add]

theorem costParts_01 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (256 + j) 0 = certProfileCostDataPart01.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size]

theorem costParts_02 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (512 + j) 0 = certProfileCostDataPart02.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size]

theorem costParts_03 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (768 + j) 0 = certProfileCostDataPart03.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size]

theorem costParts_04 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (1024 + j) 0 = certProfileCostDataPart04.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size]

theorem costParts_05 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (1280 + j) 0 = certProfileCostDataPart05.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size]

theorem costParts_06 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (1536 + j) 0 = certProfileCostDataPart06.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size]

theorem costParts_07 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (1792 + j) 0 = certProfileCostDataPart07.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size]

theorem costParts_08 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (2048 + j) 0 = certProfileCostDataPart08.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size]

theorem costParts_09 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (2304 + j) 0 = certProfileCostDataPart09.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size]

theorem costParts_10 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (2560 + j) 0 = certProfileCostDataPart10.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size]

theorem costParts_11 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (2816 + j) 0 = certProfileCostDataPart11.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size]

theorem costParts_12 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (3072 + j) 0 = certProfileCostDataPart12.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size]

theorem costParts_13 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (3328 + j) 0 = certProfileCostDataPart13.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size]

theorem costParts_14 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (3584 + j) 0 = certProfileCostDataPart14.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size]

theorem costParts_15 (j : Nat) (hj : j < 256) :
    certProfileCostData.getD (3840 + j) 0 = certProfileCostDataPart15.getD j 0 := by
  unfold certProfileCostData
  simp (disch := (simp only [Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]; omega)) only [getD_app_right]
  simp [certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size]

theorem potParts_00 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (0 + j) 0 = certTransferPotentialPart00.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left]
  rw [Nat.zero_add]

theorem potParts_01 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (256 + j) 0 = certTransferPotentialPart01.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size]

theorem potParts_02 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (512 + j) 0 = certTransferPotentialPart02.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size]

theorem potParts_03 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (768 + j) 0 = certTransferPotentialPart03.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size]

theorem potParts_04 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (1024 + j) 0 = certTransferPotentialPart04.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size]

theorem potParts_05 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (1280 + j) 0 = certTransferPotentialPart05.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size]

theorem potParts_06 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (1536 + j) 0 = certTransferPotentialPart06.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size]

theorem potParts_07 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (1792 + j) 0 = certTransferPotentialPart07.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size]

theorem potParts_08 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (2048 + j) 0 = certTransferPotentialPart08.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size]

theorem potParts_09 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (2304 + j) 0 = certTransferPotentialPart09.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size]

theorem potParts_10 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (2560 + j) 0 = certTransferPotentialPart10.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size]

theorem potParts_11 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (2816 + j) 0 = certTransferPotentialPart11.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size]

theorem potParts_12 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (3072 + j) 0 = certTransferPotentialPart12.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size]

theorem potParts_13 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (3328 + j) 0 = certTransferPotentialPart13.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size]

theorem potParts_14 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (3584 + j) 0 = certTransferPotentialPart14.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_left, getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size]

theorem potParts_15 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (3840 + j) 0 = certTransferPotentialPart15.getD j 0 := by
  unfold certTransferPotential
  simp (disch := (simp only [Array.size_append, certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]; omega)) only [getD_app_right]
  simp [certTransferPotentialPart00_size, certTransferPotentialPart01_size, certTransferPotentialPart02_size, certTransferPotentialPart03_size, certTransferPotentialPart04_size, certTransferPotentialPart05_size, certTransferPotentialPart06_size, certTransferPotentialPart07_size, certTransferPotentialPart08_size, certTransferPotentialPart09_size, certTransferPotentialPart10_size, certTransferPotentialPart11_size, certTransferPotentialPart12_size, certTransferPotentialPart13_size, certTransferPotentialPart14_size]

theorem costP_link_00 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (0 + j) 0).toNat = costP (0 + j) := by
  rw [costParts_00 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_00 j (Nat.zero_le _) (by omega))

theorem negPotP_link_00 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (0 + j) 0 = -((negPotP (0 + j) : Nat) : Int) := by
  rw [potParts_00 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_00 j (Nat.zero_le _) (by omega))

theorem costP_link_01 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (256 + j) 0).toNat = costP (256 + j) := by
  rw [costParts_01 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_01 j (Nat.zero_le _) (by omega))

theorem negPotP_link_01 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (256 + j) 0 = -((negPotP (256 + j) : Nat) : Int) := by
  rw [potParts_01 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_01 j (Nat.zero_le _) (by omega))

theorem costP_link_02 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (512 + j) 0).toNat = costP (512 + j) := by
  rw [costParts_02 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_02 j (Nat.zero_le _) (by omega))

theorem negPotP_link_02 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (512 + j) 0 = -((negPotP (512 + j) : Nat) : Int) := by
  rw [potParts_02 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_02 j (Nat.zero_le _) (by omega))

theorem costP_link_03 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (768 + j) 0).toNat = costP (768 + j) := by
  rw [costParts_03 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_03 j (Nat.zero_le _) (by omega))

theorem negPotP_link_03 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (768 + j) 0 = -((negPotP (768 + j) : Nat) : Int) := by
  rw [potParts_03 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_03 j (Nat.zero_le _) (by omega))

theorem costP_link_04 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (1024 + j) 0).toNat = costP (1024 + j) := by
  rw [costParts_04 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_04 j (Nat.zero_le _) (by omega))

theorem negPotP_link_04 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (1024 + j) 0 = -((negPotP (1024 + j) : Nat) : Int) := by
  rw [potParts_04 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_04 j (Nat.zero_le _) (by omega))

theorem costP_link_05 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (1280 + j) 0).toNat = costP (1280 + j) := by
  rw [costParts_05 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_05 j (Nat.zero_le _) (by omega))

theorem negPotP_link_05 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (1280 + j) 0 = -((negPotP (1280 + j) : Nat) : Int) := by
  rw [potParts_05 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_05 j (Nat.zero_le _) (by omega))

theorem costP_link_06 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (1536 + j) 0).toNat = costP (1536 + j) := by
  rw [costParts_06 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_06 j (Nat.zero_le _) (by omega))

theorem negPotP_link_06 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (1536 + j) 0 = -((negPotP (1536 + j) : Nat) : Int) := by
  rw [potParts_06 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_06 j (Nat.zero_le _) (by omega))

theorem costP_link_07 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (1792 + j) 0).toNat = costP (1792 + j) := by
  rw [costParts_07 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_07 j (Nat.zero_le _) (by omega))

theorem negPotP_link_07 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (1792 + j) 0 = -((negPotP (1792 + j) : Nat) : Int) := by
  rw [potParts_07 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_07 j (Nat.zero_le _) (by omega))

theorem costP_link_08 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (2048 + j) 0).toNat = costP (2048 + j) := by
  rw [costParts_08 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_08 j (Nat.zero_le _) (by omega))

theorem negPotP_link_08 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (2048 + j) 0 = -((negPotP (2048 + j) : Nat) : Int) := by
  rw [potParts_08 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_08 j (Nat.zero_le _) (by omega))

theorem costP_link_09 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (2304 + j) 0).toNat = costP (2304 + j) := by
  rw [costParts_09 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_09 j (Nat.zero_le _) (by omega))

theorem negPotP_link_09 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (2304 + j) 0 = -((negPotP (2304 + j) : Nat) : Int) := by
  rw [potParts_09 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_09 j (Nat.zero_le _) (by omega))

theorem costP_link_10 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (2560 + j) 0).toNat = costP (2560 + j) := by
  rw [costParts_10 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_10 j (Nat.zero_le _) (by omega))

theorem negPotP_link_10 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (2560 + j) 0 = -((negPotP (2560 + j) : Nat) : Int) := by
  rw [potParts_10 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_10 j (Nat.zero_le _) (by omega))

theorem costP_link_11 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (2816 + j) 0).toNat = costP (2816 + j) := by
  rw [costParts_11 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_11 j (Nat.zero_le _) (by omega))

theorem negPotP_link_11 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (2816 + j) 0 = -((negPotP (2816 + j) : Nat) : Int) := by
  rw [potParts_11 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_11 j (Nat.zero_le _) (by omega))

theorem costP_link_12 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (3072 + j) 0).toNat = costP (3072 + j) := by
  rw [costParts_12 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_12 j (Nat.zero_le _) (by omega))

theorem negPotP_link_12 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (3072 + j) 0 = -((negPotP (3072 + j) : Nat) : Int) := by
  rw [potParts_12 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_12 j (Nat.zero_le _) (by omega))

theorem costP_link_13 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (3328 + j) 0).toNat = costP (3328 + j) := by
  rw [costParts_13 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_13 j (Nat.zero_le _) (by omega))

theorem negPotP_link_13 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (3328 + j) 0 = -((negPotP (3328 + j) : Nat) : Int) := by
  rw [potParts_13 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_13 j (Nat.zero_le _) (by omega))

theorem costP_link_14 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (3584 + j) 0).toNat = costP (3584 + j) := by
  rw [costParts_14 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_14 j (Nat.zero_le _) (by omega))

theorem negPotP_link_14 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (3584 + j) 0 = -((negPotP (3584 + j) : Nat) : Int) := by
  rw [potParts_14 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_14 j (Nat.zero_le _) (by omega))

theorem costP_link_15 (j : Nat) (hj : j < 256) :
    (certProfileCostData.getD (3840 + j) 0).toNat = costP (3840 + j) := by
  rw [costParts_15 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_cost_15 j (Nat.zero_le _) (by omega))

theorem negPotP_link_15 (j : Nat) (hj : j < 256) :
    certTransferPotential.getD (3840 + j) 0 = -((negPotP (3840 + j) : Nat) : Int) := by
  rw [potParts_15 j hj]
  exact of_decide_eq_true (rangeAll_spec _ 0 256 link_pot_15 j (Nat.zero_le _) (by omega))

theorem costP_link (s : Nat) (hs : s < 4096) : (certProfileCostData.getD s 0).toNat = costP s := by
  have hj : s % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hg : s / 256 = 0 ∨ s / 256 = 1 ∨ s / 256 = 2 ∨ s / 256 = 3 ∨ s / 256 = 4 ∨ s / 256 = 5 ∨
      s / 256 = 6 ∨ s / 256 = 7 ∨ s / 256 = 8 ∨ s / 256 = 9 ∨ s / 256 = 10 ∨ s / 256 = 11 ∨
      s / 256 = 12 ∨ s / 256 = 13 ∨ s / 256 = 14 ∨ s / 256 = 15 := by omega
  have e : ∀ g, s / 256 = g → 256 * g + s % 256 = s := fun g hg => by omega
  rcases hg with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 0 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_00 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 1 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_01 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 2 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_02 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 3 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_03 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 4 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_04 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 5 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_05 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 6 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_06 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 7 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_07 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 8 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_08 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 9 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_09 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 10 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_10 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 11 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_11 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 12 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_12 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 13 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_13 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 14 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_14 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 15 + j := ⟨s % 256, hj, by omega⟩
    exact costP_link_15 j hj'

theorem negPotP_link (s : Nat) (hs : s < 4096) : certTransferPotential.getD s 0 = -((negPotP s : Nat) : Int) := by
  have hj : s % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hg : s / 256 = 0 ∨ s / 256 = 1 ∨ s / 256 = 2 ∨ s / 256 = 3 ∨ s / 256 = 4 ∨ s / 256 = 5 ∨
      s / 256 = 6 ∨ s / 256 = 7 ∨ s / 256 = 8 ∨ s / 256 = 9 ∨ s / 256 = 10 ∨ s / 256 = 11 ∨
      s / 256 = 12 ∨ s / 256 = 13 ∨ s / 256 = 14 ∨ s / 256 = 15 := by omega
  have e : ∀ g, s / 256 = g → 256 * g + s % 256 = s := fun g hg => by omega
  rcases hg with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 0 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_00 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 1 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_01 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 2 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_02 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 3 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_03 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 4 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_04 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 5 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_05 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 6 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_06 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 7 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_07 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 8 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_08 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 9 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_09 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 10 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_10 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 11 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_11 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 12 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_12 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 13 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_13 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 14 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_14 j hj'
  · obtain ⟨j, hj', rfl⟩ : ∃ j, j < 256 ∧ s = 256 * 15 + j := ⟨s % 256, hj, by omega⟩
    exact negPotP_link_15 j hj'

/-! ## Remaining small tables -/

theorem packAt_lt (w P i : Nat) : packAt w P i < 2 ^ w :=
  Nat.mod_lt _ (by positivity)

theorem oiP_lt (m : Nat) : oiP m < 16 := by
  have h := packAt_lt 4 POI m
  simpa [oiP] using h

theorem inP_lt (a b : Nat) : inP a b < 16 := by
  have h := packAt_lt 4 PIN (32 * a + b)
  simpa [inP] using h

theorem outP_lt (a b : Nat) : outP a b < 16 := by
  have h := packAt_lt 4 POUT (32 * a + b)
  simpa [outP] using h

theorem stIdxP_lt (m0 m1 m2 : Nat) : stIdxP m0 m1 m2 < 4096 := by
  have h0 := oiP_lt m0
  have h1 := oiP_lt m1
  have h2 := oiP_lt m2
  unfold stIdxP
  omega

theorem link_edge :
    rangeAll (fun i => decide ((certMatchingEdgeBits.getD i 0).toNat = rowEn i)) 0 146
      = true := by
  decide +kernel

theorem link_mask :
    rangeAll (fun i => decide ((certMatchingMasks.getD i 0).toNat = rowMn i)) 0 146
      = true := by
  decide +kernel

theorem link_oi :
    rangeAll (fun m => decide ((oddMaskIndex (UInt32.ofNat m)).toNat = oiP m)) 0 32
      = true := by
  decide +kernel

theorem link_lanes :
    rangeAll (fun a => rangeAll (fun b =>
      decide ((inputLane4 (UInt32.ofNat a) (UInt32.ofNat b)).toNat = inP a b &&
        (outputLane4 (UInt32.ofNat a) (UInt32.ofNat b)).toNat = outP a b)) 0 32) 0 32
      = true := by
  decide +kernel

theorem link_conn :
    rangeAll (fun s => decide (connectorCost (UInt32.ofNat s) = connP s)) 0 4096 = true := by
  decide +kernel

theorem link_popTable :
    rangeAll (fun y => decide (packAt 4 PT y = popcountFuel 8 y)) 0 256 = true := by
  decide +kernel

/-! ## Popcount transfer -/

theorem pc8_eq (n : Nat) : popcountFuel 8 n = packAt 4 PT (n % 256) := by
  have h := of_decide_eq_true (rangeAll_spec _ 0 256 link_popTable (n % 256)
    (Nat.zero_le _) (by omega))
  rw [popcountFuel_eight_mod, h]

theorem popcountFuel_block40 (x : Nat) :
    popcountFuel 40 x = popcountFuel 8 x + popcountFuel 8 (x / 256) +
      popcountFuel 8 (x / 65536) + popcountFuel 8 (x / 16777216) +
      popcountFuel 8 (x / 4294967296) := by
  have e1 := popcountFuel_add 8 32 x
  have e2 := popcountFuel_add 8 24 (x / 2 ^ 8)
  have e3 := popcountFuel_add 8 16 (x / 2 ^ 8 / 2 ^ 8)
  have e4 := popcountFuel_add 8 8 (x / 2 ^ 8 / 2 ^ 8 / 2 ^ 8)
  norm_num [Nat.div_div_eq_div_mul] at e1 e2 e3 e4 ⊢
  omega

theorem popP_eq_fuel40 (x : Nat) : popP x = popcountFuel 40 x := by
  rw [popcountFuel_block40, popP, pc8_eq, pc8_eq, pc8_eq, pc8_eq, pc8_eq]

theorem popcount64_eq_popP (w : UInt64) (h : w.toNat < 2 ^ 40) :
    popcount64 w = popP w.toNat := by
  unfold popcount64
  rw [popP_eq_fuel40]
  have h64 : (64 : Nat) = 40 + 24 := rfl
  rw [h64, popcountFuel_add, Nat.div_eq_of_lt h, popcountFuel_zero_right, Nat.add_zero]

/-! ## Pointwise facts read off the checks -/

theorem link_edge_lt :
    rangeAll (fun i => decide (rowEn i < 2 ^ 35)) 0 146 = true := by
  decide +kernel

theorem link_mask_lt :
    rangeAll (fun i => decide (rowMn i < 32)) 0 146 = true := by
  decide +kernel

theorem rowEn_lt35 (i : Nat) (h : i < 146) : rowEn i < 2 ^ 35 :=
  of_decide_eq_true (rangeAll_spec _ 0 146 link_edge_lt i (Nat.zero_le _) h)

theorem rowMn_lt32 (i : Nat) (h : i < 146) : rowMn i < 32 :=
  of_decide_eq_true (rangeAll_spec _ 0 146 link_mask_lt i (Nat.zero_le _) h)

theorem ofNat_toNat64 (a : Nat) (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem rowEn_lt64 (i : Nat) : rowEn i < 2 ^ 64 := packAt_lt 64 PE i

theorem edge_link (i : Nat) (h : i < 146) :
    certMatchingEdgeBits.getD i 0 = UInt64.ofNat (rowEn i) := by
  have e := of_decide_eq_true (rangeAll_spec _ 0 146 link_edge i (Nat.zero_le _) h)
  apply UInt64.toNat_inj.mp
  rw [e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (rowEn_lt64 i)]

theorem mask_link (i : Nat) (h : i < 146) :
    certMatchingMasks.getD i 0 = UInt32.ofNat (rowMn i) := by
  have e := of_decide_eq_true (rangeAll_spec _ 0 146 link_mask i (Nat.zero_le _) h)
  have hlt : rowMn i < 2 ^ 32 := Nat.lt_trans (rowMn_lt32 i h) (by norm_num)
  apply UInt32.toNat_inj.mp
  rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]

theorem oi_link (m : Nat) (h : m < 32) :
    (oddMaskIndex (UInt32.ofNat m)).toNat = oiP m :=
  of_decide_eq_true (rangeAll_spec _ 0 32 link_oi m (Nat.zero_le _) h)

theorem lanes_link (a b : Nat) (ha : a < 32) (hb : b < 32) :
    (inputLane4 (UInt32.ofNat a) (UInt32.ofNat b)).toNat = inP a b ∧
      (outputLane4 (UInt32.ofNat a) (UInt32.ofNat b)).toNat = outP a b := by
  have h := rangeAll_spec _ 0 32 link_lanes a (Nat.zero_le _) ha
  have h2 := rangeAll_spec _ 0 32 h b (Nat.zero_le _) hb
  simpa using of_decide_eq_true h2

theorem conn_link (s : Nat) (h : s < 4096) :
    connectorCost (UInt32.ofNat s) = connP s :=
  of_decide_eq_true (rangeAll_spec _ 0 4096 link_conn s (Nat.zero_le _) h)

theorem poolP_lt (w i : Nat) : poolP w i < 32 := by
  have h := packAt_lt 5 PPOOL (8 * w + i)
  have h32 : (2 : Nat) ^ 5 = 32 := by norm_num
  unfold poolP
  rw [← h32]
  exact h

theorem uint64_ofNat_toNat (x : UInt64) (n : Nat) (h : x.toNat = n) (hn : n < 2 ^ 64) :
    x = UInt64.ofNat n :=
  UInt64.toNat_inj.mp (by rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn])

theorem uint32_ofNat_toNat (x : UInt32) (n : Nat) (h : x.toNat = n) (hn : n < 2 ^ 32) :
    x = UInt32.ofNat n :=
  UInt32.toNat_inj.mp (by rw [h, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn])

theorem profileStateIndex_ofNat (x y z : Nat) (hx : x < 32) (hy : y < 32) (hz : z < 32) :
    profileStateIndex (UInt32.ofNat x) (UInt32.ofNat y) (UInt32.ofNat z) = stIdxP x y z := by
  unfold profileStateIndex stIdxP
  rw [oi_link x hx, oi_link y hy, oi_link z hz]


end SnarkBounds
