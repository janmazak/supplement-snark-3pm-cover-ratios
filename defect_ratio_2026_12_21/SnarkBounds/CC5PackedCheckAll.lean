module

public import SnarkBounds.CC5PackedLinks
public import SnarkBounds.CC5PackedInternal00
public import SnarkBounds.CC5PackedInternal01
public import SnarkBounds.CC5PackedInternal02
public import SnarkBounds.CC5PackedInternal03
public import SnarkBounds.CC5PackedInternal04
public import SnarkBounds.CC5PackedInternal05
public import SnarkBounds.CC5PackedInternal06
public import SnarkBounds.CC5PackedInternal07
public import SnarkBounds.CC5PackedInternal08
public import SnarkBounds.CC5PackedInternal09
public import SnarkBounds.CC5PackedInternal10
public import SnarkBounds.CC5PackedInternal11
public import SnarkBounds.CC5PackedInternal12
public import SnarkBounds.CC5PackedInternal13
public import SnarkBounds.CC5PackedInternal14
public import SnarkBounds.CC5PackedInternal15
public import SnarkBounds.CC5PackedInternal16
public import SnarkBounds.CC5PackedInternal17
public import SnarkBounds.CC5PackedInternal18
public import SnarkBounds.CC5PackedInternal19
public import SnarkBounds.CC5PackedInternal20
public import SnarkBounds.CC5PackedInternal21
public import SnarkBounds.CC5PackedInternal22
public import SnarkBounds.CC5PackedInternal23
public import SnarkBounds.CC5PackedInternal24
public import SnarkBounds.CC5PackedInternal25
public import SnarkBounds.CC5PackedInternal26
public import SnarkBounds.CC5PackedInternal27
public import SnarkBounds.CC5PackedInternal28
public import SnarkBounds.CC5PackedInternal29
public import SnarkBounds.CC5PackedInternal30
public import SnarkBounds.CC5PackedInternal31
public import SnarkBounds.CC5PackedInternal32
public import SnarkBounds.CC5PackedInternal33
public import SnarkBounds.CC5PackedInternal34
public import SnarkBounds.CC5PackedInternal35
public import SnarkBounds.CC5PackedInternal36
public import SnarkBounds.CC5PackedInternal37
public import SnarkBounds.CC5PackedInternal38
public import SnarkBounds.CC5PackedInternal39
public import SnarkBounds.CC5PackedInternal40
public import SnarkBounds.CC5PackedInternal41
public import SnarkBounds.CC5PackedInternal42
public import SnarkBounds.CC5PackedInternal43
public import SnarkBounds.CC5PackedInternal44
public import SnarkBounds.CC5PackedInternal45
public import SnarkBounds.CC5PackedInternal46
public import SnarkBounds.CC5PackedInternal47
public import SnarkBounds.CC5PackedInternal48
public import SnarkBounds.CC5PackedColumn0000
public import SnarkBounds.CC5PackedColumn0001
public import SnarkBounds.CC5PackedColumn0002
public import SnarkBounds.CC5PackedColumn0003
public import SnarkBounds.CC5PackedColumn0010
public import SnarkBounds.CC5PackedColumn0011
public import SnarkBounds.CC5PackedColumn0012
public import SnarkBounds.CC5PackedColumn0013
public import SnarkBounds.CC5PackedColumn0100
public import SnarkBounds.CC5PackedColumn0101
public import SnarkBounds.CC5PackedColumn0102
public import SnarkBounds.CC5PackedColumn0103
public import SnarkBounds.CC5PackedColumn0110
public import SnarkBounds.CC5PackedColumn0111
public import SnarkBounds.CC5PackedColumn0112
public import SnarkBounds.CC5PackedColumn0113
public import SnarkBounds.CC5PackedColumn1000
public import SnarkBounds.CC5PackedColumn1001
public import SnarkBounds.CC5PackedColumn1002
public import SnarkBounds.CC5PackedColumn1003
public import SnarkBounds.CC5PackedColumn1010
public import SnarkBounds.CC5PackedColumn1011
public import SnarkBounds.CC5PackedColumn1012
public import SnarkBounds.CC5PackedColumn1013
public import SnarkBounds.CC5PackedColumn1100
public import SnarkBounds.CC5PackedColumn1101
public import SnarkBounds.CC5PackedColumn1102
public import SnarkBounds.CC5PackedColumn1103
public import SnarkBounds.CC5PackedColumn1110
public import SnarkBounds.CC5PackedColumn1111
public import SnarkBounds.CC5PackedColumn1112
public import SnarkBounds.CC5PackedColumn1113

@[expose] public section


namespace SnarkBounds

/-!
# All packed CC5 checks

Assembles the chunk results of `CC5PackedInternal*` and `CC5PackedColumn*`
into statements over every index. Each chunk is a separate kernel check
(bounded memory); this module only combines them.
-/

/-- Splitting a range check into two adjacent ranges. -/
theorem rangeAll_split (p : Nat → Bool) (a k1 k2 : Nat) :
    rangeAll p a (k1 + k2) = (rangeAll p a k1 && rangeAll p (a + k1) k2) := by
  induction k1 generalizing a with
  | zero => simp [rangeAll]
  | succ k1 ih =>
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    simp only [rangeAll, ih, Bool.and_assoc]
    rw [show a + (k1 + 1) = a + 1 + k1 by omega]

/-- Every first index of the row triples lies in some chunk. -/
theorem internal_row (i0 : Nat) (h0 : i0 < 146) :
    rangeAll (fun i1 => rangeAll (fun i2 => internalOK i0 i1 i2) 0 146) 0 146 = true := by
  have hc : i0 / 3 = 0 ∨ i0 / 3 = 1 ∨ i0 / 3 = 2 ∨ i0 / 3 = 3 ∨ i0 / 3 = 4 ∨ i0 / 3 = 5 ∨ i0 / 3 = 6 ∨ i0 / 3 = 7 ∨ i0 / 3 = 8 ∨ i0 / 3 = 9 ∨ i0 / 3 = 10 ∨ i0 / 3 = 11 ∨ i0 / 3 = 12 ∨ i0 / 3 = 13 ∨ i0 / 3 = 14 ∨ i0 / 3 = 15 ∨ i0 / 3 = 16 ∨ i0 / 3 = 17 ∨ i0 / 3 = 18 ∨ i0 / 3 = 19 ∨ i0 / 3 = 20 ∨ i0 / 3 = 21 ∨ i0 / 3 = 22 ∨ i0 / 3 = 23 ∨ i0 / 3 = 24 ∨ i0 / 3 = 25 ∨ i0 / 3 = 26 ∨ i0 / 3 = 27 ∨ i0 / 3 = 28 ∨ i0 / 3 = 29 ∨ i0 / 3 = 30 ∨ i0 / 3 = 31 ∨ i0 / 3 = 32 ∨ i0 / 3 = 33 ∨ i0 / 3 = 34 ∨ i0 / 3 = 35 ∨ i0 / 3 = 36 ∨ i0 / 3 = 37 ∨ i0 / 3 = 38 ∨ i0 / 3 = 39 ∨ i0 / 3 = 40 ∨ i0 / 3 = 41 ∨ i0 / 3 = 42 ∨ i0 / 3 = 43 ∨ i0 / 3 = 44 ∨ i0 / 3 = 45 ∨ i0 / 3 = 46 ∨ i0 / 3 = 47 ∨ i0 / 3 = 48 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h45 | h46 | h47 | h48
  · exact rangeAll_spec _ _ _ packedInternal_00 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_01 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_02 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_03 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_04 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_05 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_06 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_07 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_08 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_09 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_10 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_11 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_12 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_13 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_14 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_15 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_16 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_17 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_18 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_19 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_20 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_21 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_22 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_23 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_24 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_25 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_26 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_27 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_28 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_29 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_30 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_31 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_32 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_33 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_34 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_35 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_36 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_37 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_38 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_39 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_40 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_41 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_42 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_43 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_44 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_45 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_46 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_47 i0 (by omega) (by omega)
  · exact rangeAll_spec _ _ _ packedInternal_48 i0 (by omega) (by omega)

/-- All row triples below 146 pass the internal reflection. -/
theorem internalOK_all (i0 i1 i2 : Nat) (h0 : i0 < 146) (h1 : i1 < 146) (h2 : i2 < 146) :
    internalOK i0 i1 i2 = true := by
  have hQ := internal_row i0 h0
  have hR := rangeAll_spec _ 0 146 hQ i1 (Nat.zero_le _) h1
  exact rangeAll_spec _ 0 146 hR i2 (Nat.zero_le _) h2

/-- Four pool-index chunks cover the full pool range `[0, 8)`. -/
theorem colBlockRange_full (w0 w1 w2 : Nat) (h0 : colBlockRange w0 w1 w2 0 2 = true)
    (h1 : colBlockRange w0 w1 w2 2 2 = true) (h2 : colBlockRange w0 w1 w2 4 2 = true)
    (h3 : colBlockRange w0 w1 w2 6 2 = true) : colBlockRange w0 w1 w2 0 8 = true := by
  unfold colBlockRange at *
  have e : (8 : Nat) = 2 + 2 + 2 + 2 := rfl
  rw [e, rangeAll_split, rangeAll_split, rangeAll_split]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩

/-- The column reflection holds on every w-class triple and pool choice. -/
theorem colOK_all (w0 w1 w2 : Nat) (hw0 : w0 < 2) (hw1 : w1 < 2) (hw2 : w2 < 2)
    (i0 i1 i2 j0 j1 j2 : Nat) (hi0 : i0 < 8) (hi1 : i1 < 8) (hi2 : i2 < 8)
    (hj0 : j0 < 8) (hj1 : j1 < 8) (hj2 : j2 < 8) :
    colOK (poolP w0 i0) (poolP w1 i1) (poolP w2 i2)
      (poolP w0 j0) (poolP w1 j1) (poolP w2 j2) = true := by
  have hC : colBlockRange w0 w1 w2 0 8 = true := by
    rcases (by omega : w0 = 0 ∨ w0 = 1) with rfl | rfl <;>
      rcases (by omega : w1 = 0 ∨ w1 = 1) with rfl | rfl <;>
      rcases (by omega : w2 = 0 ∨ w2 = 1) with rfl | rfl
    · exact colBlockRange_full 0 0 0 packedColumn_000_0 packedColumn_000_1 packedColumn_000_2 packedColumn_000_3
    · exact colBlockRange_full 0 0 1 packedColumn_001_0 packedColumn_001_1 packedColumn_001_2 packedColumn_001_3
    · exact colBlockRange_full 0 1 0 packedColumn_010_0 packedColumn_010_1 packedColumn_010_2 packedColumn_010_3
    · exact colBlockRange_full 0 1 1 packedColumn_011_0 packedColumn_011_1 packedColumn_011_2 packedColumn_011_3
    · exact colBlockRange_full 1 0 0 packedColumn_100_0 packedColumn_100_1 packedColumn_100_2 packedColumn_100_3
    · exact colBlockRange_full 1 0 1 packedColumn_101_0 packedColumn_101_1 packedColumn_101_2 packedColumn_101_3
    · exact colBlockRange_full 1 1 0 packedColumn_110_0 packedColumn_110_1 packedColumn_110_2 packedColumn_110_3
    · exact colBlockRange_full 1 1 1 packedColumn_111_0 packedColumn_111_1 packedColumn_111_2 packedColumn_111_3
  unfold colBlockRange at hC
  have h0 := rangeAll_spec _ 0 8 hC i0 (Nat.zero_le _) hi0
  have h1 := rangeAll_spec _ 0 8 h0 i1 (Nat.zero_le _) hi1
  have h2 := rangeAll_spec _ 0 8 h1 i2 (Nat.zero_le _) hi2
  have h3 := rangeAll_spec _ 0 8 h2 j0 (Nat.zero_le _) hj0
  have h4 := rangeAll_spec _ 0 8 h3 j1 (Nat.zero_le _) hj1
  exact rangeAll_spec _ 0 8 h4 j2 (Nat.zero_le _) hj2


end SnarkBounds
