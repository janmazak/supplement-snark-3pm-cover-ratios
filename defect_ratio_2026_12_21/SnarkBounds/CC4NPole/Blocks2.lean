module

public import SnarkBounds.CC4NPole.Tables

@[expose] public section


/-!
Mask blocks 4 and 5 (32 masks each, `m < 2 ^ 8`) for the two-cut and
three-cut classifications of `cc4NPole`, assembled in `SnarkBounds.CC4NPoleFacts`.
-/

namespace SnarkBounds

-- The Decidable instance of the block statements exceeds the default instance-size budget.
set_option synthInstance.maxSize 4096

open Finset

theorem cc4NPole_twoCut_block04 :
    ∀ m, m < 2 ^ 8 → 32 * 4 ≤ m → m < 32 * 4 + 32 →
      (MaskReflection.cutPairs cc4NAdjTbl (MaskReflection.maskFinset 8 m)).card = 2 →
      ((∃ z ∈ cc4NTerminals, MaskReflection.maskFinset 8 m = {z} ∨
          Finset.univ \ MaskReflection.maskFinset 8 m = {z}) ∨
        (MaskReflection.maskFinset 8 m ∩ cc4NTerminals).card = 2) := by
  decide +kernel

theorem cc4NPole_threeCut_block04 :
    ∀ m, m < 2 ^ 8 → 32 * 4 ≤ m → m < 32 * 4 + 32 →
      (MaskReflection.cutPairs cc4NAdjTbl (MaskReflection.maskFinset 8 m)).card = 3 →
      (cc4NTerminals ⊆ MaskReflection.maskFinset 8 m ∨
          cc4NTerminals ⊆ Finset.univ \ MaskReflection.maskFinset 8 m) →
      ((cc4NTerminals ⊆ MaskReflection.maskFinset 8 m ∧
          ∃ z, z ∉ cc4NTerminals ∧ Finset.univ \ MaskReflection.maskFinset 8 m = {z}) ∨
        (cc4NTerminals ⊆ Finset.univ \ MaskReflection.maskFinset 8 m ∧
          ∃ z, z ∉ cc4NTerminals ∧ MaskReflection.maskFinset 8 m = {z})) := by
  decide +kernel

theorem cc4NPole_twoCut_block05 :
    ∀ m, m < 2 ^ 8 → 32 * 5 ≤ m → m < 32 * 5 + 32 →
      (MaskReflection.cutPairs cc4NAdjTbl (MaskReflection.maskFinset 8 m)).card = 2 →
      ((∃ z ∈ cc4NTerminals, MaskReflection.maskFinset 8 m = {z} ∨
          Finset.univ \ MaskReflection.maskFinset 8 m = {z}) ∨
        (MaskReflection.maskFinset 8 m ∩ cc4NTerminals).card = 2) := by
  decide +kernel

theorem cc4NPole_threeCut_block05 :
    ∀ m, m < 2 ^ 8 → 32 * 5 ≤ m → m < 32 * 5 + 32 →
      (MaskReflection.cutPairs cc4NAdjTbl (MaskReflection.maskFinset 8 m)).card = 3 →
      (cc4NTerminals ⊆ MaskReflection.maskFinset 8 m ∨
          cc4NTerminals ⊆ Finset.univ \ MaskReflection.maskFinset 8 m) →
      ((cc4NTerminals ⊆ MaskReflection.maskFinset 8 m ∧
          ∃ z, z ∉ cc4NTerminals ∧ Finset.univ \ MaskReflection.maskFinset 8 m = {z}) ∨
        (cc4NTerminals ⊆ Finset.univ \ MaskReflection.maskFinset 8 m ∧
          ∃ z, z ∉ cc4NTerminals ∧ MaskReflection.maskFinset 8 m = {z})) := by
  decide +kernel

end SnarkBounds
