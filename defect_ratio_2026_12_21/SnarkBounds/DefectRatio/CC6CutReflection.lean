module

public import SnarkBounds.DefectRatio.CC6CutCNF
public import SnarkBounds.DefectRatio.CC6CutTemplates
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace SnarkBounds.DefectRatio

open Finset

theorem cc6_cutPrimary_shoreCount {n : Nat} (ends : List (Fin n × Fin n)) (S : Finset (Fin n)) :
    (List.range n).countP (cc6CutPrimaryAssignment n ends S) = S.card := by
  have hrange : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [← hrange, List.countP_map]
  have hcount := (List.nodup_finRange n).card_eq_countP (P := fun v => v ∈ S)
  have heq : univ.filter (fun v => v ∈ S) = S := by ext; simp
  rw [List.toFinset_finRange, heq] at hcount
  rw [hcount]
  apply List.countP_congr
  intro v _
  simp [cc6CutPrimaryAssignment, v.isLt]

theorem cc6_cutPrimary_boundaryCount {n : Nat} (ends : List (Fin n × Fin n))
    (owners : List (Fin n)) (S : Finset (Fin n)) :
    (cc6CutBoundaryInputs n ends owners).countP (cc6CutPrimaryAssignment n ends S) =
      cc6TemplateBoundary ends owners S := by
  have hrange : (List.finRange ends.length).map Fin.val = List.range ends.length := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [cc6CutBoundaryInputs, cc6TemplateBoundary, List.countP_append, List.countP_map,
    List.countP_map]
  congr 1
  · conv_rhs => rw [← List.map_get_finRange ends]
    rw [← hrange, List.countP_map, List.countP_map]
    apply List.countP_congr
    intro i _
    have h := i.isLt
    simp [cc6CutPrimaryAssignment, Function.comp_def, h, List.get_eq_getElem]
  · apply List.countP_congr
    intro v _
    simp [cc6CutPrimaryAssignment, v.isLt]

theorem cc6_cutBadShore_of_template {n : Nat} (ends : List (Fin n × Fin n))
    (owners : List (Fin n)) (S : Finset (Fin n)) (hS : 6 ≤ S.card)
    (hB : cc6TemplateBoundary ends owners S ≤ 5) : cc6CutBadShore n ends owners S := by
  exact ⟨hS, (cc6_cutPrimary_shoreCount ends S).symm ▸ hS,
    (cc6_cutPrimary_boundaryCount ends owners S).symm ▸ hB⟩

end SnarkBounds.DefectRatio
