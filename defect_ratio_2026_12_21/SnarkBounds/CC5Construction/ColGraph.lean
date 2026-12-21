module

public import SnarkBounds.CC5Construction.ColGraphDefs
public import SnarkBounds.CC5Construction.ColGraphFourA
public import SnarkBounds.CC5Construction.ColGraphFourB
public import SnarkBounds.CC5Construction.ColGraphTriA
public import SnarkBounds.CC5Construction.ColGraphTriB

@[expose] public section


/-!
# Triangle-free and four-cycle-free colour graph

Assembles the per-side checks of `SnarkBounds.CC5Construction.ColGraphDefs` into the
no-triangle and no-four-cycle statements for `cc5ColGraph`.
-/

namespace SnarkBounds

open SimpleGraph Finset

lemma cc5ColGraph_no_four_cycle_ok (a : CC5Side × DVertexCC5) :
    cc5ColGraphFourOK a = true := by
  rcases a with ⟨s, v⟩
  have hsv : (s, v) ∈ cc5ColGraphSideVertices s :=
    List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
  cases s
  · exact List.all_eq_true.mp cc5ColGraph_no_four_cycle_side_A _ hsv
  · exact List.all_eq_true.mp cc5ColGraph_no_four_cycle_side_B _ hsv

lemma cc5ColGraph_no_triangle_ok (a : CC5Side × DVertexCC5) :
    cc5ColGraphTriOK a = true := by
  rcases a with ⟨s, v⟩
  have hsv : (s, v) ∈ cc5ColGraphSideVertices s :=
    List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
  cases s
  · exact List.all_eq_true.mp cc5ColGraph_no_triangle_side_A _ hsv
  · exact List.all_eq_true.mp cc5ColGraph_no_triangle_side_B _ hsv

lemma cc5ColGraph_no_four_cycle (a b c d : CC5Side × DVertexCC5) (hac : a ≠ c) (hbd : b ≠ d) :
    ¬ (cc5ColGraph.Adj a b ∧ cc5ColGraph.Adj b c ∧ cc5ColGraph.Adj c d ∧ cc5ColGraph.Adj d a) := by
  rintro ⟨hab, hbc, hcd, hda⟩
  have ha := cc5ColGraph_no_four_cycle_ok a
  dsimp only [cc5ColGraphFourOK] at ha
  rw [List.all_eq_true] at ha
  have hb := ha b (by simp [cc5ColGraphNeighbors, cc5ColGraphAdjB, hab,
    mem_cc5ColGraphVertices])
  rw [List.all_eq_true] at hb
  have hc := hb c (by simp [cc5ColGraphNeighbors, cc5ColGraphAdjB, hbc,
    mem_cc5ColGraphVertices, hac.symm])
  rw [List.all_eq_true] at hc
  have hd := hc d (by simp [cc5ColGraphNeighbors, cc5ColGraphAdjB, hcd,
    mem_cc5ColGraphVertices, hbd.symm])
  have hne : d ≠ a := by
    intro heq
    subst d
    exact cc5ColGraph.loopless.irrefl a hda
  simp [cc5ColGraphAdjB, hda, hne] at hd

lemma cc5ColGraph_no_triangle (a b c : CC5Side × DVertexCC5) :
    ¬ (cc5ColGraph.Adj a b ∧ cc5ColGraph.Adj b c ∧ cc5ColGraph.Adj c a) := by
  rintro ⟨hab, hbc, hca⟩
  have ha := cc5ColGraph_no_triangle_ok a
  dsimp only [cc5ColGraphTriOK] at ha
  rw [List.all_eq_true] at ha
  have hb := ha b (by simp [cc5ColGraphNeighbors, cc5ColGraphAdjB, hab,
    mem_cc5ColGraphVertices])
  rw [List.all_eq_true] at hb
  have hc := hb c (by simp [cc5ColGraphNeighbors, cc5ColGraphAdjB, hbc,
    mem_cc5ColGraphVertices])
  simp [cc5ColGraphAdjB, hca] at hc

end SnarkBounds
