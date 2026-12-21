import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Tree
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Compose
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice0
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice1
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice2
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice3
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice4
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice5
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice6
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice7
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice8
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice9
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice10
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice11
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice12
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice13
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice14
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Slice15
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Length

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2PN

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT Cubic.Sat.ChunkedLrat

/-- The literal rows of the `s2PN` DIMACS file, as integer lists, are the integer generator
`iCutRows`. The kernel compares one segment per family (Slice files) and the mirror length
(Length file); the segments are joined by `flatten_segments`. -/
theorem bridge : Fam0.rows ++ (Fam1.rows ++ (Fam2.rows ++ (Fam3.rows ++ (Fam4.rows ++ (Fam5.rows ++ (Fam6.rows ++ (Fam7.rows ++ (Fam8.rows ++ (Fam9.rows ++ (Fam10.rows ++ (Fam11.rows ++ (Fam12.rows ++ (Fam13.rows ++ (Fam14.rows ++ (Fam15.rows))))))))))))))) = iCutRows (cc6PoleSize .P + cc6PoleSize .N) (cc6TwoCutLinks .P .N false) (cc6TwoCutOwners .P .N false) false := by
  have hlen := length_eq
  have h := flatten_segments (iCutRows (cc6PoleSize .P + cc6PoleSize .N) (cc6TwoCutLinks .P .N false) (cc6TwoCutOwners .P .N false) false) [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 2030] 0 (by rw [hlen]; rfl)
  have e : [Fam0.rows, Fam1.rows, Fam2.rows, Fam3.rows, Fam4.rows, Fam5.rows, Fam6.rows, Fam7.rows, Fam8.rows, Fam9.rows, Fam10.rows, Fam11.rows, Fam12.rows, Fam13.rows, Fam14.rows, Fam15.rows] = segments (iCutRows (cc6PoleSize .P + cc6PoleSize .N) (cc6TwoCutLinks .P .N false) (cc6TwoCutOwners .P .N false) false) [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 2030] 0 := by
    rw [slice_0, slice_1, slice_2, slice_3, slice_4, slice_5, slice_6, slice_7, slice_8, slice_9, slice_10, slice_11, slice_12, slice_13, slice_14, slice_15]; rfl
  rw [← e] at h
  simpa [List.flatten_cons] using h

/-- No Boolean assignment satisfies the `s2PN` cut rows (closed = false). -/
theorem not_sat : ¬ ∃ b : Nat → Bool, SnarkBounds.CC6PairedSymbreak.Sat (dimacsRows (cc6PoleSize .P + cc6PoleSize .N) (cc6TwoCutLinks .P .N false) (cc6TwoCutOwners .P .N false) false) b :=
  SnarkBounds.CC6FreeRow.not_sat_of_proof (Tree.eq.trans (congrArg dimacsFmla (bridge.trans
    (dimacsRows_eq_iCutRows _ _ _ _).symm)))
    Compose.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.s2PN
