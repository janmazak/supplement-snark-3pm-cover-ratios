import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Compose
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice0
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice1
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice2
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice3
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice4
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice5
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice6
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice7
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice8
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice9
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice10
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice11
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice12
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice13
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice14
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice15
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice16
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice17
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice18
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice19
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice20
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice21
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice22
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice23
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice24
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice25
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice26
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Slice27
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Length

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2PP

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT Cubic.Sat.ChunkedLrat

/-- The literal rows of the `s2PP` DIMACS file, as integer lists, are the integer generator
`iCutRows`. The kernel compares one segment per family (Slice files) and the mirror length
(Length file); the segments are joined by `flatten_segments`. -/
theorem bridge : Fam0.rows ++ (Fam1.rows ++ (Fam2.rows ++ (Fam3.rows ++ (Fam4.rows ++ (Fam5.rows ++ (Fam6.rows ++ (Fam7.rows ++ (Fam8.rows ++ (Fam9.rows ++ (Fam10.rows ++ (Fam11.rows ++ (Fam12.rows ++ (Fam13.rows ++ (Fam14.rows ++ (Fam15.rows ++ (Fam16.rows ++ (Fam17.rows ++ (Fam18.rows ++ (Fam19.rows ++ (Fam20.rows ++ (Fam21.rows ++ (Fam22.rows ++ (Fam23.rows ++ (Fam24.rows ++ (Fam25.rows ++ (Fam26.rows ++ (Fam27.rows))))))))))))))))))))))))))) = iCutRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P false) (cc6TwoCutOwners .P .P false) false := by
  have hlen := length_eq
  have h := flatten_segments (iCutRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P false) (cc6TwoCutOwners .P .P false) false) [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 2828] 0 (by rw [hlen]; rfl)
  have e : [Fam0.rows, Fam1.rows, Fam2.rows, Fam3.rows, Fam4.rows, Fam5.rows, Fam6.rows, Fam7.rows, Fam8.rows, Fam9.rows, Fam10.rows, Fam11.rows, Fam12.rows, Fam13.rows, Fam14.rows, Fam15.rows, Fam16.rows, Fam17.rows, Fam18.rows, Fam19.rows, Fam20.rows, Fam21.rows, Fam22.rows, Fam23.rows, Fam24.rows, Fam25.rows, Fam26.rows, Fam27.rows] = segments (iCutRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P false) (cc6TwoCutOwners .P .P false) false) [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 2828] 0 := by
    rw [slice_0, slice_1, slice_2, slice_3, slice_4, slice_5, slice_6, slice_7, slice_8, slice_9, slice_10, slice_11, slice_12, slice_13, slice_14, slice_15, slice_16, slice_17, slice_18, slice_19, slice_20, slice_21, slice_22, slice_23, slice_24, slice_25, slice_26, slice_27]; rfl
  rw [← e] at h
  simpa [List.flatten_cons] using h

/-- No Boolean assignment satisfies the `s2PP` cut rows (closed = false). -/
theorem not_sat : ¬ ∃ b : Nat → Bool, SnarkBounds.CC6PairedSymbreak.Sat (dimacsRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P false) (cc6TwoCutOwners .P .P false) false) b :=
  SnarkBounds.CC6FreeRow.not_sat_of_proof (Tree.eq.trans (congrArg dimacsFmla (bridge.trans
    (dimacsRows_eq_iCutRows _ _ _ _).symm)))
    Compose.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.s2PP
