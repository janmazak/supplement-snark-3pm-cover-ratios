import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Tree
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Compose
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice0
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice1
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice2
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice3
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice4
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice5
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice6
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice7
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice8
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice9
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice10
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice11
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice12
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice13
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice14
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice15
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice16
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice17
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice18
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice19
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice20
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice21
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice22
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice23
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice24
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice25
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice26
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice27
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice28
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice29
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Slice30
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Length

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2NP

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT Cubic.Sat.ChunkedLrat

/-- The literal rows of the `c2NP` DIMACS file, as integer lists, are the integer generator
`iCutRows`. The kernel compares one segment per family (Slice files) and the mirror length
(Length file); the segments are joined by `flatten_segments`. -/
theorem bridge : Fam0.rows ++ (Fam1.rows ++ (Fam2.rows ++ (Fam3.rows ++ (Fam4.rows ++ (Fam5.rows ++ (Fam6.rows ++ (Fam7.rows ++ (Fam8.rows ++ (Fam9.rows ++ (Fam10.rows ++ (Fam11.rows ++ (Fam12.rows ++ (Fam13.rows ++ (Fam14.rows ++ (Fam15.rows ++ (Fam16.rows ++ (Fam17.rows ++ (Fam18.rows ++ (Fam19.rows ++ (Fam20.rows ++ (Fam21.rows ++ (Fam22.rows ++ (Fam23.rows ++ (Fam24.rows ++ (Fam25.rows ++ (Fam26.rows ++ (Fam27.rows ++ (Fam28.rows ++ (Fam29.rows ++ (Fam30.rows)))))))))))))))))))))))))))))) = iCutRows (cc6PoleSize .N + cc6PoleSize .P) (cc6TwoCutLinks .N .P true) (cc6TwoCutOwners .N .P true) true := by
  have hlen := length_eq
  have h := flatten_segments (iCutRows (cc6PoleSize .N + cc6PoleSize .P) (cc6TwoCutLinks .N .P true) (cc6TwoCutOwners .N .P true) true) [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 74] 0 (by rw [hlen]; rfl)
  have e : [Fam0.rows, Fam1.rows, Fam2.rows, Fam3.rows, Fam4.rows, Fam5.rows, Fam6.rows, Fam7.rows, Fam8.rows, Fam9.rows, Fam10.rows, Fam11.rows, Fam12.rows, Fam13.rows, Fam14.rows, Fam15.rows, Fam16.rows, Fam17.rows, Fam18.rows, Fam19.rows, Fam20.rows, Fam21.rows, Fam22.rows, Fam23.rows, Fam24.rows, Fam25.rows, Fam26.rows, Fam27.rows, Fam28.rows, Fam29.rows, Fam30.rows] = segments (iCutRows (cc6PoleSize .N + cc6PoleSize .P) (cc6TwoCutLinks .N .P true) (cc6TwoCutOwners .N .P true) true) [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 74] 0 := by
    rw [slice_0, slice_1, slice_2, slice_3, slice_4, slice_5, slice_6, slice_7, slice_8, slice_9, slice_10, slice_11, slice_12, slice_13, slice_14, slice_15, slice_16, slice_17, slice_18, slice_19, slice_20, slice_21, slice_22, slice_23, slice_24, slice_25, slice_26, slice_27, slice_28, slice_29, slice_30]; rfl
  rw [← e] at h
  simpa [List.flatten_cons] using h

/-- No Boolean assignment satisfies the `c2NP` cut rows (closed = true). -/
theorem not_sat : ¬ ∃ b : Nat → Bool, SnarkBounds.CC6PairedSymbreak.Sat (dimacsRows (cc6PoleSize .N + cc6PoleSize .P) (cc6TwoCutLinks .N .P true) (cc6TwoCutOwners .N .P true) true) b :=
  SnarkBounds.CC6FreeRow.not_sat_of_proof (Tree.eq.trans (congrArg dimacsFmla (bridge.trans
    (dimacsRows_eq_iCutRows _ _ _ _).symm)))
    Compose.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.c2NP
