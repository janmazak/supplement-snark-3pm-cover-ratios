import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Tree
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Compose
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice0
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice1
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice2
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice3
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice4
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice5
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice6
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice7
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice8
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice9
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice10
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice11
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice12
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice13
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice14
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Slice15
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Length

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2NP

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT Cubic.Sat.ChunkedLrat

/-- The literal rows of the `s2NP` DIMACS file, as integer lists, are the integer generator
`iCutRows`. The kernel compares one segment per family (Slice files) and the mirror length
(Length file); the segments are joined by `flatten_segments`. -/
theorem bridge : Fam0.rows ++ (Fam1.rows ++ (Fam2.rows ++ (Fam3.rows ++ (Fam4.rows ++ (Fam5.rows ++ (Fam6.rows ++ (Fam7.rows ++ (Fam8.rows ++ (Fam9.rows ++ (Fam10.rows ++ (Fam11.rows ++ (Fam12.rows ++ (Fam13.rows ++ (Fam14.rows ++ (Fam15.rows))))))))))))))) = iCutRows (cc6PoleSize .N + cc6PoleSize .P) (cc6TwoCutLinks .N .P false) (cc6TwoCutOwners .N .P false) false := by
  have hlen := length_eq
  have h := flatten_segments (iCutRows (cc6PoleSize .N + cc6PoleSize .P) (cc6TwoCutLinks .N .P false) (cc6TwoCutOwners .N .P false) false) [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 2030] 0 (by rw [hlen]; rfl)
  have e : [Fam0.rows, Fam1.rows, Fam2.rows, Fam3.rows, Fam4.rows, Fam5.rows, Fam6.rows, Fam7.rows, Fam8.rows, Fam9.rows, Fam10.rows, Fam11.rows, Fam12.rows, Fam13.rows, Fam14.rows, Fam15.rows] = segments (iCutRows (cc6PoleSize .N + cc6PoleSize .P) (cc6TwoCutLinks .N .P false) (cc6TwoCutOwners .N .P false) false) [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 2030] 0 := by
    rw [slice_0, slice_1, slice_2, slice_3, slice_4, slice_5, slice_6, slice_7, slice_8, slice_9, slice_10, slice_11, slice_12, slice_13, slice_14, slice_15]; rfl
  rw [← e] at h
  simpa [List.flatten_cons] using h

/-- No Boolean assignment satisfies the `s2NP` cut rows (closed = false). -/
theorem not_sat : ¬ ∃ b : Nat → Bool, SnarkBounds.CC6PairedSymbreak.Sat (dimacsRows (cc6PoleSize .N + cc6PoleSize .P) (cc6TwoCutLinks .N .P false) (cc6TwoCutOwners .N .P false) false) b :=
  SnarkBounds.CC6FreeRow.not_sat_of_proof (Tree.eq.trans (congrArg dimacsFmla (bridge.trans
    (dimacsRows_eq_iCutRows _ _ _ _).symm)))
    Compose.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.s2NP
