import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Tree
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Compose
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice0
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice1
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice2
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice3
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice4
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice5
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice6
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice7
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice8
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice9
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice10
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice11
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice12
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Slice13
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Length

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c1P

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT Cubic.Sat.ChunkedLrat

/-- The literal rows of the `c1P` DIMACS file, as integer lists, are the integer generator
`iCutRows`. The kernel compares one segment per family (Slice files) and the mirror length
(Length file); the segments are joined by `flatten_segments`. -/
theorem bridge : Fam0.rows ++ (Fam1.rows ++ (Fam2.rows ++ (Fam3.rows ++ (Fam4.rows ++ (Fam5.rows ++ (Fam6.rows ++ (Fam7.rows ++ (Fam8.rows ++ (Fam9.rows ++ (Fam10.rows ++ (Fam11.rows ++ (Fam12.rows ++ (Fam13.rows))))))))))))) = iCutRows (cc6PoleSize .P) (cc6OneCutLinks .P true) (cc6OneCutOwners .P true) true := by
  have hlen := length_eq
  have h := flatten_segments (iCutRows (cc6PoleSize .P) (cc6OneCutLinks .P true) (cc6OneCutOwners .P true) true) [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 1817] 0 (by rw [hlen]; rfl)
  have e : [Fam0.rows, Fam1.rows, Fam2.rows, Fam3.rows, Fam4.rows, Fam5.rows, Fam6.rows, Fam7.rows, Fam8.rows, Fam9.rows, Fam10.rows, Fam11.rows, Fam12.rows, Fam13.rows] = segments (iCutRows (cc6PoleSize .P) (cc6OneCutLinks .P true) (cc6OneCutOwners .P true) true) [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 1817] 0 := by
    rw [slice_0, slice_1, slice_2, slice_3, slice_4, slice_5, slice_6, slice_7, slice_8, slice_9, slice_10, slice_11, slice_12, slice_13]; rfl
  rw [← e] at h
  simpa [List.flatten_cons] using h

/-- No Boolean assignment satisfies the `c1P` cut rows (closed = true). -/
theorem not_sat : ¬ ∃ b : Nat → Bool, SnarkBounds.CC6PairedSymbreak.Sat (dimacsRows (cc6PoleSize .P) (cc6OneCutLinks .P true) (cc6OneCutOwners .P true) true) b :=
  SnarkBounds.CC6FreeRow.not_sat_of_proof (Tree.eq.trans (congrArg dimacsFmla (bridge.trans
    (dimacsRows_eq_iCutRows _ _ _ _).symm)))
    Compose.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.c1P
