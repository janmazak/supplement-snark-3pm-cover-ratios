import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Tree
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Compose
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Slice0
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Slice1
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Slice2
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Slice3
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Slice4
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Slice5
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Slice6
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Length

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2NN

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT Cubic.Sat.ChunkedLrat

/-- The literal rows of the `s2NN` DIMACS file, as integer lists, are the integer generator
`iCutRows`. The kernel compares one segment per family (Slice files) and the mirror length
(Length file); the segments are joined by `flatten_segments`. -/
theorem bridge : Fam0.rows ++ (Fam1.rows ++ (Fam2.rows ++ (Fam3.rows ++ (Fam4.rows ++ (Fam5.rows ++ (Fam6.rows)))))) = iCutRows (cc6PoleSize .N + cc6PoleSize .N) (cc6TwoCutLinks .N .N false) (cc6TwoCutOwners .N .N false) false := by
  have hlen := length_eq
  have h := flatten_segments (iCutRows (cc6PoleSize .N + cc6PoleSize .N) (cc6TwoCutLinks .N .N false) (cc6TwoCutOwners .N .N false) false) [4096, 4096, 4096, 4096, 4096, 4096, 3344] 0 (by rw [hlen]; rfl)
  have e : [Fam0.rows, Fam1.rows, Fam2.rows, Fam3.rows, Fam4.rows, Fam5.rows, Fam6.rows] = segments (iCutRows (cc6PoleSize .N + cc6PoleSize .N) (cc6TwoCutLinks .N .N false) (cc6TwoCutOwners .N .N false) false) [4096, 4096, 4096, 4096, 4096, 4096, 3344] 0 := by
    rw [slice_0, slice_1, slice_2, slice_3, slice_4, slice_5, slice_6]; rfl
  rw [← e] at h
  simpa [List.flatten_cons] using h

/-- No Boolean assignment satisfies the `s2NN` cut rows (closed = false). -/
theorem not_sat : ¬ ∃ b : Nat → Bool, SnarkBounds.CC6PairedSymbreak.Sat (dimacsRows (cc6PoleSize .N + cc6PoleSize .N) (cc6TwoCutLinks .N .N false) (cc6TwoCutOwners .N .N false) false) b :=
  SnarkBounds.CC6FreeRow.not_sat_of_proof (Tree.eq.trans (congrArg dimacsFmla (bridge.trans
    (dimacsRows_eq_iCutRows _ _ _ _).symm)))
    Compose.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.s2NN
