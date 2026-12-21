import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Tree
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Compose
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice0
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice1
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice2
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice3
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice4
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice5
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice6
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice7
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice8
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice9
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice10
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice11
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice12
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice13
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice14
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice15
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice16
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice17
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice18
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice19
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice20
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice21
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice22
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice23
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice24
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice25
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice26
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice27
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice28
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice29
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice30
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice31
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice32
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice33
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice34
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice35
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice36
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice37
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice38
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice39
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice40
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice41
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice42
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice43
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice44
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice45
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice46
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice47
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice48
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice49
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice50
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice51
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice52
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice53
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Slice54
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Length

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2PP

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT Cubic.Sat.ChunkedLrat

/-- The literal rows of the `c2PP` DIMACS file, as integer lists, are the integer generator
`iCutRows`. The kernel compares one segment per family (Slice files) and the mirror length
(Length file); the segments are joined by `flatten_segments`. -/
theorem bridge : Fam0.rows ++ (Fam1.rows ++ (Fam2.rows ++ (Fam3.rows ++ (Fam4.rows ++ (Fam5.rows ++ (Fam6.rows ++ (Fam7.rows ++ (Fam8.rows ++ (Fam9.rows ++ (Fam10.rows ++ (Fam11.rows ++ (Fam12.rows ++ (Fam13.rows ++ (Fam14.rows ++ (Fam15.rows ++ (Fam16.rows ++ (Fam17.rows ++ (Fam18.rows ++ (Fam19.rows ++ (Fam20.rows ++ (Fam21.rows ++ (Fam22.rows ++ (Fam23.rows ++ (Fam24.rows ++ (Fam25.rows ++ (Fam26.rows ++ (Fam27.rows ++ (Fam28.rows ++ (Fam29.rows ++ (Fam30.rows ++ (Fam31.rows ++ (Fam32.rows ++ (Fam33.rows ++ (Fam34.rows ++ (Fam35.rows ++ (Fam36.rows ++ (Fam37.rows ++ (Fam38.rows ++ (Fam39.rows ++ (Fam40.rows ++ (Fam41.rows ++ (Fam42.rows ++ (Fam43.rows ++ (Fam44.rows ++ (Fam45.rows ++ (Fam46.rows ++ (Fam47.rows ++ (Fam48.rows ++ (Fam49.rows ++ (Fam50.rows ++ (Fam51.rows ++ (Fam52.rows ++ (Fam53.rows ++ (Fam54.rows)))))))))))))))))))))))))))))))))))))))))))))))))))))) = iCutRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P true) (cc6TwoCutOwners .P .P true) true := by
  have hlen := length_eq
  have h := flatten_segments (iCutRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P true) (cc6TwoCutOwners .P .P true) true) [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 320] 0 (by rw [hlen]; rfl)
  have e : [Fam0.rows, Fam1.rows, Fam2.rows, Fam3.rows, Fam4.rows, Fam5.rows, Fam6.rows, Fam7.rows, Fam8.rows, Fam9.rows, Fam10.rows, Fam11.rows, Fam12.rows, Fam13.rows, Fam14.rows, Fam15.rows, Fam16.rows, Fam17.rows, Fam18.rows, Fam19.rows, Fam20.rows, Fam21.rows, Fam22.rows, Fam23.rows, Fam24.rows, Fam25.rows, Fam26.rows, Fam27.rows, Fam28.rows, Fam29.rows, Fam30.rows, Fam31.rows, Fam32.rows, Fam33.rows, Fam34.rows, Fam35.rows, Fam36.rows, Fam37.rows, Fam38.rows, Fam39.rows, Fam40.rows, Fam41.rows, Fam42.rows, Fam43.rows, Fam44.rows, Fam45.rows, Fam46.rows, Fam47.rows, Fam48.rows, Fam49.rows, Fam50.rows, Fam51.rows, Fam52.rows, Fam53.rows, Fam54.rows] = segments (iCutRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P true) (cc6TwoCutOwners .P .P true) true) [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 320] 0 := by
    rw [slice_0, slice_1, slice_2, slice_3, slice_4, slice_5, slice_6, slice_7, slice_8, slice_9, slice_10, slice_11, slice_12, slice_13, slice_14, slice_15, slice_16, slice_17, slice_18, slice_19, slice_20, slice_21, slice_22, slice_23, slice_24, slice_25, slice_26, slice_27, slice_28, slice_29, slice_30, slice_31, slice_32, slice_33, slice_34, slice_35, slice_36, slice_37, slice_38, slice_39, slice_40, slice_41, slice_42, slice_43, slice_44, slice_45, slice_46, slice_47, slice_48, slice_49, slice_50, slice_51, slice_52, slice_53, slice_54]; rfl
  rw [← e] at h
  simpa [List.flatten_cons] using h

/-- No Boolean assignment satisfies the `c2PP` cut rows (closed = true). -/
theorem not_sat : ¬ ∃ b : Nat → Bool, SnarkBounds.CC6PairedSymbreak.Sat (dimacsRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P true) (cc6TwoCutOwners .P .P true) true) b :=
  SnarkBounds.CC6FreeRow.not_sat_of_proof (Tree.eq.trans (congrArg dimacsFmla (bridge.trans
    (dimacsRows_eq_iCutRows _ _ _ _).symm)))
    Compose.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.c2PP
