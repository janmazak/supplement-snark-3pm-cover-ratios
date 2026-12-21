import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Tree
import SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Compose

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s1P

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT Cubic.Sat.ChunkedLrat

/-- The literal rows of the `s1P` DIMACS file, as integer lists, are the integer generator
`iCutRows`. The kernel checks this on Int lists only; no Clause object is built. -/
theorem bridge : Fam0.rows ++ (Fam1.rows ++ (Fam2.rows ++ (Fam3.rows ++ (Fam4.rows ++ (Fam5.rows ++
    (Fam6.rows ++ Fam7.rows)))))) =
    iCutRows (cc6PoleSize .P) (cc6OneCutLinks .P false) (cc6OneCutOwners .P false) false := by
  decide +kernel

/-- No Boolean assignment satisfies the `s1P` cut rows (closed = false). -/
theorem not_sat : ¬ ∃ b : Nat → Bool, SnarkBounds.CC6PairedSymbreak.Sat
    (dimacsRows (cc6PoleSize .P) (cc6OneCutLinks .P false) (cc6OneCutOwners .P false) false) b :=
  SnarkBounds.CC6FreeRow.not_sat_of_proof
    (Tree.eq.trans (congrArg dimacsFmla (bridge.trans
      (dimacsRows_eq_iCutRows _ _ _ _).symm)))
    Compose.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.s1P
