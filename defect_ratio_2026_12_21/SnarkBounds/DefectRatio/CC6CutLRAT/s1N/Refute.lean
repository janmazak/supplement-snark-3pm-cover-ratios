import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Tree
import SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Compose

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s1N

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT Cubic.Sat.ChunkedLrat

/-- The literal rows of the `s1N` DIMACS file, as integer lists, are the integer generator
`iCutRows`; the kernel checks this on Int lists only. -/
theorem bridge : Fam0.rows ++ (Fam1.rows) = iCutRows (cc6PoleSize .N) (cc6OneCutLinks .N false) (cc6OneCutOwners .N false) false := by
  decide +kernel

/-- No Boolean assignment satisfies the `s1N` cut rows (closed = false). -/
theorem not_sat : ¬ ∃ b : Nat → Bool, SnarkBounds.CC6PairedSymbreak.Sat (dimacsRows (cc6PoleSize .N) (cc6OneCutLinks .N false) (cc6OneCutOwners .N false) false) b :=
  SnarkBounds.CC6FreeRow.not_sat_of_proof (Tree.eq.trans (congrArg dimacsFmla (bridge.trans
    (dimacsRows_eq_iCutRows _ _ _ _).symm)))
    Compose.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.s1N
