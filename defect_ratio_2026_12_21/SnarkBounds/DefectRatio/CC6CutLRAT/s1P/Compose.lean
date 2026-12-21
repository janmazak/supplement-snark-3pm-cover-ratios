module

public import SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Chunk006
public import SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Hyp001
public import SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Hyp002
public import SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Hyp003
public import SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Hyp004
public import SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Hyp005
public import SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Hyp006

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Compose

open Cubic.Sat.ChunkedLrat

theorem refute : SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Tree.proof _root_.Sat.Clause.nil :=
  proof_nil_of_hyp SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Tree SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Chunk006.hyp (fun v hT => hyp006 v hT)
    SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Chunk006.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Compose
