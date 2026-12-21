module

public import SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Chunk001
public import SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Hyp001

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Compose

open Cubic.Sat.ChunkedLrat

theorem refute : SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Tree.proof _root_.Sat.Clause.nil :=
  proof_nil_of_hyp SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Tree SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Chunk001.hyp (fun v hT => hyp001 v hT)
    SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Chunk001.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Compose
