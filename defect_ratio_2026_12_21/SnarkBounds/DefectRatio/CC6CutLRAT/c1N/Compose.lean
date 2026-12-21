module

public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk003
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Hyp001
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Hyp002
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Hyp003

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Compose

open Cubic.Sat.ChunkedLrat

theorem refute : SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Tree.proof _root_.Sat.Clause.nil :=
  proof_nil_of_hyp SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk003.hyp (fun v hT => hyp003 v hT)
    SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk003.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Compose
