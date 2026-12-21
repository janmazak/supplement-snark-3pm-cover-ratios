module

public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk011
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp001
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp002
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp003
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp004
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp005
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp006
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp007
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp008
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp009
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp010
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp011

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Compose

open Cubic.Sat.ChunkedLrat

theorem refute : SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Tree.proof _root_.Sat.Clause.nil :=
  proof_nil_of_hyp SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk011.hyp (fun v hT => hyp011 v hT)
    SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk011.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Compose
