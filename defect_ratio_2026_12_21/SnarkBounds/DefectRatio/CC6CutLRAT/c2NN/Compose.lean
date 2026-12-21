module

public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Chunk010
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Hyp001
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Hyp002
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Hyp003
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Hyp004
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Hyp005
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Hyp006
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Hyp007
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Hyp008
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Hyp009
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Hyp010

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Compose

open Cubic.Sat.ChunkedLrat

theorem refute : SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Tree.proof _root_.Sat.Clause.nil :=
  proof_nil_of_hyp SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Chunk010.hyp (fun v hT => hyp010 v hT)
    SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Chunk010.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Compose
