module

public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Chunk005
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Hyp001
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Hyp002
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Hyp003
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Hyp004
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Hyp005

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Compose

open Cubic.Sat.ChunkedLrat

theorem refute : SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Tree.proof _root_.Sat.Clause.nil :=
  proof_nil_of_hyp SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Tree SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Chunk005.hyp (fun v hT => hyp005 v hT)
    SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Chunk005.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Compose
