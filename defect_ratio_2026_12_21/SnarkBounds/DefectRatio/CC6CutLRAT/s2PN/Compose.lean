module

public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Chunk014
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp001
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp002
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp003
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp004
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp005
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp006
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp007
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp008
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp009
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp010
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp011
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp012
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp013
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Hyp014

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Compose

open Cubic.Sat.ChunkedLrat

theorem refute : SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Tree.proof _root_.Sat.Clause.nil :=
  proof_nil_of_hyp SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Tree SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Chunk014.hyp (fun v hT => hyp014 v hT)
    SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Chunk014.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Compose
