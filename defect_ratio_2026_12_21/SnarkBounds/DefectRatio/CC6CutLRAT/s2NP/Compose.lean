module

public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Chunk012
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp001
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp002
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp003
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp004
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp005
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp006
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp007
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp008
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp009
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp010
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp011
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Hyp012

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Compose

open Cubic.Sat.ChunkedLrat

theorem refute : SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Tree.proof _root_.Sat.Clause.nil :=
  proof_nil_of_hyp SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Tree SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Chunk012.hyp (fun v hT => hyp012 v hT)
    SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Chunk012.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Compose
