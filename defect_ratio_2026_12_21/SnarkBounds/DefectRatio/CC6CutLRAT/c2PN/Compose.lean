module

public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk024
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp001
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp002
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp003
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp004
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp005
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp006
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp007
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp008
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp009
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp010
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp011
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp012
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp013
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp014
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp015
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp016
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp017
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp018
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp019
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp020
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp021
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp022
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp023
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp024

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Compose

open Cubic.Sat.ChunkedLrat

theorem refute : SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Tree.proof _root_.Sat.Clause.nil :=
  proof_nil_of_hyp SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk024.hyp (fun v hT => hyp024 v hT)
    SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk024.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Compose
