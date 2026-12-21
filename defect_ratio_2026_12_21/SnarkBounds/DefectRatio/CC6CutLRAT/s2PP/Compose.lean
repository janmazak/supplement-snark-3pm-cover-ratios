module

public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk022
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp001
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp002
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp003
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp004
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp005
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp006
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp007
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp008
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp009
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp010
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp011
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp012
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp013
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp014
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp015
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp016
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp017
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp018
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp019
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp020
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp021
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp022

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Compose

open Cubic.Sat.ChunkedLrat

theorem refute : SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree.proof _root_.Sat.Clause.nil :=
  proof_nil_of_hyp SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk022.hyp (fun v hT => hyp022 v hT)
    SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk022.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Compose
