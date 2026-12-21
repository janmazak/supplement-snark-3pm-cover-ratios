module

public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk025
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp001
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp002
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp003
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp004
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp005
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp006
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp007
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp008
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp009
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp010
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp011
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp012
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp013
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp014
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp015
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp016
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp017
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp018
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp019
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp020
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp021
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp022
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp023
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp024
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp025

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Compose

open Cubic.Sat.ChunkedLrat

theorem refute : SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Tree.proof _root_.Sat.Clause.nil :=
  proof_nil_of_hyp SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk025.hyp (fun v hT => hyp025 v hT)
    SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk025.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Compose
