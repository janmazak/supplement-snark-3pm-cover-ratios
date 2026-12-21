module

public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Chunk037
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp001
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp002
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp003
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp004
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp005
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp006
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp007
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp008
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp009
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp010
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp011
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp012
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp013
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp014
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp015
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp016
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp017
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp018
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp019
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp020
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp021
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp022
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp023
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp024
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp025
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp026
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp027
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp028
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp029
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp030
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp031
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp032
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp033
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp034
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp035
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp036
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Hyp037

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Compose

open Cubic.Sat.ChunkedLrat

theorem refute : SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Tree.proof _root_.Sat.Clause.nil :=
  proof_nil_of_hyp SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Chunk037.hyp (fun v hT => hyp037 v hT)
    SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Chunk037.refute

end SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Compose
