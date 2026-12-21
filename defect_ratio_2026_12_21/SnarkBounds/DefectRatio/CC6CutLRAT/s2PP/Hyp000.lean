module

public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Compose

open Cubic.Sat.ChunkedLrat

theorem hyp000 (v : _root_.Sat.Valuation) (_hT : v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree) :
    v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.hyp := by
  exact satisfies_fmla_nil v

theorem ctx000 (v : _root_.Sat.Valuation) (hT : v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree) :
    v.satisfies_fmla (_root_.Sat.Fmla.and SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.hyp) :=
  (satisfies_fmla_and_iff v SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.hyp).2 ⟨hT, hyp000 v hT⟩

end SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Compose
