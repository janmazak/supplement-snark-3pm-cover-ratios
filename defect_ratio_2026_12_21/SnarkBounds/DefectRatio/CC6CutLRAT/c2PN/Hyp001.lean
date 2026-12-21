module

public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk001
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Hyp000

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Compose

open Cubic.Sat.ChunkedLrat

theorem hyp001 (v : _root_.Sat.Valuation) (hT : v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Tree) :
    v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk001.hyp := by
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123145 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123177 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123241 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123375 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123380 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123381 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123404 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123411 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123412 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123426 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123431 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123432 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123433 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123448 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123452 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123453 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123454 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123458 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123461 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123462 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123464 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123465 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123475 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123476 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123480 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123493 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123494 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123496 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123521 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123659 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123663 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123665 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123755 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123770 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123779 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123793 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123797 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123799 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123801 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123802 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123805 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123806 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123807 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123809 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123810 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123898 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123971 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_123987 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124016 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124047 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124051 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124052 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124053 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124056 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124057 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124091 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124096 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124103 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124112 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124114 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124116 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124123 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124125 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124130 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124134 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124136 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124139 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124153 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124162 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124166 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124167 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124169 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124181 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124208 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124225 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124228 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124239 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124258 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124270 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124303 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124343 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124345 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124347 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124355 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124365 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124383 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124389 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124398 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124399 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124413 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124455 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124458 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124483 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124501 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124505 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124511 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124513 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124532 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124536 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124554 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124555 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124559 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124561 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124563 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124565 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124566 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124567 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124585 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124586 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124588 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124591 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124592 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124593 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124594 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk000.lem_124595 v (ctx000 v hT)) ?_
  exact satisfies_fmla_nil v

theorem ctx001 (v : _root_.Sat.Valuation) (hT : v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Tree) :
    v.satisfies_fmla (_root_.Sat.Fmla.and SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk001.hyp) :=
  (satisfies_fmla_and_iff v SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Chunk001.hyp).2 ⟨hT, hyp001 v hT⟩

end SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Compose
