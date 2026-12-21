module

public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk001
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Hyp000

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Compose

open Cubic.Sat.ChunkedLrat

theorem hyp001 (v : _root_.Sat.Valuation) (hT : v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Tree) :
    v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk001.hyp := by
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55078 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55125 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55134 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55138 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55327 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55361 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55363 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55375 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55376 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55377 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55394 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55397 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55399 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55404 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55420 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55437 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55472 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55501 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55505 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55536 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55543 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55552 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55559 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55582 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55586 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55604 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55605 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55612 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55613 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55616 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55618 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55624 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55629 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55633 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55668 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55688 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55702 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55740 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55750 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55753 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55791 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55808 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55813 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55828 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55831 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55840 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55847 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55853 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55856 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55886 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55887 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55920 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55928 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_55960 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56007 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56017 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56052 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56059 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56073 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56074 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56075 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56078 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56093 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56100 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56101 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56102 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56118 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56135 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56141 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56195 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56198 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56211 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56233 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56244 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56247 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56254 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56256 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56286 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56300 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56306 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56315 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56321 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56324 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56344 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56353 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56354 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56355 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56356 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56358 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56366 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56368 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56373 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56377 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56382 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56383 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56385 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56387 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56401 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56406 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56411 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56413 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56420 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56423 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56424 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56425 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56429 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56435 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56439 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56442 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56447 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56448 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56451 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56454 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56455 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56462 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56463 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56467 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56472 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56474 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56495 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56510 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56513 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56529 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56530 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56531 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56534 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56544 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56545 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56551 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56554 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56555 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56557 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56558 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56560 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56564 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56567 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56569 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56570 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56588 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56592 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56599 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56602 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56608 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56609 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56612 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56616 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56620 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56621 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56624 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56631 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56637 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56648 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56660 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56667 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56675 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56687 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56689 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56692 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56700 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56703 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56709 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56718 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56724 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56730 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56734 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56739 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56743 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56775 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56776 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56779 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56783 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56798 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56799 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56802 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56810 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56811 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56813 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56816 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56820 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56821 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56829 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56835 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56836 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56837 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56838 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56840 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56845 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56846 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56850 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56852 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56857 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56862 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56865 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56866 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56867 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56869 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56871 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56873 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56874 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56876 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56880 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56881 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56882 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk000.lem_56883 v (ctx000 v hT)) ?_
  exact satisfies_fmla_nil v

theorem ctx001 (v : _root_.Sat.Valuation) (hT : v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Tree) :
    v.satisfies_fmla (_root_.Sat.Fmla.and SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk001.hyp) :=
  (satisfies_fmla_and_iff v SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Chunk001.hyp).2 ⟨hT, hyp001 v hT⟩

end SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Compose
