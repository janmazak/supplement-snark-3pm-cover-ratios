module

public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk002
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Hyp001

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Compose

open Cubic.Sat.ChunkedLrat

theorem hyp002 (v : _root_.Sat.Valuation) (hT : v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree) :
    v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk002.hyp := by
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113421 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113423 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113424 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113428 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113434 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113443 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113444 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113454 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113468 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113473 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113475 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113480 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113490 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113491 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113494 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113497 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113498 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113502 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113504 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113508 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113512 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113513 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113521 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113528 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113537 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113541 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113543 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113545 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113547 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113550 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113551 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113553 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113556 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113560 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113563 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113571 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113572 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113579 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113581 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113582 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113583 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113586 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113601 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113616 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113617 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113618 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113621 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113622 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113624 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113663 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113665 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113697 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113708 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113713 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113764 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113769 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113771 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113781 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113791 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113792 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113795 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113803 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113808 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113819 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113840 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113900 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113960 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113966 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113967 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113968 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113977 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113978 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113992 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_113996 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_114003 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_114010 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_114018 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_114022 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_114193 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_114197 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_114322 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_114323 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_114419 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_114435 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_114447 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk000.lem_114465 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114586 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114594 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114604 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114610 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114624 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114682 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114699 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114714 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114735 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114743 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114744 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114749 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114750 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114754 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114755 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114758 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114770 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114789 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114792 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114796 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114810 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114814 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114815 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114818 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114820 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114824 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114825 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114826 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114827 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114829 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114838 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114848 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114851 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114853 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114855 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114858 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114862 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114863 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114864 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114865 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114866 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114868 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114870 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114874 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114879 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114880 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114885 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114886 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114889 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114891 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114893 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114896 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114904 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114905 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114907 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114908 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114909 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114910 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114912 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114915 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114916 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114919 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114920 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114931 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114936 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114953 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114959 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114960 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114962 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114963 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114964 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114969 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114971 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114976 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114978 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114979 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114981 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114983 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114986 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114987 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114988 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114992 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_114993 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115001 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115002 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115003 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115006 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115007 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115008 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115010 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115012 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115014 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115015 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115023 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115024 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115028 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115033 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115038 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115039 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115045 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115047 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115048 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115049 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115057 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115065 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115069 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115072 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115083 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115085 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115087 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115088 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115089 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115090 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115095 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115121 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115125 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115127 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115128 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115134 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115135 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115137 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115143 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115144 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115147 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115151 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115152 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115162 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115163 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115164 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115165 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115176 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk001.lem_115177 v (ctx001 v hT)) ?_
  exact satisfies_fmla_nil v

theorem ctx002 (v : _root_.Sat.Valuation) (hT : v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree) :
    v.satisfies_fmla (_root_.Sat.Fmla.and SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk002.hyp) :=
  (satisfies_fmla_and_iff v SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Tree SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Chunk002.hyp).2 ⟨hT, hyp002 v hT⟩

end SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Compose
