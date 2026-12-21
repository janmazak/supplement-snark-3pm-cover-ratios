module

public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk001
public import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Hyp000

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Compose

open Cubic.Sat.ChunkedLrat

theorem hyp001 (v : _root_.Sat.Valuation) (hT : v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Tree) :
    v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk001.hyp := by
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_122959 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123002 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123058 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123059 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123062 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123139 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123140 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123145 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123175 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123179 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123208 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123209 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123218 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123232 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123266 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123269 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123281 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123284 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123298 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123309 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123317 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123335 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123593 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123604 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123605 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123613 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123618 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123654 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123656 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123657 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123658 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123690 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123750 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123751 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123761 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123771 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123803 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123843 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123871 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_123975 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124007 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124010 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124055 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124061 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124067 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124076 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124114 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124116 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124121 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124151 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124160 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124179 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124193 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124210 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124220 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124228 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124230 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124249 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124251 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124304 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124323 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124346 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124349 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124459 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124513 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124529 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124532 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124959 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124963 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124968 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124969 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124970 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124971 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124972 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124973 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124974 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124975 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124979 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124983 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124985 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124986 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124989 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124991 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124992 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124995 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124997 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_124998 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125001 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125003 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125004 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125007 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125009 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125010 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125013 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125015 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125016 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125019 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125021 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125022 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125025 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125027 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125028 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125031 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125033 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125034 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125037 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125039 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125040 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125043 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125045 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125046 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125049 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125051 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125052 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125055 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125057 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125058 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125061 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125063 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125064 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125067 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125069 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125070 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125073 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125075 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125076 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125079 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125081 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125082 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125085 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125087 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125088 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125091 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125093 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125094 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125097 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125099 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125100 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125103 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125105 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125106 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125109 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125111 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125112 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125115 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125117 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125118 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125121 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125123 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125124 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125127 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125129 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125130 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125133 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125135 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125136 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125139 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125141 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125142 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125145 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125147 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125148 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125151 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125153 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125154 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125157 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125159 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125160 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125163 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125165 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125166 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125169 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125172 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125175 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125177 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125178 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125181 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125183 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125184 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125187 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125189 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125190 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125193 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125195 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125196 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125199 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125201 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125202 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125205 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125207 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125208 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125211 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125213 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125214 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125217 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125219 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125220 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125223 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125225 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125226 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125229 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125231 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125232 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125235 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125237 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125238 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125241 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125243 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125244 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125247 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125248 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125249 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk000.lem_125250 v (ctx000 v hT)) ?_
  exact satisfies_fmla_nil v

theorem ctx001 (v : _root_.Sat.Valuation) (hT : v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Tree) :
    v.satisfies_fmla (_root_.Sat.Fmla.and SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk001.hyp) :=
  (satisfies_fmla_and_iff v SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Chunk001.hyp).2 ⟨hT, hyp001 v hT⟩

end SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Compose
