module

public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Tree
public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk001
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk003
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Hyp000
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Hyp001
public import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Hyp002

@[expose] public section

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Compose

open Cubic.Sat.ChunkedLrat

theorem hyp003 (v : _root_.Sat.Valuation) (hT : v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Tree) :
    v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk003.hyp := by
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15813 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15855 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15875 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15895 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15939 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15941 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15955 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15959 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15961 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15975 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15976 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15979 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15981 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15995 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15996 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_15999 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16001 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16019 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16039 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16040 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16043 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16059 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16079 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16099 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16119 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16139 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16159 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16179 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16199 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk000.lem_16219 v (ctx000 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk001.lem_16966 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk001.lem_20130 v (ctx001 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23654 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23660 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23680 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23681 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23686 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23752 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23755 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23758 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23760 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23959 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23981 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23983 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_23995 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24038 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24047 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24048 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24051 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24115 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24117 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24119 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24124 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24248 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24252 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24265 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24277 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24377 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24390 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24401 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24446 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24494 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24499 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24546 v (ctx002 v hT)) ?_
  refine satisfies_fmla_cons v _ _ (SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk002.lem_24551 v (ctx002 v hT)) ?_
  exact satisfies_fmla_nil v

theorem ctx003 (v : _root_.Sat.Valuation) (hT : v.satisfies_fmla SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Tree) :
    v.satisfies_fmla (_root_.Sat.Fmla.and SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk003.hyp) :=
  (satisfies_fmla_and_iff v SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Tree SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Chunk003.hyp).2 ⟨hT, hyp003 v hT⟩

end SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Compose
