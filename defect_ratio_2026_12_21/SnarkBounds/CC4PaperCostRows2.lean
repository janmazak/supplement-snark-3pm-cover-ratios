module

public import SnarkBounds.CC4PaperCostSearch

@[expose] public section

namespace SnarkBounds.CC4PaperCost

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checkedRows44 : checkRows 44 6 = true := by
  decide +kernel

private theorem checkedRows50 : checkRows 50 6 = true := by
  decide +kernel

private theorem checkedRows56 : checkRows 56 7 = true := by
  decide +kernel

private theorem checkedRows63 : checkRows 63 8 = true := by
  decide +kernel

private theorem checkedRows71 : checkRows 71 9 = true := by
  decide +kernel

theorem paperCostRows2 (i : Nat) (lo : 44 ≤ i) (hi : i < 80) : checkRow i = true :=
  if h : i < 50 then checkRows_sound 44 6 i checkedRows44 (by omega) h
  else if h : i < 56 then checkRows_sound 50 6 i checkedRows50 (by omega) h
  else if h : i < 63 then checkRows_sound 56 7 i checkedRows56 (by omega) h
  else if h : i < 71 then checkRows_sound 63 8 i checkedRows63 (by omega) h
  else checkRows_sound 71 9 i checkedRows71 (by omega) (by omega)

end SnarkBounds.CC4PaperCost
