module

public import SnarkBounds.CC4PaperCostSearch

@[expose] public section

namespace SnarkBounds.CC4PaperCost

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checkedRows80 : checkRows 80 10 = true := by
  decide +kernel

private theorem checkedRows90 : checkRows 90 12 = true := by
  decide +kernel

private theorem checkedRows102 : checkRows 102 15 = true := by
  decide +kernel

private theorem checkedRows117 : checkRows 117 20 = true := by
  decide +kernel

private theorem checkedRows137 : checkRows 137 34 = true := by
  decide +kernel

private theorem checkedRows171 : checkRows 171 37 = true := by
  decide +kernel

theorem paperCostRows3 (i : Nat) (lo : 80 ≤ i) (hi : i < 208) : checkRow i = true :=
  if h : i < 90 then checkRows_sound 80 10 i checkedRows80 (by omega) h
  else if h : i < 102 then checkRows_sound 90 12 i checkedRows90 (by omega) h
  else if h : i < 117 then checkRows_sound 102 15 i checkedRows102 (by omega) h
  else if h : i < 137 then checkRows_sound 117 20 i checkedRows117 (by omega) h
  else if h : i < 171 then checkRows_sound 137 34 i checkedRows137 (by omega) h
  else checkRows_sound 171 37 i checkedRows171 (by omega) (by omega)

end SnarkBounds.CC4PaperCost
