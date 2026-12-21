module

public import SnarkBounds.CC4PaperCostSearch

@[expose] public section

namespace SnarkBounds.CC4PaperCost

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checkedRows0 : checkRows 0 4 = true := by
  decide +kernel

private theorem checkedRows4 : checkRows 4 4 = true := by
  decide +kernel

private theorem checkedRows8 : checkRows 8 4 = true := by
  decide +kernel

private theorem checkedRows12 : checkRows 12 4 = true := by
  decide +kernel

private theorem checkedRows16 : checkRows 16 4 = true := by
  decide +kernel

theorem paperCostRows0 (i : Nat) (hi : i < 20) : checkRow i = true :=
  if h : i < 4 then checkRows_sound 0 4 i checkedRows0 (by omega) h
  else if h : i < 8 then checkRows_sound 4 4 i checkedRows4 (by omega) h
  else if h : i < 12 then checkRows_sound 8 4 i checkedRows8 (by omega) h
  else if h : i < 16 then checkRows_sound 12 4 i checkedRows12 (by omega) h
  else checkRows_sound 16 4 i checkedRows16 (by omega) (by omega)

end SnarkBounds.CC4PaperCost
