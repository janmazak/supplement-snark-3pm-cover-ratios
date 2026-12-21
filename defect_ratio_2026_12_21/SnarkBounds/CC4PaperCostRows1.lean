module

public import SnarkBounds.CC4PaperCostSearch

@[expose] public section

namespace SnarkBounds.CC4PaperCost

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checkedRows20 : checkRows 20 4 = true := by
  decide +kernel

private theorem checkedRows24 : checkRows 24 5 = true := by
  decide +kernel

private theorem checkedRows29 : checkRows 29 5 = true := by
  decide +kernel

private theorem checkedRows34 : checkRows 34 5 = true := by
  decide +kernel

private theorem checkedRows39 : checkRows 39 5 = true := by
  decide +kernel

theorem paperCostRows1 (i : Nat) (lo : 20 ≤ i) (hi : i < 44) : checkRow i = true :=
  if h : i < 24 then checkRows_sound 20 4 i checkedRows20 (by omega) h
  else if h : i < 29 then checkRows_sound 24 5 i checkedRows24 (by omega) h
  else if h : i < 34 then checkRows_sound 29 5 i checkedRows29 (by omega) h
  else if h : i < 39 then checkRows_sound 34 5 i checkedRows34 (by omega) h
  else checkRows_sound 39 5 i checkedRows39 (by omega) (by omega)

end SnarkBounds.CC4PaperCost
