module

public import SnarkBounds.CC5MixedSearch

@[expose] public section

/-
# Kernel-checked finite facts of the column automaton

Each check is a `decide +kernel` computation over the state table or the two
background states; no native code is trusted.
-/


namespace SnarkBounds
namespace CC5MixedAutomaton

open SnarkBounds.CC5MixedCycle SnarkBounds.CC5MixedPole

/-! ## Kernel-checked finite facts -/

theorem chk_pos : stateList.all (fun b => isBb b || isOb b || decide (1 ≤ locS b)) = true := by
  decide +kernel

theorem chk_bbB : bStates.all (fun a => bStates.all (fun b => cost a b == 0)) = true := by
  decide +kernel

theorem chk_bbO : oStates.all (fun a => oStates.all (fun b => cost a b == 0)) = true := by
  decide +kernel

theorem chk_sz : bStates.all (fun a => sz a == 0) = true := by decide +kernel

theorem chk_csz : oStates.all (fun a => csz a == 0) = true := by decide +kernel

theorem chk_disj : bStates.all (fun a => oStates.all (fun b => !decide (a = b))) = true := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
