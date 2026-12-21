module

public import SnarkBounds.CC5MixedSearch

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

/-- Excursion-check chunk 0: the states at positions `[0, 275)` of the state table. -/
theorem excChunk0_E : excChunk sz bStates bStates (275 * 0) 275 = true := by
  decide +kernel

theorem excChunk0_O : excChunk csz oStates oStates (275 * 0) 275 = true := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
