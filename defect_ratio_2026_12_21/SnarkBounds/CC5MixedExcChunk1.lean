module

public import SnarkBounds.CC5MixedSearch

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

/-- Excursion-check chunk 1: the states at positions `[275, 550)` of the state table. -/
theorem excChunk1_E : excChunk sz bStates bStates (275 * 1) 275 = true := by
  decide +kernel

theorem excChunk1_O : excChunk csz oStates oStates (275 * 1) 275 = true := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
