module

public import SnarkBounds.CC5MixedSearch

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

/-- Excursion-check chunk 3: the states at positions `[825, 1100)` of the state table. -/
theorem excChunk3_E : excChunk sz bStates bStates (275 * 3) 275 = true := by
  decide +kernel

theorem excChunk3_O : excChunk csz oStates oStates (275 * 3) 275 = true := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
