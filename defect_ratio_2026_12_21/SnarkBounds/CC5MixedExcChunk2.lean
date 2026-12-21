module

public import SnarkBounds.CC5MixedSearch

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

/-- Excursion-check chunk 2: the states at positions `[550, 825)` of the state table. -/
theorem excChunk2_E : excChunk sz bStates bStates (275 * 2) 275 = true := by
  decide +kernel

theorem excChunk2_O : excChunk csz oStates oStates (275 * 2) 275 = true := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
