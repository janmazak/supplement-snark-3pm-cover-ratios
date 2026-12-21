module

public import SnarkBounds.CC5MixedSearch

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

/-- Arc-check chunk 1: the states at positions `[275, 550)` of the state table. -/
theorem arcChunk1_BO : arcChunk oStates bStates (275 * 1) 275 = true := by
  decide +kernel

theorem arcChunk1_OB : arcChunk bStates oStates (275 * 1) 275 = true := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
