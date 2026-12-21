module

public import SnarkBounds.CC5MixedSearch

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

/-- Arc-check chunk 0: the states at positions `[0, 275)` of the state table. -/
theorem arcChunk0_BO : arcChunk oStates bStates (275 * 0) 275 = true := by
  decide +kernel

theorem arcChunk0_OB : arcChunk bStates oStates (275 * 0) 275 = true := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
