module

public import SnarkBounds.CC5MixedSearch

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

/-- Arc-check chunk 2: the states at positions `[550, 825)` of the state table. -/
theorem arcChunk2_BO : arcChunk oStates bStates (275 * 2) 275 = true := by
  decide +kernel

theorem arcChunk2_OB : arcChunk bStates oStates (275 * 2) 275 = true := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
