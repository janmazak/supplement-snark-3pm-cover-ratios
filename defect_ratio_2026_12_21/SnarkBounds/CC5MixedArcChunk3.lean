module

public import SnarkBounds.CC5MixedSearch

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

/-- Arc-check chunk 3: the states at positions `[825, 1100)` of the state table. -/
theorem arcChunk3_BO : arcChunk oStates bStates (275 * 3) 275 = true := by
  decide +kernel

theorem arcChunk3_OB : arcChunk bStates oStates (275 * 3) 275 = true := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
