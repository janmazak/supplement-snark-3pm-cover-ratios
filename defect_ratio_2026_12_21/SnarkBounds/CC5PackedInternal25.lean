module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[75, 78)`. -/
theorem packedInternal_25 : internalBlock 75 3 = true := by
  decide +kernel

end SnarkBounds
