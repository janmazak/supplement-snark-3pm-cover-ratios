module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[72, 75)`. -/
theorem packedInternal_24 : internalBlock 72 3 = true := by
  decide +kernel

end SnarkBounds
