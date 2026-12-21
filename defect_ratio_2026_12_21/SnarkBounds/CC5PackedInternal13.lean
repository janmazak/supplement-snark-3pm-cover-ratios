module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[39, 42)`. -/
theorem packedInternal_13 : internalBlock 39 3 = true := by
  decide +kernel

end SnarkBounds
