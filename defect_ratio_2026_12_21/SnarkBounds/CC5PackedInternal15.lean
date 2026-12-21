module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[45, 48)`. -/
theorem packedInternal_15 : internalBlock 45 3 = true := by
  decide +kernel

end SnarkBounds
