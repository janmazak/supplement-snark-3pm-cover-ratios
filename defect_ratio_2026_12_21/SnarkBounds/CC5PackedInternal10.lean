module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[30, 33)`. -/
theorem packedInternal_10 : internalBlock 30 3 = true := by
  decide +kernel

end SnarkBounds
