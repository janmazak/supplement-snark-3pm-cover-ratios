module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[18, 21)`. -/
theorem packedInternal_06 : internalBlock 18 3 = true := by
  decide +kernel

end SnarkBounds
