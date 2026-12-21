module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[0, 3)`. -/
theorem packedInternal_00 : internalBlock 0 3 = true := by
  decide +kernel

end SnarkBounds
