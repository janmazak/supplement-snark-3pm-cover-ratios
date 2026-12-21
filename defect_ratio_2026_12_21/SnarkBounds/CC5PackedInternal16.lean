module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[48, 51)`. -/
theorem packedInternal_16 : internalBlock 48 3 = true := by
  decide +kernel

end SnarkBounds
