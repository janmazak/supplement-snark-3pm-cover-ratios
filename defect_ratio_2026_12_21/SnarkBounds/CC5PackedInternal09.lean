module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[27, 30)`. -/
theorem packedInternal_09 : internalBlock 27 3 = true := by
  decide +kernel

end SnarkBounds
