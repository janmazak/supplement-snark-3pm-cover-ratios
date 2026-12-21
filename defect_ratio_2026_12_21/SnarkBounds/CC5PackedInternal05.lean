module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[15, 18)`. -/
theorem packedInternal_05 : internalBlock 15 3 = true := by
  decide +kernel

end SnarkBounds
