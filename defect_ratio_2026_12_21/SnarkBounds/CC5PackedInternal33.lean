module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[99, 102)`. -/
theorem packedInternal_33 : internalBlock 99 3 = true := by
  decide +kernel

end SnarkBounds
