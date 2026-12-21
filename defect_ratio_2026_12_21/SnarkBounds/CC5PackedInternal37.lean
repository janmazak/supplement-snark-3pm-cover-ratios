module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[111, 114)`. -/
theorem packedInternal_37 : internalBlock 111 3 = true := by
  decide +kernel

end SnarkBounds
