module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[144, 146)`. -/
theorem packedInternal_48 : internalBlock 144 2 = true := by
  decide +kernel

end SnarkBounds
