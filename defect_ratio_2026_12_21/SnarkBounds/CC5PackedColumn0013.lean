module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Column transition reflection for the w-class triple (0, 0, 1), first pool index in `[6, 8)`. -/
theorem packedColumn_001_3 : colBlockRange 0 0 1 6 2 = true := by
  decide +kernel

end SnarkBounds
