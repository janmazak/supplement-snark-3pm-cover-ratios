module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Column transition reflection for the w-class triple (0, 1, 0), first pool index in `[2, 4)`. -/
theorem packedColumn_010_1 : colBlockRange 0 1 0 2 2 = true := by
  decide +kernel

end SnarkBounds
