module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Column transition reflection for the w-class triple (0, 1, 1), first pool index in `[2, 4)`. -/
theorem packedColumn_011_1 : colBlockRange 0 1 1 2 2 = true := by
  decide +kernel

end SnarkBounds
