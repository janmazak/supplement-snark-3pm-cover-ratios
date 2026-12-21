module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Column transition reflection for the w-class triple (1, 1, 0), first pool index in `[4, 6)`. -/
theorem packedColumn_110_2 : colBlockRange 1 1 0 4 2 = true := by
  decide +kernel

end SnarkBounds
