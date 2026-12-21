module

public import SnarkBounds.CC5MixedColumn
public import SnarkBounds.CC5MixedShores

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

open SnarkBounds.CC5MixedPole

/-- State segment `5` of the column table: the states whose first mask is a
leaf of active chunk `5`. Generated; the kernel checks it in `tableA5_ok`. -/
def tableA5 : List St :=
  [⟨true, 8, 33554431, 3, 0⟩,
    ⟨true, 8, 0, 3, 0⟩,
    ⟨true, 33554256, 33554431, 4, 0⟩,
    ⟨true, 33554320, 33554431, 4, 0⟩,
    ⟨true, 33554192, 33554431, 3, 0⟩,
    ⟨true, 33554192, 0, 3, 0⟩,
    ⟨true, 33553680, 33554431, 4, 0⟩,
    ⟨true, 272, 0, 4, 0⟩,
    ⟨true, 33553936, 33554431, 4, 0⟩,
    ⟨true, 33488912, 0, 4, 0⟩,
    ⟨true, 16777232, 0, 4, 0⟩,
    ⟨true, 16, 33554431, 3, 0⟩,
    ⟨true, 16, 0, 3, 0⟩,
    ⟨true, 160, 0, 4, 0⟩,
    ⟨true, 32, 33554431, 3, 0⟩,
    ⟨true, 32, 0, 3, 0⟩]

theorem tableA5_ok :
    stateListK2 true (pairsOf true ((CC5MixedShores.shoreChunkA5.map Prod.snd).flatten))
      (shoresWithBnd true) = tableA5 := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
