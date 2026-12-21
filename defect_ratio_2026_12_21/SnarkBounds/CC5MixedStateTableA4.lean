module

public import SnarkBounds.CC5MixedColumn
public import SnarkBounds.CC5MixedShores

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

open SnarkBounds.CC5MixedPole

/-- State segment `4` of the column table: the states whose first mask is a
leaf of active chunk `4`. Generated; the kernel checks it in `tableA4_ok`. -/
def tableA4 : List St :=
  [⟨true, 66, 0, 4, 0⟩,
    ⟨true, 2, 33554431, 3, 0⟩,
    ⟨true, 2, 0, 3, 0⟩,
    ⟨true, 33554428, 33554431, 3, 0⟩,
    ⟨true, 33554428, 0, 3, 0⟩,
    ⟨true, 33554300, 33554431, 4, 0⟩,
    ⟨true, 33554364, 33554431, 4, 0⟩,
    ⟨true, 44, 0, 4, 0⟩,
    ⟨true, 33554420, 33554431, 4, 0⟩,
    ⟨true, 33554260, 33554431, 4, 0⟩,
    ⟨true, 100, 0, 4, 0⟩,
    ⟨true, 164, 0, 4, 0⟩,
    ⟨true, 36, 33554431, 3, 0⟩,
    ⟨true, 36, 0, 3, 0⟩,
    ⟨true, 324, 0, 4, 0⟩,
    ⟨true, 68, 33554431, 3, 0⟩,
    ⟨true, 68, 0, 3, 0⟩,
    ⟨true, 4100, 33554431, 4, 0⟩,
    ⟨true, 4194308, 0, 4, 0⟩,
    ⟨true, 8388612, 0, 4, 0⟩,
    ⟨true, 4, 33554431, 2, 0⟩,
    ⟨true, 4, 33550335, 2, 2⟩,
    ⟨true, 4, 1, 2, 2⟩,
    ⟨true, 4, 4, 2, 2⟩,
    ⟨true, 4, 4194304, 2, 2⟩,
    ⟨true, 4, 8388608, 2, 2⟩,
    ⟨true, 4, 0, 2, 0⟩,
    ⟨true, 33554360, 33554431, 4, 0⟩,
    ⟨true, 33554200, 33554431, 4, 0⟩,
    ⟨true, 24, 0, 4, 0⟩,
    ⟨true, 40, 0, 4, 0⟩]

theorem tableA4_ok :
    stateListK2 true (pairsOf true ((CC5MixedShores.shoreChunkA4.map Prod.snd).flatten))
      (shoresWithBnd true) = tableA4 := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
