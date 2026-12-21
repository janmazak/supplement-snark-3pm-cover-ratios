module

public import SnarkBounds.CC5MixedColumn
public import SnarkBounds.CC5MixedShores

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

open SnarkBounds.CC5MixedPole

/-- State segment `3` of the column table: the states whose first mask is a
leaf of active chunk `3`. Generated; the kernel checks it in `tableA3_ok`. -/
def tableA3 : List St :=
  [⟨true, 33554049, 33554431, 4, 0⟩,
    ⟨true, 641, 0, 4, 0⟩,
    ⟨true, 129, 33554431, 3, 0⟩,
    ⟨true, 129, 0, 3, 0⟩,
    ⟨true, 4097, 33554431, 4, 0⟩,
    ⟨true, 4194305, 0, 4, 0⟩,
    ⟨true, 8388609, 0, 4, 0⟩,
    ⟨true, 1, 33554431, 2, 0⟩,
    ⟨true, 1, 33550335, 2, 2⟩,
    ⟨true, 1, 1, 2, 2⟩,
    ⟨true, 1, 4, 2, 2⟩,
    ⟨true, 1, 4194304, 2, 2⟩,
    ⟨true, 1, 8388608, 2, 2⟩,
    ⟨true, 1, 0, 2, 0⟩,
    ⟨true, 33554430, 33554431, 2, 0⟩,
    ⟨true, 33554430, 25165823, 2, 2⟩,
    ⟨true, 33554430, 29360127, 2, 2⟩,
    ⟨true, 33554430, 33554427, 2, 2⟩,
    ⟨true, 33554430, 33554430, 2, 2⟩,
    ⟨true, 33554430, 4096, 2, 2⟩,
    ⟨true, 33554430, 0, 2, 0⟩,
    ⟨true, 25165822, 33554431, 4, 0⟩,
    ⟨true, 29360126, 33554431, 4, 0⟩,
    ⟨true, 33550334, 0, 4, 0⟩,
    ⟨true, 33554302, 33554431, 3, 0⟩,
    ⟨true, 33554302, 0, 3, 0⟩,
    ⟨true, 33553790, 33554431, 4, 0⟩,
    ⟨true, 382, 0, 4, 0⟩,
    ⟨true, 33554270, 33554431, 4, 0⟩,
    ⟨true, 110, 0, 4, 0⟩,
    ⟨true, 70, 0, 4, 0⟩,
    ⟨true, 33554426, 33554431, 4, 0⟩,
    ⟨true, 33554266, 33554431, 4, 0⟩,
    ⟨true, 10, 0, 4, 0⟩]

theorem tableA3_ok :
    stateListK2 true (pairsOf true ((CC5MixedShores.shoreChunkA3.map Prod.snd).flatten))
      (shoresWithBnd true) = tableA3 := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
