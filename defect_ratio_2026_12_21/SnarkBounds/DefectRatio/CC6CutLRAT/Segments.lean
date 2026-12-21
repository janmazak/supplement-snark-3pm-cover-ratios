/-!
# Joining consecutive segments of a list

Generic list lemma (not a module file). `segments L cs o` cuts the list `L.drop o` into
consecutive segments of the lengths in `cs`. When the lengths exhaust `L`, the segments
concatenate back to `L.drop o`. The CC6 template bridges use it to split one large kernel
comparison into one comparison per family, so no single Lean file must evaluate the whole
cut-row mirror against the whole certificate data.
-/

namespace SnarkBounds.DefectRatio.CC6CutLRAT

/-- The consecutive segments of `L` with lengths `cs`, starting at offset `o`. -/
def segments {α : Type} (L : List α) : List Nat → Nat → List (List α)
  | [], _ => []
  | c :: cs, o => (L.drop o).take c :: segments L cs (o + c)

theorem take_drop_append_drop {α : Type} (L : List α) (o c : Nat) :
    (L.drop o).take c ++ L.drop (o + c) = L.drop o := by
  have h := List.take_append_drop c (L.drop o)
  simpa [List.drop_drop, Nat.add_comm] using h

/-- If the lengths `cs` starting at `o` exhaust `L`, the segments concatenate to `L.drop o`. -/
theorem flatten_segments {α : Type} (L : List α) :
    ∀ (cs : List Nat) (o : Nat), o + cs.sum = L.length →
      (segments L cs o).flatten = L.drop o
  | [], o, h => by
    simp only [List.sum_nil, Nat.add_zero] at h
    simp only [segments, List.flatten_nil]
    rw [List.drop_eq_nil_of_le (by omega)]
  | c :: cs, o, h => by
    simp only [List.sum_cons] at h
    simp only [segments, List.flatten_cons]
    rw [flatten_segments L cs (o + c) (by omega), take_drop_append_drop]

end SnarkBounds.DefectRatio.CC6CutLRAT
