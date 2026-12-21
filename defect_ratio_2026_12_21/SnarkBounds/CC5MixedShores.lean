module

public import SnarkBounds.CC5MixedPole
public import SnarkBounds.CC5MixedShoresA0
public import SnarkBounds.CC5MixedShoresA1
public import SnarkBounds.CC5MixedShoresA2
public import SnarkBounds.CC5MixedShoresA3
public import SnarkBounds.CC5MixedShoresA4
public import SnarkBounds.CC5MixedShoresA5
public import SnarkBounds.CC5MixedShoresA6
public import SnarkBounds.CC5MixedShoresN

@[expose] public section


/-!
# Local shores of the CC5 mixed automaton

Assembles the chunked pole enumerations into `localShores poleA 4` and
`localShores poleN 4`. The active enumeration is split at depth six by
`enumAux_split`; each prefix chunk is checked by its own kernel computation
(`CC5MixedShoresA*`), and the neutral enumeration by `CC5MixedShoresN`.
-/

namespace SnarkBounds
namespace CC5MixedShores

open SnarkBounds.CC5MixedPole

/-- All active prefix-chunks, in depth-first order. -/
def shoreChunksA : List (Nat × List Nat) :=
  shoreChunkA0 ++ shoreChunkA1 ++ shoreChunkA2 ++ shoreChunkA3 ++ shoreChunkA4 ++ shoreChunkA5 ++ shoreChunkA6

/-- Active-pole local shores of boundary at most four, in enumeration order. -/
def shoreLeavesA : List Nat := (shoreChunksA.map Prod.snd).flatten

theorem flatMap_pairs (l : List (Nat × List Nat)) (f : Nat → List Nat)
    (h : ∀ q ∈ l, f q.1 = q.2) :
    (l.map Prod.fst).flatMap f = (l.map Prod.snd).flatten := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons, List.map_cons, List.flatMap_cons, List.flatten_cons,
      h q (by simp), ih (fun q' hq' => h q' (by simp [hq']))]

theorem enumAux_poleA_prefix : enumAux poleA 4 6 0 0 = shoreChunksA.map Prod.fst := by
  decide +kernel

/-- The active pole enumeration, assembled from the prefix chunks. -/
theorem localShores_poleA : localShores poleA 4 = shoreLeavesA := by
  have hsplit : localShores poleA 4 =
      (enumAux poleA 4 6 0 0).flatMap (fun p => enumAux poleA 4 19 6 p) := by
    have h := enumAux_split poleA 4 6 19 0 0
    simp only [Nat.zero_add] at h
    exact h
  rw [hsplit, enumAux_poleA_prefix]
  simp only [shoreChunksA, shoreLeavesA, List.map_append, List.flatMap_append,
    List.flatten_append]
  rw [flatMap_pairs _ _ shoreChunkA0_mem, flatMap_pairs _ _ shoreChunkA1_mem, flatMap_pairs _ _ shoreChunkA2_mem, flatMap_pairs _ _ shoreChunkA3_mem, flatMap_pairs _ _ shoreChunkA4_mem, flatMap_pairs _ _ shoreChunkA5_mem, flatMap_pairs _ _ shoreChunkA6_mem]

end CC5MixedShores
end SnarkBounds
