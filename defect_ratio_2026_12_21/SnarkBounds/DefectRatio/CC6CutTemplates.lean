module

public import SnarkBounds.DefectRatio.CC6Construction
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

/-- Links of a one-block template. A closure includes the three seam links. -/
def cc6OneCutLinks (L : CC6Letter) (closed : Bool) :
    List (Fin (cc6PoleSize L) × Fin (cc6PoleSize L)) :=
  cc6PoleLinkPairs L ++
    if closed then (List.finRange 3).map (fun j => (cc6Right L j, cc6Left L j)) else []

/-- The two ordered outer connectors of an open one-block template. -/
def cc6OneCutOwners (L : CC6Letter) (closed : Bool) : List (Fin (cc6PoleSize L)) :=
  if closed then [] else (List.finRange 3).map (cc6Left L) ++ (List.finRange 3).map (cc6Right L)

/-- Links of two blocks in consecutive order, with or without the closing seam. -/
def cc6TwoCutLinks (L R : CC6Letter) (closed : Bool) :
    List (Fin (cc6PoleSize L + cc6PoleSize R) × Fin (cc6PoleSize L + cc6PoleSize R)) :=
  (cc6PoleLinkPairs L).map (fun e => (Fin.castAdd _ e.1, Fin.castAdd _ e.2)) ++
    (cc6PoleLinkPairs R).map (fun e => (Fin.natAdd _ e.1, Fin.natAdd _ e.2)) ++
    (List.finRange 3).map (fun j => (Fin.castAdd _ (cc6Right L j), Fin.natAdd _ (cc6Left R j))) ++
    if closed then
      (List.finRange 3).map (fun j => (Fin.natAdd _ (cc6Right R j), Fin.castAdd _ (cc6Left L j)))
    else []

/-- The two ordered outer connectors of an open two-block template. -/
def cc6TwoCutOwners (L R : CC6Letter) (closed : Bool) : List (Fin (cc6PoleSize L + cc6PoleSize R)) :=
  if closed then [] else
    (List.finRange 3).map (fun j => Fin.castAdd _ (cc6Left L j)) ++
      (List.finRange 3).map (fun j => Fin.natAdd _ (cc6Right R j))

/-- Flatten two shores, preserving vertex order and block membership. -/
def cc6TwoCutShore {n m : Nat} (S : Finset (Fin n)) (T : Finset (Fin m)) : Finset (Fin (n + m)) :=
  (S.disjSum T).map finSumFinEquiv.toEmbedding

@[simp] theorem cc6TwoCutShore_mem_left {n m : Nat} (S : Finset (Fin n)) (T : Finset (Fin m))
    (v : Fin n) : Fin.castAdd m v ∈ cc6TwoCutShore S T ↔ v ∈ S := by
  rw [← finSumFinEquiv_apply_left]
  simp [cc6TwoCutShore]

@[simp] theorem cc6TwoCutShore_mem_right {n m : Nat} (S : Finset (Fin n)) (T : Finset (Fin m))
    (v : Fin m) : Fin.natAdd n v ∈ cc6TwoCutShore S T ↔ v ∈ T := by
  rw [← finSumFinEquiv_apply_right]
  simp [cc6TwoCutShore]

@[simp] theorem cc6TwoCutShore_card {n m : Nat} (S : Finset (Fin n)) (T : Finset (Fin m)) :
    (cc6TwoCutShore S T).card = S.card + T.card := by
  simp [cc6TwoCutShore]

theorem cc6TwoCutShore_compl_card {n m : Nat} (S : Finset (Fin n)) (T : Finset (Fin m)) :
    (univ \ cc6TwoCutShore S T).card = (univ \ S).card + (univ \ T).card := by
  simp only [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, cc6TwoCutShore_card]
  have hs : S.card ≤ n := by simpa using card_le_univ S
  have ht : T.card ≤ m := by simpa using card_le_univ T
  omega

/-- The exact number of crossing links and selected dangling edges in a template. -/
def cc6TemplateBoundary {n : Nat} (ends : List (Fin n × Fin n)) (owners : List (Fin n))
    (S : Finset (Fin n)) : Nat :=
  ends.countP (fun e => decide (e.1 ∈ S) != decide (e.2 ∈ S)) + owners.countP (fun v => v ∈ S)

/-- Number of selected terminal occurrences in an ordered connector. -/
def cc6ConnectorSelected {n : Nat} (term : Fin 3 → Fin n) (S : Finset (Fin n)) : Nat :=
  (List.finRange 3).countP (fun j => term j ∈ S)

/-- Number of crossing links between two ordered connectors. -/
def cc6ConnectorCrossing {n m : Nat} (a : Fin 3 → Fin n) (b : Fin 3 → Fin m)
    (S : Finset (Fin n)) (T : Finset (Fin m)) : Nat :=
  (List.finRange 3).countP (fun j => decide (a j ∈ S) != decide (b j ∈ T))

theorem cc6_one_template_boundary (L : CC6Letter) (closed : Bool) (S : Finset (Fin (cc6PoleSize L))) :
    cc6TemplateBoundary (cc6OneCutLinks L closed) (cc6OneCutOwners L closed) S =
      ((cc6PoleGraph L).edgeBoundary S).card +
        (if closed then cc6ConnectorCrossing (cc6Right L) (cc6Left L) S S
          else cc6ConnectorSelected (cc6Left L) S + cc6ConnectorSelected (cc6Right L) S) := by
  rw [cc6_poleBoundary_card_eq_countP]
  cases closed <;> simp [cc6TemplateBoundary, cc6OneCutLinks, cc6OneCutOwners, cc6ConnectorSelected,
    cc6ConnectorCrossing, List.countP_append, List.countP_map, Function.comp_def]

theorem cc6_two_template_boundary (L R : CC6Letter) (closed : Bool)
    (S : Finset (Fin (cc6PoleSize L))) (T : Finset (Fin (cc6PoleSize R))) :
    cc6TemplateBoundary (cc6TwoCutLinks L R closed) (cc6TwoCutOwners L R closed)
        (cc6TwoCutShore S T) =
      ((cc6PoleGraph L).edgeBoundary S).card + ((cc6PoleGraph R).edgeBoundary T).card +
        cc6ConnectorCrossing (cc6Right L) (cc6Left R) S T +
        (if closed then cc6ConnectorCrossing (cc6Right R) (cc6Left L) T S
          else cc6ConnectorSelected (cc6Left L) S + cc6ConnectorSelected (cc6Right R) T) := by
  rw [cc6_poleBoundary_card_eq_countP, cc6_poleBoundary_card_eq_countP]
  cases closed <;> simp [cc6TemplateBoundary, cc6TwoCutLinks, cc6TwoCutOwners, cc6ConnectorSelected,
    cc6ConnectorCrossing, List.countP_append, List.countP_map, Function.comp_def, Nat.add_assoc]

end SnarkBounds.DefectRatio
