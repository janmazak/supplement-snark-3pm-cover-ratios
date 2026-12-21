module

public import SnarkBounds.PetersenThreePole.Tables
public import SnarkBounds.PetersenThreePole.PoleTwoBlocks0
public import SnarkBounds.PetersenThreePole.PoleTwoBlocks1
public import SnarkBounds.PetersenThreePole.PoleTerminalBlocks0
public import SnarkBounds.PetersenThreePole.PoleTerminalBlocks1
public import SnarkBounds.PetersenThreePole.CappedPoleBlocks0
public import SnarkBounds.PetersenThreePole.CappedPoleBlocks1
public import SnarkBounds.PetersenThreePole.CappedEdgeBlocks0
public import SnarkBounds.PetersenThreePole.CappedEdgeBlocks1
public import SnarkBounds.PetersenThreePole.CappedEdgeBlocks2
public import SnarkBounds.PetersenThreePole.CappedEdgeBlocks3
public import Mathlib.Tactic.IntervalCases

@[expose] public section


/-!
Bitmask checks for the Petersen 3-pole and the capped Petersen graph. Each `_mask` statement is assembled by `mask_of_blocks` from the block declarations of the `*Blocks*` modules.
-/

namespace SnarkBounds

open SimpleGraph

/-- Mask checks behind the Petersen 3-pole cut lemmas. -/
theorem petersenThreePole_partial_boundary_two_mask :
    ∀ m, m < 2 ^ 9 → 0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      2 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card :=
  mask_of_blocks (n := 16) (by norm_num) fun k hk => by
    interval_cases k
    exacts [petersenThreePole_partial_boundary_two_block00, petersenThreePole_partial_boundary_two_block01, petersenThreePole_partial_boundary_two_block02, petersenThreePole_partial_boundary_two_block03, petersenThreePole_partial_boundary_two_block04, petersenThreePole_partial_boundary_two_block05, petersenThreePole_partial_boundary_two_block06, petersenThreePole_partial_boundary_two_block07, petersenThreePole_partial_boundary_two_block08, petersenThreePole_partial_boundary_two_block09, petersenThreePole_partial_boundary_two_block10, petersenThreePole_partial_boundary_two_block11, petersenThreePole_partial_boundary_two_block12, petersenThreePole_partial_boundary_two_block13, petersenThreePole_partial_boundary_two_block14, petersenThreePole_partial_boundary_two_block15]

/-- Mask checks behind the Petersen 3-pole cut lemmas. -/
theorem petersenThreePole_partial_boundary_plus_terminals_three_mask :
    ∀ m, m < 2 ^ 9 → 0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card +
        (MaskReflection.maskFinset 9 m ∩ petersenPoleTerminals).card :=
  mask_of_blocks (n := 16) (by norm_num) fun k hk => by
    interval_cases k
    exacts [petersenThreePole_partial_boundary_plus_terminals_three_block00, petersenThreePole_partial_boundary_plus_terminals_three_block01, petersenThreePole_partial_boundary_plus_terminals_three_block02, petersenThreePole_partial_boundary_plus_terminals_three_block03, petersenThreePole_partial_boundary_plus_terminals_three_block04, petersenThreePole_partial_boundary_plus_terminals_three_block05, petersenThreePole_partial_boundary_plus_terminals_three_block06, petersenThreePole_partial_boundary_plus_terminals_three_block07, petersenThreePole_partial_boundary_plus_terminals_three_block08, petersenThreePole_partial_boundary_plus_terminals_three_block09, petersenThreePole_partial_boundary_plus_terminals_three_block10, petersenThreePole_partial_boundary_plus_terminals_three_block11, petersenThreePole_partial_boundary_plus_terminals_three_block12, petersenThreePole_partial_boundary_plus_terminals_three_block13, petersenThreePole_partial_boundary_plus_terminals_three_block14, petersenThreePole_partial_boundary_plus_terminals_three_block15]

/-- Mask checks behind the Petersen 3-pole cut lemmas. -/
theorem cappedPetersen_partial_pole_cut_mask :
    ∀ m, m < 2 ^ 9 → ∀ d : Bool, 0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl
        (cappedPoleShore (MaskReflection.maskFinset 9 m) d)).card :=
  mask_of_blocks (n := 16) (by norm_num) fun k hk => by
    interval_cases k
    exacts [cappedPetersen_partial_pole_cut_block00, cappedPetersen_partial_pole_cut_block01, cappedPetersen_partial_pole_cut_block02, cappedPetersen_partial_pole_cut_block03, cappedPetersen_partial_pole_cut_block04, cappedPetersen_partial_pole_cut_block05, cappedPetersen_partial_pole_cut_block06, cappedPetersen_partial_pole_cut_block07, cappedPetersen_partial_pole_cut_block08, cappedPetersen_partial_pole_cut_block09, cappedPetersen_partial_pole_cut_block10, cappedPetersen_partial_pole_cut_block11, cappedPetersen_partial_pole_cut_block12, cappedPetersen_partial_pole_cut_block13, cappedPetersen_partial_pole_cut_block14, cappedPetersen_partial_pole_cut_block15]

/-- Mask checks behind the Petersen 3-pole cut lemmas. -/
theorem cappedPetersen_three_edge_connected_mask :
    ∀ m, m < 2 ^ 10 → (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card :=
  mask_of_blocks (n := 32) (by norm_num) fun k hk => by
    interval_cases k
    exacts [cappedPetersen_three_edge_connected_block00, cappedPetersen_three_edge_connected_block01, cappedPetersen_three_edge_connected_block02, cappedPetersen_three_edge_connected_block03, cappedPetersen_three_edge_connected_block04, cappedPetersen_three_edge_connected_block05, cappedPetersen_three_edge_connected_block06, cappedPetersen_three_edge_connected_block07, cappedPetersen_three_edge_connected_block08, cappedPetersen_three_edge_connected_block09, cappedPetersen_three_edge_connected_block10, cappedPetersen_three_edge_connected_block11, cappedPetersen_three_edge_connected_block12, cappedPetersen_three_edge_connected_block13, cappedPetersen_three_edge_connected_block14, cappedPetersen_three_edge_connected_block15, cappedPetersen_three_edge_connected_block16, cappedPetersen_three_edge_connected_block17, cappedPetersen_three_edge_connected_block18, cappedPetersen_three_edge_connected_block19, cappedPetersen_three_edge_connected_block20, cappedPetersen_three_edge_connected_block21, cappedPetersen_three_edge_connected_block22, cappedPetersen_three_edge_connected_block23, cappedPetersen_three_edge_connected_block24, cappedPetersen_three_edge_connected_block25, cappedPetersen_three_edge_connected_block26, cappedPetersen_three_edge_connected_block27, cappedPetersen_three_edge_connected_block28, cappedPetersen_three_edge_connected_block29, cappedPetersen_three_edge_connected_block30, cappedPetersen_three_edge_connected_block31]

/-- Mask checks behind the Petersen 3-pole terminal lemmas. -/
theorem petersenPoleTerminals_majority_complement_mask :
    ∀ m, m < 2 ^ 9 →
      (2 ≤ (((Finset.univ \ MaskReflection.maskFinset 9 m) ∩ petersenPoleTerminals).card) ↔
        ¬2 ≤ (MaskReflection.maskFinset 9 m ∩ petersenPoleTerminals).card) := by
  decide +kernel

/-- Mask checks behind the Petersen 3-pole terminal lemmas. -/
theorem petersenPole_terminal_disagreement_count_mask :
    ∀ m, m < 2 ^ 9 →
      let t := (MaskReflection.maskFinset 9 m ∩ petersenPoleTerminals).card
      ((Finset.univ : Finset (Fin 3)).filter (fun j =>
        decide ((poleTerminal j ∈ MaskReflection.maskFinset 9 m) ↔ ¬ 2 ≤ t))).card =
        min t (3 - t) := by
  decide +kernel

end SnarkBounds
