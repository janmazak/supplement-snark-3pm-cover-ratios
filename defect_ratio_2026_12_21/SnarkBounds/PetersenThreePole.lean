module

public import SnarkBounds.PetersenPole
public import SnarkBounds.Boundary
public import SnarkBounds.MaskReflection
public import SnarkBounds.PetersenThreePole.Tables
public import SnarkBounds.PetersenThreePole.MaskChecks
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Cubic.Basic

@[expose] public section


namespace SnarkBounds

open SimpleGraph

lemma poleTerminal_injective : Function.Injective (poleTerminal : Fin 3 → Fin 9) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [poleTerminal]

lemma poleTerminal_trichotomy (j : Fin 3) :
    poleTerminal j = 0 ∨ poleTerminal j = 3 ∨ poleTerminal j = 4 := by
  fin_cases j <;> simp [poleTerminal]

/-- A fixed one-terminal pole matching for each of the three terminals. The
three choices together cover nine internal edges. -/
def oneTerminalPoleMatching (j : Fin 3) : PoleMatching :=
  if j = 0 then poleM1 else if j = 1 then poleM3 else poleM5

lemma oneTerminalPoleMatching_valid (j : Fin 3) :
    isPoleMatchingValid (oneTerminalPoleMatching j) = true := by
  revert j
  decide +kernel

lemma oneTerminalPoleMatching_terminals (j : Fin 3) :
    (oneTerminalPoleMatching j).terminals.toFinset = {poleTerminal j} := by
  revert j
  decide +kernel

lemma oneTerminalPoleMatching_incidence (j : Fin 3) (u : Fin 9) :
    ((oneTerminalPoleMatching j).edges.toFinset.filter (fun e => u ∈ e)).card =
      if u = poleTerminal j then 0 else 1 := by
  revert j u
  decide +kernel

lemma oneTerminalPoleMatchings_cover_nine :
    ((oneTerminalPoleMatching 0).edges.toFinset ∪
      (oneTerminalPoleMatching 1).edges.toFinset ∪
      (oneTerminalPoleMatching 2).edges.toFinset).card = 9 := by
  decide +kernel

/-- The Petersen 3-pole as a simple graph on its nine internal vertices. -/
def petersenThreePole : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel (fun u v => s(u, v) ∈ poleEdges.toFinset)

instance petersenThreePoleDecidableAdj : DecidableRel petersenThreePole.Adj := by
  intro x y
  change Decidable (x ≠ y ∧
    (s(x, y) ∈ poleEdges.toFinset ∨ s(y, x) ∈ poleEdges.toFinset))
  infer_instance

lemma petersenThreePole_order : Fintype.card (Fin 9) = 9 := by
  decide

lemma petersenThreePole_size : petersenThreePole.edgeFinset.card = 12 := by
  decide +kernel

lemma petersenThreePole_adj_iff :
    ∀ i j : Fin 9, petersenThreePole.Adj i j ↔ petersenAdjTbl i j = true := by
  decide +kernel

lemma petersenThreePole_incident_degree (u : Fin 9) :
    (SimpleGraph.incident petersenThreePole u).card =
      if u = 0 ∨ u = 3 ∨ u = 4 then 2 else 3 := by
  rw [MaskReflection.card_incident_eq_neighbours petersenThreePole petersenAdjTbl
    petersenThreePole_adj_iff u]
  revert u
  decide +kernel

/-- A fixed internal 5-cycle of the Petersen 3-pole. -/
def petersenThreePoleCycle5 : petersenThreePole.Walk (0 : Fin 9) 0 :=
  Walk.cons (u := 0) (v := 1) ((petersenThreePole_adj_iff 0 1).2 (by decide))
  (Walk.cons (u := 1) (v := 6) ((petersenThreePole_adj_iff 1 6).2 (by decide))
  (Walk.cons (u := 6) (v := 8) ((petersenThreePole_adj_iff 6 8).2 (by decide))
  (Walk.cons (u := 8) (v := 5) ((petersenThreePole_adj_iff 8 5).2 (by decide))
  (Walk.cons (u := 5) (v := 0) ((petersenThreePole_adj_iff 5 0).2 (by decide)) Walk.nil))))

lemma petersenThreePoleCycle5_isCycle : petersenThreePoleCycle5.IsCycle := by
  refine ⟨⟨⟨by decide⟩, fun h => by contradiction⟩, by decide⟩

lemma petersenThreePoleCycle5_length : petersenThreePoleCycle5.length = 5 := by
  simp [petersenThreePoleCycle5]

lemma oneTerminalPoleMatching_edges_subset (j : Fin 3) :
    (oneTerminalPoleMatching j).edges.toFinset ⊆ petersenThreePole.edgeFinset := by
  revert j
  decide +kernel

def cappedPetersenEdges : List (Sym2 (Fin 10)) :=
  poleEdges.map (Sym2.map liftFin9) ++
    [s(9, liftFin9 0), s(9, liftFin9 3), s(9, liftFin9 4)]

def cappedPetersen : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel (fun u v => s(u, v) ∈ cappedPetersenEdges.toFinset)

instance cappedPetersenDecidableAdj : DecidableRel cappedPetersen.Adj := by
  intro u v
  change Decidable (u ≠ v ∧
    (s(u, v) ∈ cappedPetersenEdges.toFinset ∨
      s(v, u) ∈ cappedPetersenEdges.toFinset))
  infer_instance

lemma cappedPetersen_adj_iff :
    ∀ i j : Fin 10, cappedPetersen.Adj i j ↔ cappedAdjTbl i j = true := by
  decide +kernel

lemma cappedPetersen_three_edge_connected :
    EdgeBoundaryAtLeast cappedPetersen 3 := by
  change ∀ X : Finset (Fin 10), X.Nonempty -> (Finset.univ \ X).Nonempty ->
    3 ≤ (SimpleGraph.edgeBoundary cappedPetersen X).card
  refine (MaskReflection.forall_finset_iff_mask (fun X : Finset (Fin 10) =>
    X.Nonempty -> (Finset.univ \ X).Nonempty -> 3 ≤ (SimpleGraph.edgeBoundary cappedPetersen X).card)).2
    fun m hm => ?_
  intro hX hXc
  rw [MaskReflection.card_boundary_eq_pairs cappedPetersen cappedAdjTbl cappedPetersen_adj_iff]
  exact cappedPetersen_three_edge_connected_mask m hm hX hXc

lemma cappedPetersen_partial_pole_cut :
    ∀ Y : Finset (Fin 9), 0 < Y.card -> Y.card < 9 ->
      ∀ deletedOnShore : Bool,
        3 ≤ (SimpleGraph.edgeBoundary cappedPetersen (cappedPoleShore Y deletedOnShore)).card := by
  have hall := (MaskReflection.forall_finset_iff_mask (fun Y : Finset (Fin 9) =>
    ∀ d : Bool, 0 < Y.card -> Y.card < 9 ->
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (cappedPoleShore Y d)).card)).2
    (fun m hm => cappedPetersen_partial_pole_cut_mask m hm)
  intro Y hY0 hY9 d
  rw [MaskReflection.card_boundary_eq_pairs cappedPetersen cappedAdjTbl cappedPetersen_adj_iff]
  exact hall Y d hY0 hY9

lemma petersenPoleTerminals_card : petersenPoleTerminals.card = 3 := by
  decide

lemma inter_petersenPoleTerminals_card_le (Y : Finset (Fin 9)) :
    (Y ∩ petersenPoleTerminals).card ≤ 3 := by
  have h := Finset.card_le_card (Finset.inter_subset_right : Y ∩ petersenPoleTerminals ⊆ petersenPoleTerminals)
  rw [petersenPoleTerminals_card] at h
  exact h

/-- Every nontrivially split Petersen 3-pole contributes at least two
crossing internal edges. -/
lemma petersenThreePole_partial_boundary_two :
    ∀ Y : Finset (Fin 9), 0 < Y.card -> Y.card < 9 ->
      2 ≤ (SimpleGraph.edgeBoundary petersenThreePole Y).card := by
  refine (MaskReflection.forall_finset_iff_mask _).2 fun m hm => ?_
  rw [MaskReflection.card_boundary_eq_pairs petersenThreePole petersenAdjTbl
    petersenThreePole_adj_iff]
  exact petersenThreePole_partial_boundary_two_mask m hm

/-- For a split Petersen 3-pole, the number of terminals on the minority side
is at most the number of crossing internal edges. It follows from the bound of two
crossing edges, since `min t (3 - t) ≤ 1` for `t ≤ 3`. -/
lemma petersenThreePole_minority_terminal_le_internal_boundary :
    ∀ Y : Finset (Fin 9), 0 < Y.card -> Y.card < 9 ->
      let t := (Y ∩ petersenPoleTerminals).card
      min t (3 - t) ≤ (SimpleGraph.edgeBoundary petersenThreePole Y).card := by
  intro Y hY0 hY9
  dsimp only
  exact le_trans (min_le_iff.mpr (by have := inter_petersenPoleTerminals_card_le Y; omega))
    (petersenThreePole_partial_boundary_two Y hY0 hY9)

lemma petersenThreePole_minority_terminal_le_internal_boundary_all :
    ∀ Y : Finset (Fin 9),
      let t := (Y ∩ petersenPoleTerminals).card
      min t (3 - t) ≤ (SimpleGraph.edgeBoundary petersenThreePole Y).card := by
  intro Y
  dsimp only
  by_cases hY0 : 0 < Y.card
  · by_cases hY9 : Y.card < 9
    · exact petersenThreePole_minority_terminal_le_internal_boundary Y hY0 hY9
    · have hYu : Y = Finset.univ := Finset.eq_univ_of_card Y (by
        have h := Finset.card_le_univ Y
        rw [Fintype.card_fin] at h ⊢
        omega)
      subst hYu
      simp [Finset.univ_inter, petersenPoleTerminals_card]
  · have hY : Y = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hY
    simp

/-- Capping opposite a partial shore counts one additional crossing edge for
each terminal in that shore. -/
lemma petersenThreePole_partial_boundary_plus_terminals_three :
    ∀ Y : Finset (Fin 9), 0 < Y.card -> Y.card < 9 ->
      3 ≤ (SimpleGraph.edgeBoundary petersenThreePole Y).card +
        (Y ∩ petersenPoleTerminals).card := by
  refine (MaskReflection.forall_finset_iff_mask _).2 fun m hm => ?_
  rw [MaskReflection.card_boundary_eq_pairs petersenThreePole petersenAdjTbl
    petersenThreePole_adj_iff]
  exact petersenThreePole_partial_boundary_plus_terminals_three_mask m hm

lemma petersenPoleTerminals_majority_complement :
    ∀ Y : Finset (Fin 9),
      (2 ≤ (((Finset.univ \ Y) ∩ petersenPoleTerminals).card)) ↔
        ¬2 ≤ (Y ∩ petersenPoleTerminals).card := by
  refine (MaskReflection.forall_finset_iff_mask _).2 fun m hm => ?_
  exact petersenPoleTerminals_majority_complement_mask m hm

/-- The number of terminals disagreeing with the majority-terminal side is
the smaller of the two terminal counts. -/
lemma petersenPole_terminal_disagreement_count :
    ∀ Y : Finset (Fin 9),
      let t := (Y ∩ petersenPoleTerminals).card
      ((Finset.univ : Finset (Fin 3)).filter (fun j =>
        decide ((poleTerminal j ∈ Y) ↔ ¬ 2 ≤ t))).card = min t (3 - t) := by
  refine (MaskReflection.forall_finset_iff_mask _).2 fun m hm => ?_
  exact petersenPole_terminal_disagreement_count_mask m hm

end SnarkBounds
