module

public import SnarkBounds.CC5Dilution
public import Cubic.Matching.External.Edmonds
public import SnarkBounds.CC5Construction
public import SnarkBounds.CC5MatchingBase
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section


/-!
# Attaining matchings for the CC5 dilution

This leaf module promotes the stored tight active and neutral paths
to three raw edge sets for `cc5DilutionGraph x y t`.
It proves edge membership, degree-1 incidence (perfect matching),
and union cardinality (covered count).
Written ASCII-only.
-/

namespace SnarkBounds

open SimpleGraph Finset

inductive CC5ActiveTemplateEdge
  | internal (side : CC5Side) (u v : DVertexCC5)
  | rung
  | lane (l : Fin 4)
  deriving DecidableEq, Fintype, Repr

inductive CC5NeutralTemplateEdge
  | internal (side : CC5Side) (u v : NVertexCC5)
  | rung
  | lane (l : Fin 4)
  deriving DecidableEq, Fintype, Repr

def cc5ActiveTemplateEdges (j : Fin 3) (r : Fin 4) : List CC5ActiveTemplateEdge :=
  match j, r with
  | 0, 0 => [.internal .A 9 14, .internal .A 11 15, .internal .A 12 10, .internal .A 0 7, .internal .A 1 6, .internal .A 3 5, .internal .A 4 8, .internal .A 13 16, .internal .A 17 21, .internal .A 19 24, .internal .A 20 18, .internal .B 9 14, .internal .B 11 15, .internal .B 12 10, .internal .B 0 7, .internal .B 1 6, .internal .B 3 5, .internal .B 4 8, .internal .B 13 16, .internal .B 17 21, .internal .B 19 24, .internal .B 20 18, .lane 1, .lane 2]
  | 0, 1 => [.internal .A 10 11, .internal .A 12 14, .internal .A 0 1, .internal .A 2 5, .internal .A 3 4, .internal .A 6 8, .internal .A 7 9, .internal .A 13 16, .internal .A 15 19, .internal .A 17 22, .internal .A 20 18, .internal .A 21 24, .internal .B 10 13, .internal .B 11 15, .internal .B 12 14, .internal .B 0 1, .internal .B 2 6, .internal .B 3 5, .internal .B 4 8, .internal .B 7 9, .internal .B 16 17, .internal .B 18 22, .internal .B 19 24, .internal .B 20 21]
  | 0, 2 => [.internal .A 9 14, .internal .A 11 15, .internal .A 12 10, .internal .A 1 3, .internal .A 2 6, .internal .A 4 8, .internal .A 5 7, .internal .A 13 16, .internal .A 17 22, .internal .A 18 19, .internal .A 20 23, .internal .A 21 24, .internal .B 9 13, .internal .B 10 11, .internal .B 12 14, .internal .B 1 3, .internal .B 2 6, .internal .B 4 8, .internal .B 5 7, .internal .B 15 19, .internal .B 16 23, .internal .B 17 22, .internal .B 20 18, .internal .B 21 24, .lane 0, .lane 3]
  | 0, 3 => [.internal .A 10 13, .internal .A 11 15, .internal .A 12 14, .internal .A 1 6, .internal .A 3 5, .internal .A 4 8, .internal .A 7 9, .internal .A 16 23, .internal .A 17 21, .internal .A 19 24, .internal .A 20 18, .internal .B 10 13, .internal .B 11 15, .internal .B 12 14, .internal .B 1 6, .internal .B 3 5, .internal .B 4 8, .internal .B 7 9, .internal .B 16 23, .internal .B 17 21, .internal .B 19 24, .internal .B 20 18, .lane 0, .lane 1, .lane 2, .lane 3]
  | 1, 0 => [.internal .A 9 14, .internal .A 10 13, .internal .A 0 1, .internal .A 2 6, .internal .A 3 4, .internal .A 5 7, .internal .A 15 19, .internal .A 8 11, .internal .A 16 17, .internal .A 18 22, .internal .A 20 23, .internal .A 21 24, .internal .B 9 14, .internal .B 10 13, .internal .B 0 1, .internal .B 2 6, .internal .B 3 4, .internal .B 5 7, .internal .B 15 19, .internal .B 8 11, .internal .B 16 17, .internal .B 18 22, .internal .B 20 23, .internal .B 21 24, .rung]
  | 1, 1 => [.internal .A 9 14, .internal .A 11 15, .internal .A 12 10, .internal .A 0 7, .internal .A 1 6, .internal .A 3 5, .internal .A 4 8, .internal .A 13 16, .internal .A 17 21, .internal .A 18 22, .internal .A 19 24, .internal .A 20 23, .internal .B 12 10, .internal .B 14 15, .internal .B 1 6, .internal .B 2 5, .internal .B 3 4, .internal .B 7 9, .internal .B 13 16, .internal .B 8 11, .internal .B 17 22, .internal .B 18 19, .internal .B 20 23, .internal .B 21 24, .lane 1, .lane 3]
  | 1, 2 => [.internal .A 10 13, .internal .A 12 14, .internal .A 0 1, .internal .A 2 6, .internal .A 3 5, .internal .A 7 9, .internal .A 15 19, .internal .A 8 11, .internal .A 4 24, .internal .A 16 23, .internal .A 17 21, .internal .A 20 18, .internal .B 10 13, .internal .B 11 15, .internal .B 12 14, .internal .B 0 1, .internal .B 2 5, .internal .B 3 4, .internal .B 6 8, .internal .B 7 9, .internal .B 16 17, .internal .B 18 22, .internal .B 19 24, .internal .B 20 21]
  | 1, 3 => [.internal .A 9 14, .internal .A 10 13, .internal .A 0 1, .internal .A 2 6, .internal .A 3 4, .internal .A 5 7, .internal .A 15 19, .internal .A 8 11, .internal .A 16 17, .internal .A 18 22, .internal .A 20 23, .internal .A 21 24, .internal .B 9 14, .internal .B 10 13, .internal .B 0 1, .internal .B 2 6, .internal .B 3 4, .internal .B 5 7, .internal .B 15 19, .internal .B 8 11, .internal .B 16 17, .internal .B 18 22, .internal .B 20 23, .internal .B 21 24, .rung]
  | 2, 0 => [.internal .A 9 13, .internal .A 10 11, .internal .A 14 15, .internal .A 0 7, .internal .A 1 3, .internal .A 2 5, .internal .A 6 8, .internal .A 4 24, .internal .A 16 23, .internal .A 17 22, .internal .A 18 19, .internal .A 20 21, .internal .B 9 13, .internal .B 10 11, .internal .B 14 15, .internal .B 0 7, .internal .B 1 3, .internal .B 2 5, .internal .B 6 8, .internal .B 4 24, .internal .B 16 23, .internal .B 17 22, .internal .B 18 19, .internal .B 20 21, .rung]
  | 2, 1 => [.internal .A 9 13, .internal .A 12 10, .internal .A 14 15, .internal .A 1 3, .internal .A 2 6, .internal .A 5 7, .internal .A 8 11, .internal .A 4 24, .internal .A 16 23, .internal .A 17 22, .internal .A 18 19, .internal .A 20 21, .internal .B 9 13, .internal .B 10 11, .internal .B 12 14, .internal .B 0 7, .internal .B 1 3, .internal .B 2 5, .internal .B 6 8, .internal .B 15 19, .internal .B 4 24, .internal .B 16 23, .internal .B 17 21, .internal .B 20 18, .lane 0, .lane 2]
  | 2, 2 => [.internal .A 9 13, .internal .A 12 10, .internal .A 14 15, .internal .A 0 7, .internal .A 1 6, .internal .A 2 5, .internal .A 3 4, .internal .A 8 11, .internal .A 16 17, .internal .A 18 22, .internal .A 19 24, .internal .A 20 21, .internal .B 9 14, .internal .B 12 10, .internal .B 0 7, .internal .B 1 6, .internal .B 3 5, .internal .B 13 16, .internal .B 15 19, .internal .B 8 11, .internal .B 4 24, .internal .B 17 21, .internal .B 18 22, .internal .B 20 23]
  | 2, 3 => [.internal .A 9 13, .internal .A 10 11, .internal .A 14 15, .internal .A 0 7, .internal .A 1 3, .internal .A 2 5, .internal .A 6 8, .internal .A 4 24, .internal .A 16 23, .internal .A 17 22, .internal .A 18 19, .internal .A 20 21, .internal .B 9 13, .internal .B 10 11, .internal .B 14 15, .internal .B 0 7, .internal .B 1 3, .internal .B 2 5, .internal .B 6 8, .internal .B 4 24, .internal .B 16 23, .internal .B 17 22, .internal .B 18 19, .internal .B 20 21, .rung]

def cc5NeutralTemplateEdges (j : Fin 3) (r : Fin 2) : List CC5NeutralTemplateEdge :=
  match j, r with
  | 0, 0 => [.internal .A 1 6, .internal .A 3 5, .internal .B 0 5, .internal .B 3 6, .lane 1, .lane 3]
  | 0, 1 => [.internal .A 3 5, .internal .A 4 6, .internal .B 2 5, .internal .B 3 6, .lane 0, .lane 1, .lane 2, .lane 3]
  | 1, 0 => [.internal .A 0 5, .internal .A 2 4, .internal .A 3 6, .internal .B 1 6, .internal .B 2 4, .internal .B 3 5, .lane 0, .lane 2]
  | 1, 1 => [.internal .A 0 1, .internal .A 2 5, .internal .A 3 6, .internal .B 0 1, .internal .B 3 5, .internal .B 4 6]
  | 2, 0 => [.internal .A 0 1, .internal .A 2 5, .internal .A 4 6, .internal .B 0 1, .internal .B 2 5, .internal .B 4 6, .rung]
  | 2, 1 => [.internal .A 0 5, .internal .A 1 6, .internal .A 2 4, .internal .B 0 5, .internal .B 1 6, .internal .B 2 4, .rung]


def CC5ActiveTemplateEdge.isValid : CC5ActiveTemplateEdge -> Bool
  | .internal _side u v => decide (s(u, v) ∈ dInternalEdges)
  | .rung => true
  | .lane _ => true

def CC5NeutralTemplateEdge.isValid : CC5NeutralTemplateEdge -> Bool
  | .internal _side u v => decide (s(u, v) ∈ nInternalEdges)
  | .rung => true
  | .lane _ => true

lemma cc5ActiveTemplateEdge_valid (j : Fin 3) (r : Fin 4) (e : CC5ActiveTemplateEdge)
    (he : e ∈ cc5ActiveTemplateEdges j r) : e.isValid = true := by
  have hall : (cc5ActiveTemplateEdges j r).all CC5ActiveTemplateEdge.isValid = true := by
    fin_cases j <;> fin_cases r <;> rfl
  exact List.all_eq_true.mp hall e he

lemma cc5NeutralTemplateEdge_valid (j : Fin 3) (r : Fin 2) (e : CC5NeutralTemplateEdge)
    (he : e ∈ cc5NeutralTemplateEdges j r) : e.isValid = true := by
  have hall : (cc5NeutralTemplateEdges j r).all CC5NeutralTemplateEdge.isValid = true := by
    fin_cases j <;> fin_cases r <;> rfl
  exact List.all_eq_true.mp hall e he

lemma cc5ActiveTemplate_union_card (r : Fin 4) :
    ((cc5ActiveTemplateEdges 0 r).toFinset ∪
     (cc5ActiveTemplateEdges 1 r).toFinset ∪
     (cc5ActiveTemplateEdges 2 r).toFinset).card =
      match r with
      | 0 => 69
      | 1 => 70
      | 2 => 68
      | 3 => 71 := by
  set_option maxRecDepth 8000 in
  fin_cases r <;> decide

lemma cc5NeutralTemplate_union_card (r : Fin 2) :
    ((cc5NeutralTemplateEdges 0 r).toFinset ∪
     (cc5NeutralTemplateEdges 1 r).toFinset ∪
     (cc5NeutralTemplateEdges 2 r).toFinset).card = 21 := by
  fin_cases r <;> decide

def cc5ActiveOwnIncB (e : CC5ActiveTemplateEdge) (side : CC5Side) (u : DVertexCC5) : Bool :=
  match e with
  | .internal s' a b => side == s' && (u == a || u == b)
  | .rung => u == dTerminalVertex .w
  | .lane 0 => side == .A && u == dTerminalVertex .u
  | .lane 1 => side == .A && u == dTerminalVertex .v
  | .lane 2 => side == .B && u == dTerminalVertex .y
  | .lane 3 => side == .B && u == dTerminalVertex .u

def cc5ActiveLandIncB (e : CC5ActiveTemplateEdge) (side : CC5Side) (u : DVertexCC5) : Bool :=
  match e with
  | .lane 0 => side == .B && u == dTerminalVertex .v
  | .lane 1 => side == .B && u == dTerminalVertex .x
  | .lane 2 => side == .A && u == dTerminalVertex .x
  | .lane 3 => side == .A && u == dTerminalVertex .y
  | _ => false

def cc5NeutralOwnIncB (e : CC5NeutralTemplateEdge) (side : CC5Side) (u : NVertexCC5) : Bool :=
  match e with
  | .internal s' a b => side == s' && (u == a || u == b)
  | .rung => u == nTerminalVertex .w
  | .lane 0 => side == .A && u == nTerminalVertex .u
  | .lane 1 => side == .A && u == nTerminalVertex .v
  | .lane 2 => side == .B && u == nTerminalVertex .y
  | .lane 3 => side == .B && u == nTerminalVertex .u

def cc5NeutralLandIncB (e : CC5NeutralTemplateEdge) (side : CC5Side) (u : NVertexCC5) : Bool :=
  match e with
  | .lane 0 => side == .B && u == nTerminalVertex .v
  | .lane 1 => side == .B && u == nTerminalVertex .x
  | .lane 2 => side == .A && u == nTerminalVertex .x
  | .lane 3 => side == .A && u == nTerminalVertex .y
  | _ => false

def cc5ActiveOwnIncCount (j : Fin 3) (r : Fin 4) (side : CC5Side) (u : DVertexCC5) : Nat :=
  ((cc5ActiveTemplateEdges j r).toFinset.filter (fun e => cc5ActiveOwnIncB e side u = true)).card

def cc5ActiveLandIncCount (j : Fin 3) (r : Fin 4) (side : CC5Side) (u : DVertexCC5) : Nat :=
  ((cc5ActiveTemplateEdges j r).toFinset.filter (fun e => cc5ActiveLandIncB e side u = true)).card

def cc5NeutralOwnIncCount (j : Fin 3) (r : Fin 2) (side : CC5Side) (u : NVertexCC5) : Nat :=
  ((cc5NeutralTemplateEdges j r).toFinset.filter (fun e => cc5NeutralOwnIncB e side u = true)).card

def cc5NeutralLandIncCount (j : Fin 3) (r : Fin 2) (side : CC5Side) (u : NVertexCC5) : Nat :=
  ((cc5NeutralTemplateEdges j r).toFinset.filter (fun e => cc5NeutralLandIncB e side u = true)).card

def neutralToActiveLandIncB (e : CC5NeutralTemplateEdge) (side : CC5Side) (u : DVertexCC5) : Bool :=
  match e with
  | .lane 0 => side == .B && u == dTerminalVertex .v
  | .lane 1 => side == .B && u == dTerminalVertex .x
  | .lane 2 => side == .A && u == dTerminalVertex .x
  | .lane 3 => side == .A && u == dTerminalVertex .y
  | _ => false

def activeToNeutralLandIncB (e : CC5ActiveTemplateEdge) (side : CC5Side) (u : NVertexCC5) : Bool :=
  match e with
  | .lane 0 => side == .B && u == nTerminalVertex .v
  | .lane 1 => side == .B && u == nTerminalVertex .x
  | .lane 2 => side == .A && u == nTerminalVertex .x
  | .lane 3 => side == .A && u == nTerminalVertex .y
  | _ => false

def neutralToActiveLandIncCount (j : Fin 3) (r : Fin 2) (side : CC5Side) (u : DVertexCC5) : Nat :=
  ((cc5NeutralTemplateEdges j r).toFinset.filter (fun e => neutralToActiveLandIncB e side u = true)).card

def activeToNeutralLandIncCount (j : Fin 3) (r : Fin 4) (side : CC5Side) (u : NVertexCC5) : Nat :=
  ((cc5ActiveTemplateEdges j r).toFinset.filter (fun e => activeToNeutralLandIncB e side u = true)).card

lemma cc5_active_internal_incidence (j : Fin 3) (r : Fin 3) (side : CC5Side) (u : DVertexCC5) :
    cc5ActiveOwnIncCount j (r.castSucc + 1) side u + cc5ActiveLandIncCount j r.castSucc side u = 1 := by
  revert j r side u
  decide

lemma cc5_active_wrap_incidence (j : Fin 3) (side : CC5Side) (u : DVertexCC5) :
    cc5ActiveOwnIncCount j 0 side u + cc5ActiveLandIncCount j 3 side u = 1 := by
  revert j side u
  decide

lemma cc5_neutral_to_active_incidence (j : Fin 3) (side : CC5Side) (u : DVertexCC5) :
    cc5ActiveOwnIncCount j 0 side u + neutralToActiveLandIncCount j 1 side u = 1 := by
  revert j side u
  decide

lemma cc5_neutral_internal_incidence (j : Fin 3) (side : CC5Side) (u : NVertexCC5) :
    cc5NeutralOwnIncCount j 1 side u + cc5NeutralLandIncCount j 0 side u = 1 := by
  revert j side u
  decide

lemma cc5_neutral_wrap_incidence (j : Fin 3) (side : CC5Side) (u : NVertexCC5) :
    cc5NeutralOwnIncCount j 0 side u + cc5NeutralLandIncCount j 1 side u = 1 := by
  revert j side u
  decide

lemma cc5_active_to_neutral_incidence (j : Fin 3) (side : CC5Side) (u : NVertexCC5) :
    cc5NeutralOwnIncCount j 0 side u + activeToNeutralLandIncCount j 3 side u = 1 := by
  revert j side u
  decide

def cc5DilutionLaneEdge (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    Sym2 (CC5DilutionVertex x y t) :=
  let nxt := cc5DilutionNext x y t c
  let k := cc5DilutionWord x y t c
  let k' := cc5DilutionWord x y t nxt
  match l with
  | 0 => s(⟨c, .A, cc5DilutionTerminal k .u⟩, ⟨nxt, .B, cc5DilutionTerminal k' .v⟩)
  | 1 => s(⟨c, .A, cc5DilutionTerminal k .v⟩, ⟨nxt, .B, cc5DilutionTerminal k' .x⟩)
  | 2 => s(⟨c, .B, cc5DilutionTerminal k .y⟩, ⟨nxt, .A, cc5DilutionTerminal k' .x⟩)
  | 3 => s(⟨c, .B, cc5DilutionTerminal k .u⟩, ⟨nxt, .A, cc5DilutionTerminal k' .y⟩)

def cc5DilutionRungEdge (x y t : Nat) (c : Fin (cc5DilutionColumnCount x y t)) :
    Sym2 (CC5DilutionVertex x y t) :=
  let k := cc5DilutionWord x y t c
  s(⟨c, .A, cc5DilutionTerminal k .w⟩, ⟨c, .B, cc5DilutionTerminal k .w⟩)

def realizeActiveEdge (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .active)
    (e : CC5ActiveTemplateEdge) : Sym2 (CC5DilutionVertex x y t) :=
  match e with
  | .internal side u v =>
      s(⟨c, side, cc5DilutionActiveCast hk u⟩, ⟨c, side, cc5DilutionActiveCast hk v⟩)
  | .rung => cc5DilutionRungEdge x y t c
  | .lane l => cc5DilutionLaneEdge x y t c l

def realizeNeutralEdge (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral)
    (e : CC5NeutralTemplateEdge) : Sym2 (CC5DilutionVertex x y t) :=
  match e with
  | .internal side u v =>
      s(⟨c, side, cc5DilutionNeutralCast hk u⟩, ⟨c, side, cc5DilutionNeutralCast hk v⟩)
  | .rung => cc5DilutionRungEdge x y t c
  | .lane l => cc5DilutionLaneEdge x y t c l

def cc5ActiveColPhase (x y t : Nat) (c : Fin (cc5DilutionColumnCount x y t)) : Fin 4 :=
  ⟨c.val % 4, Nat.mod_lt _ (by decide)⟩

def cc5NeutralColPhase (x y t : Nat) (c : Fin (cc5DilutionColumnCount x y t)) : Fin 2 :=
  ⟨(c.val - 4 * t * x) % 2, Nat.mod_lt _ (by decide)⟩

def cc5DilutionColEdges (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (j : Fin 3) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  if h : c.val < 4 * t * x then
    have hk : cc5DilutionWord x y t c = .active := by
      dsimp [cc5DilutionWord]; rw [ite_eq_left h]
    let r := cc5ActiveColPhase x y t c
    ((cc5ActiveTemplateEdges j r).toFinset).image (realizeActiveEdge x y t c hk)
  else
    have hk : cc5DilutionWord x y t c = .neutral := by
      dsimp [cc5DilutionWord]; rw [ite_eq_right h]
    let s := cc5NeutralColPhase x y t c
    ((cc5NeutralTemplateEdges j s).toFinset).image (realizeNeutralEdge x y t c hk)

noncomputable def cc5DilutionAttainingEdgeSetOfTables
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) (j : Fin 3) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  haveI : NeZero (cc5DilutionColumnCount x y t) :=
    ⟨Nat.ne_of_gt (cc5DilutionColumnCount_pos x y t hx ht)⟩
  Finset.univ.biUnion (fun c => cc5DilutionColEdges x y t c j)


lemma realizeActiveEdge_mem_edgeFinset (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .active)
    (e : CC5ActiveTemplateEdge) (he : e.isValid = true) :
    realizeActiveEdge x y t c hk e ∈ (cc5DilutionGraph x y t).edgeFinset := by
  rw [mem_edgeFinset]
  cases e with
  | internal side u v =>
    dsimp [realizeActiveEdge]
    rw [mem_edgeSet, cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
    dsimp [CC5ActiveTemplateEdge.isValid] at he
    have he_adj : dGraph.Adj u v := by
      rw [dGraph_adj_iff]
      exact of_decide_eq_true he
    have hne : (⟨c, side, cc5DilutionActiveCast hk u⟩ : CC5DilutionVertex x y t) ≠
        ⟨c, side, cc5DilutionActiveCast hk v⟩ := by
      intro h
      have hpair : (side, cc5DilutionActiveCast hk u) = (side, cc5DilutionActiveCast hk v) :=
        eq_of_heq (PSigma.mk.inj h).2
      have hu_eq_v := cc5DilutionActiveCast_injective hk (congrArg Prod.snd hpair)
      exact he_adj.ne hu_eq_v
    refine ⟨hne, Or.inl (Or.inl ?_)⟩
    refine ⟨c, side, cc5DilutionActiveCast hk u, cc5DilutionActiveCast hk v, rfl, rfl, ?_⟩
    exact cc5DilutionActiveCast_adj hk he_adj
  | rung =>
    dsimp [realizeActiveEdge, cc5DilutionRungEdge]
    rw [mem_edgeSet, cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
    have hne : (⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ : CC5DilutionVertex x y t) ≠
        ⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ := by
      intro h; have := cc5DilutionSide_eq_of_eq h; contradiction
    refine ⟨hne, Or.inl (Or.inr ⟨c, Or.inl ⟨rfl, rfl⟩⟩)⟩
  | lane l =>
    dsimp [realizeActiveEdge]
    fin_cases l <;> dsimp [cc5DilutionLaneEdge] <;> rw [mem_edgeSet, cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
    · refine ⟨fun h => by have := cc5DilutionSide_eq_of_eq h; contradiction, Or.inl (Or.inr ⟨c, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)⟩
    · refine ⟨fun h => by have := cc5DilutionSide_eq_of_eq h; contradiction, Or.inl (Or.inr ⟨c, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩)⟩
    · refine ⟨fun h => by have := cc5DilutionSide_eq_of_eq h; contradiction, Or.inl (Or.inr ⟨c, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩)⟩
    · refine ⟨fun h => by have := cc5DilutionSide_eq_of_eq h; contradiction, Or.inl (Or.inr ⟨c, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))⟩)⟩

lemma realizeNeutralEdge_mem_edgeFinset (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral)
    (e : CC5NeutralTemplateEdge) (he : e.isValid = true) :
    realizeNeutralEdge x y t c hk e ∈ (cc5DilutionGraph x y t).edgeFinset := by
  rw [mem_edgeFinset]
  cases e with
  | internal side u v =>
    dsimp [realizeNeutralEdge]
    rw [mem_edgeSet, cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
    dsimp [CC5NeutralTemplateEdge.isValid] at he
    have he_adj : nGraphCC5.Adj u v := by
      dsimp [nGraphCC5, Cubic.GraphData.graphOfEdgeFinset]
      rw [SimpleGraph.fromRel_adj]
      have hmem : s(u, v) ∈ nInternalEdges := of_decide_eq_true he
      have hne_uv : u ≠ v := by
        rintro rfl
        have hloop : s(u, u) ∉ nInternalEdges := by revert u; decide
        exact hloop hmem
      exact ⟨hne_uv, Or.inl hmem⟩
    have hne : (⟨c, side, cc5DilutionNeutralCast hk u⟩ : CC5DilutionVertex x y t) ≠
        ⟨c, side, cc5DilutionNeutralCast hk v⟩ := by
      intro h
      have hpair : (side, cc5DilutionNeutralCast hk u) = (side, cc5DilutionNeutralCast hk v) :=
        eq_of_heq (PSigma.mk.inj h).2
      have hu_eq_v := cc5DilutionNeutralCast_injective hk (congrArg Prod.snd hpair)
      exact he_adj.ne hu_eq_v
    refine ⟨hne, Or.inl (Or.inl ?_)⟩
    refine ⟨c, side, cc5DilutionNeutralCast hk u, cc5DilutionNeutralCast hk v, rfl, rfl, ?_⟩
    exact cc5DilutionNeutralCast_adj hk he_adj
  | rung =>
    dsimp [realizeNeutralEdge, cc5DilutionRungEdge]
    rw [mem_edgeSet, cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
    have hne : (⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ : CC5DilutionVertex x y t) ≠
        ⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ := by
      intro h; have := cc5DilutionSide_eq_of_eq h; contradiction
    refine ⟨hne, Or.inl (Or.inr ⟨c, Or.inl ⟨rfl, rfl⟩⟩)⟩
  | lane l =>
    dsimp [realizeNeutralEdge]
    fin_cases l <;> dsimp [cc5DilutionLaneEdge] <;> rw [mem_edgeSet, cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
    · refine ⟨fun h => by have := cc5DilutionSide_eq_of_eq h; contradiction, Or.inl (Or.inr ⟨c, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)⟩
    · refine ⟨fun h => by have := cc5DilutionSide_eq_of_eq h; contradiction, Or.inl (Or.inr ⟨c, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩)⟩
    · refine ⟨fun h => by have := cc5DilutionSide_eq_of_eq h; contradiction, Or.inl (Or.inr ⟨c, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩)⟩
    · refine ⟨fun h => by have := cc5DilutionSide_eq_of_eq h; contradiction, Or.inl (Or.inr ⟨c, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))⟩)⟩

lemma cc5DilutionColEdges_subset (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (j : Fin 3) :
    cc5DilutionColEdges x y t c j ⊆ (cc5DilutionGraph x y t).edgeFinset := by
  intro e he
  dsimp [cc5DilutionColEdges] at he
  split_ifs at he with h
  · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
    have he0_valid := cc5ActiveTemplateEdge_valid j (cc5ActiveColPhase x y t c) e0 (List.mem_toFinset.mp he0)
    exact realizeActiveEdge_mem_edgeFinset x y t c _ e0 he0_valid
  · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
    have he0_valid := cc5NeutralTemplateEdge_valid j (cc5NeutralColPhase x y t c) e0 (List.mem_toFinset.mp he0)
    exact realizeNeutralEdge_mem_edgeFinset x y t c _ e0 he0_valid

lemma cc5DilutionAttainingEdgeSetOfTables_subset (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (j : Fin 3) :
    cc5DilutionAttainingEdgeSetOfTables x y t hx ht j ⊆ (cc5DilutionGraph x y t).edgeFinset := by
  have : NeZero (cc5DilutionColumnCount x y t) :=
    ⟨Nat.ne_of_gt (cc5DilutionColumnCount_pos x y t hx ht)⟩
  intro e he
  rw [cc5DilutionAttainingEdgeSetOfTables, Finset.mem_biUnion] at he
  obtain ⟨c, -, hc⟩ := he
  exact cc5DilutionColEdges_subset x y t c j hc

lemma realizeActiveEdge_endpoints (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .active)
    (e : CC5ActiveTemplateEdge) (v : CC5DilutionVertex x y t)
    (hv : v ∈ realizeActiveEdge x y t c hk e) :
    v.1 = c ∨ v.1 = cc5DilutionNext x y t c := by
  cases e with
  | internal side u w =>
    dsimp [realizeActiveEdge] at hv
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> exact Or.inl rfl
  | rung =>
    dsimp [realizeActiveEdge, cc5DilutionRungEdge] at hv
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> exact Or.inl rfl
  | lane l =>
    dsimp [realizeActiveEdge] at hv
    fin_cases l <;> dsimp [cc5DilutionLaneEdge] at hv <;> rw [Sym2.mem_iff] at hv <;>
      rcases hv with rfl | rfl <;> (try exact Or.inl rfl) <;> (try exact Or.inr rfl)

lemma realizeNeutralEdge_endpoints (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral)
    (e : CC5NeutralTemplateEdge) (v : CC5DilutionVertex x y t)
    (hv : v ∈ realizeNeutralEdge x y t c hk e) :
    v.1 = c ∨ v.1 = cc5DilutionNext x y t c := by
  cases e with
  | internal side u w =>
    dsimp [realizeNeutralEdge] at hv
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> exact Or.inl rfl
  | rung =>
    dsimp [realizeNeutralEdge, cc5DilutionRungEdge] at hv
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> exact Or.inl rfl
  | lane l =>
    dsimp [realizeNeutralEdge] at hv
    fin_cases l <;> dsimp [cc5DilutionLaneEdge] at hv <;> rw [Sym2.mem_iff] at hv <;>
      rcases hv with rfl | rfl <;> (try exact Or.inl rfl) <;> (try exact Or.inr rfl)

lemma cc5DilutionColEdges_endpoints (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (j : Fin 3)
    (e : Sym2 (CC5DilutionVertex x y t)) (he : e ∈ cc5DilutionColEdges x y t c j)
    (v : CC5DilutionVertex x y t) (hv : v ∈ e) :
    v.1 = c ∨ v.1 = cc5DilutionNext x y t c := by
  dsimp [cc5DilutionColEdges] at he
  split_ifs at he with h
  · obtain ⟨e0, -, rfl⟩ := Finset.mem_image.mp he
    exact realizeActiveEdge_endpoints x y t c _ e0 v hv
  · obtain ⟨e0, -, rfl⟩ := Finset.mem_image.mp he
    exact realizeNeutralEdge_endpoints x y t c _ e0 v hv




/-! Attempt to close the two gaps in `CC5AttainingTables.lean`.
This file only adds new declarations; it does not edit tracked files. -/

-- Generic transport of filtered-image cards (same as `cc4Att_image_filter_card`).
lemma cc5Attempt_image_filter_card {A : Type*} {B : Type*}
    [DecidableEq B] {f : A -> B} {s : Finset A} {q : B -> Prop}
    [DecidablePred q] (hinj : Set.InjOn f s) :
    ((s.image f).filter q).card = (s.filter fun x => q (f x)).card := by
  have h : (s.image f).filter q = (s.filter fun x => q (f x)).image f := by
    ext e
    constructor
    · intro he
      have hfilt := Finset.mem_filter.mp he
      have himg := Finset.mem_image.mp (And.left hfilt)
      obtain ⟨a, ha_mem, hae⟩ := himg
      refine Finset.mem_image.mpr ⟨a, ?_, hae⟩
      refine Finset.mem_filter.mpr ⟨ha_mem, ?_⟩
      rw [hae]
      exact And.right hfilt
    · intro he
      have himg := Finset.mem_image.mp he
      obtain ⟨a, ha, hae⟩ := himg
      have hfilt := Finset.mem_filter.mp ha
      subst hae
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨a, hfilt.1, rfl⟩, hfilt.2⟩
  have hinj' : Set.InjOn f (s.filter fun x => q (f x)) := by
    intro a ha b hb hab
    exact hinj (Finset.mem_coe.mpr (Finset.mem_filter.mp ha).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1) hab
  rw [h, Finset.card_image_of_injOn hinj']

lemma cc5Attempt_NeZero (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    NeZero (cc5DilutionColumnCount x y t) :=
  ⟨Nat.ne_of_gt (cc5DilutionColumnCount_pos x y t hx ht)⟩

lemma cc5Attempt_N_ge_four (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    4 ≤ cc5DilutionColumnCount x y t := by
  have h4t : 4 ≤ 4 * t := by
    have h := Nat.mul_le_mul_left 4 ht
    simpa using h
  have h4tx : 4 * t ≤ 4 * t * x := by
    have h := Nat.mul_le_mul_left (4 * t) hx
    simpa using h
  dsimp [cc5DilutionColumnCount]
  omega

lemma cc5Attempt_Next_eq_add (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (i : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionNext x y t i = i + 1 := by
  apply Fin.ext
  simp [cc5DilutionNext, Fin.val_add]

lemma cc5Attempt_Next_injective (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)] :
    Function.Injective (cc5DilutionNext x y t) := by
  intro a b hab
  have ha := cc5DilutionPrev_next x y t a
  have hb := cc5DilutionPrev_next x y t b
  rw [hab] at ha
  rw [← ha, hb]

lemma cc5Attempt_Next_ne_self (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (i : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionNext x y t i ≠ i := by
  have hN := cc5Attempt_N_ge_four x y t hx ht
  rw [cc5Attempt_Next_eq_add]
  intro h
  have h2 := congrArg Fin.val h
  simp only [Fin.val_add, Fin.val_one'] at h2
  have hlt : i.val < cc5DilutionColumnCount x y t := i.isLt
  have h1mod : 1 % cc5DilutionColumnCount x y t = 1 :=
    Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at h2
  by_cases hlt1 : i.val + 1 < cc5DilutionColumnCount x y t
  · rw [Nat.mod_eq_of_lt hlt1] at h2
    omega
  · have heq : i.val + 1 = cc5DilutionColumnCount x y t := by omega
    rw [heq, Nat.mod_self] at h2
    omega

-- Next applied to an explicit value: `(k+1) % N`.
lemma cc5Attempt_Next_mk (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (k : Nat) (hk : k < cc5DilutionColumnCount x y t) :
    cc5DilutionNext x y t ⟨k, hk⟩ = ⟨(k + 1) % cc5DilutionColumnCount x y t,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩ := by
  apply Fin.ext
  simp [cc5DilutionNext]

-- Predecessor values via injectivity of Next.
lemma cc5Attempt_Prev_of_pos (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hpos : 0 < c.val) :
    cc5DilutionPrev x y t c = ⟨c.val - 1, by have _h := c.isLt; omega⟩ := by
  have hEq : cc5DilutionNext x y t (cc5DilutionPrev x y t c) =
      cc5DilutionNext x y t ⟨c.val - 1, by have h := c.isLt; omega⟩ := by
    rw [cc5DilutionNext_prev]
    have hmk := cc5Attempt_Next_mk x y t (c.val - 1) (by have h := c.isLt; omega)
    rw [hmk]
    apply Fin.ext
    show c.val = (c.val - 1 + 1) % cc5DilutionColumnCount x y t
    have hmod : (c.val - 1 + 1) % cc5DilutionColumnCount x y t = c.val := by
      have h1 : c.val - 1 + 1 = c.val := by omega
      rw [h1]
      exact Nat.mod_eq_of_lt c.isLt
    rw [hmod]
  exact cc5Attempt_Next_injective x y t hEq

lemma cc5Attempt_Prev_of_zero (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hz : c.val = 0) :
    cc5DilutionPrev x y t c =
      ⟨cc5DilutionColumnCount x y t - 1,
        by have _h := Nat.pos_of_ne_zero (NeZero.ne (cc5DilutionColumnCount x y t)); omega⟩ := by
  have hEq : cc5DilutionNext x y t (cc5DilutionPrev x y t c) =
      cc5DilutionNext x y t ⟨cc5DilutionColumnCount x y t - 1,
        by have h := Nat.pos_of_ne_zero (NeZero.ne (cc5DilutionColumnCount x y t)); omega⟩ := by
    rw [cc5DilutionNext_prev]
    have hmk := cc5Attempt_Next_mk x y t (cc5DilutionColumnCount x y t - 1)
      (by have h := Nat.pos_of_ne_zero (NeZero.ne (cc5DilutionColumnCount x y t)); omega)
    rw [hmk]
    have hmod : (cc5DilutionColumnCount x y t - 1 + 1) %
        cc5DilutionColumnCount x y t = 0 := by
      have hpos := Nat.pos_of_ne_zero (NeZero.ne (cc5DilutionColumnCount x y t))
      have h1 : cc5DilutionColumnCount x y t - 1 + 1 = cc5DilutionColumnCount x y t := by
        omega
      rw [h1, Nat.mod_self]
    apply Fin.ext
    show c.val = (cc5DilutionColumnCount x y t - 1 + 1) % cc5DilutionColumnCount x y t
    rw [hmod, hz]
  exact cc5Attempt_Next_injective x y t hEq

lemma cc5Attempt_no_two_cycle (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (i : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionNext x y t (cc5DilutionNext x y t i) ≠ i := by
  have hN := cc5Attempt_N_ge_four x y t hx ht
  rw [cc5Attempt_Next_eq_add, cc5Attempt_Next_eq_add]
  intro h
  have h2 := congrArg Fin.val h
  simp only [Fin.val_add, Fin.val_one'] at h2
  have hlt : i.val < cc5DilutionColumnCount x y t := i.isLt
  have h1mod : 1 % cc5DilutionColumnCount x y t = 1 :=
    Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at h2
  -- h2 : ((i.val + 1) % N + 1) % N = i.val; case split on i.val + 1 < N
  by_cases h1 : i.val + 1 < cc5DilutionColumnCount x y t
  · rw [Nat.mod_eq_of_lt h1] at h2
    by_cases h2lt : i.val + 1 + 1 < cc5DilutionColumnCount x y t
    · rw [Nat.mod_eq_of_lt h2lt] at h2
      omega
    · have heq : i.val + 1 + 1 = cc5DilutionColumnCount x y t := by omega
      rw [heq, Nat.mod_self] at h2
      omega
  · have heq1 : i.val + 1 = cc5DilutionColumnCount x y t := by omega
    rw [heq1, Nat.mod_self] at h2
    -- h2 : (0 + 1) % N = i.val
    have h01 : (0 + 1) % cc5DilutionColumnCount x y t = 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [h01] at h2
    omega

lemma cc5Attempt_word_active_iff (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionWord x y t c = .active ↔ c.val < 4 * t * x := by
  dsimp [cc5DilutionWord]
  split_ifs with h <;> simp_all

lemma cc5Attempt_word_neutral_iff (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionWord x y t c = .neutral ↔ ¬ c.val < 4 * t * x := by
  dsimp [cc5DilutionWord]
  split_ifs with h <;> simp_all

lemma cc5Attempt_activeCast_surjective (k : CC5DilutionKind) (hk : k = .active) :
    Function.Surjective (cc5DilutionActiveCast hk) := by
  subst hk
  intro u
  exact ⟨u, rfl⟩

lemma cc5Attempt_neutralCast_surjective (k : CC5DilutionKind) (hk : k = .neutral) :
    Function.Surjective (cc5DilutionNeutralCast hk) := by
  subst hk
  intro u
  exact ⟨u, rfl⟩

-- Start data of the four lanes (active terminals).
def cc5AttemptActiveLaneStart (l : Fin 4) : CC5Side × DVertexCC5 :=
  match l with
  | 0 => (.A, dTerminalVertex .u)
  | 1 => (.A, dTerminalVertex .v)
  | 2 => (.B, dTerminalVertex .y)
  | 3 => (.B, dTerminalVertex .u)

-- Start data of the four lanes (neutral terminals).
def cc5AttemptNeutralLaneStart (l : Fin 4) : CC5Side × NVertexCC5 :=
  match l with
  | 0 => (.A, nTerminalVertex .u)
  | 1 => (.A, nTerminalVertex .v)
  | 2 => (.B, nTerminalVertex .y)
  | 3 => (.B, nTerminalVertex .u)

lemma cc5AttemptActiveLaneStart_injective :
    Function.Injective cc5AttemptActiveLaneStart := by
  decide

lemma cc5AttemptNeutralLaneStart_injective :
    Function.Injective cc5AttemptNeutralLaneStart := by
  decide

-- Own-column membership for active realizations.
lemma cc5Attempt_ownActive_mem_base (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .active)
    (e : CC5ActiveTemplateEdge) (side : CC5Side) (u : DVertexCC5) :
    (⟨c, side, cc5DilutionActiveCast hk u⟩ : CC5DilutionVertex x y t) ∈
      realizeActiveEdge x y t c hk e ↔
      cc5ActiveOwnIncB e side u = true := by
  have hnext : cc5DilutionNext x y t c ≠ c := cc5Attempt_Next_ne_self x y t hx ht c
  cases e with
  | internal s' a b =>
    dsimp only [realizeActiveEdge, cc5ActiveOwnIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · have hpair := eq_of_heq (PSigma.mk.inj h).2
        have hs : side = s' := congrArg Prod.fst hpair
        have hu : u = a :=
          cc5DilutionActiveCast_injective hk (congrArg Prod.snd hpair)
        simp [hs, hu]
      · have hpair := eq_of_heq (PSigma.mk.inj h).2
        have hs : side = s' := congrArg Prod.fst hpair
        have hu : u = b :=
          cc5DilutionActiveCast_injective hk (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hs, hu⟩ := h
      rcases hu with hu | hu
      · refine Or.inl ?_
        simp [eq_of_beq hs, eq_of_beq hu]
      · refine Or.inr ?_
        simp [eq_of_beq hs, eq_of_beq hu]
  | rung =>
    have hrw : cc5DilutionRungEdge x y t c =
        s((⟨c, .A, cc5DilutionActiveCast hk (dTerminalVertex .w)⟩ :
            CC5DilutionVertex x y t),
          (⟨c, .B, cc5DilutionActiveCast hk (dTerminalVertex .w)⟩ :
            CC5DilutionVertex x y t)) := by
      dsimp only [cc5DilutionRungEdge]
      rw [← cc5DilutionActiveCast_terminal hk .w]
    dsimp only [realizeActiveEdge, cc5ActiveOwnIncB]
    rw [hrw, Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · have hpair := eq_of_heq (PSigma.mk.inj h).2
        have hu : u = dTerminalVertex .w :=
          cc5DilutionActiveCast_injective hk (congrArg Prod.snd hpair)
        simp [hu]
      · have hpair := eq_of_heq (PSigma.mk.inj h).2
        have hu : u = dTerminalVertex .w :=
          cc5DilutionActiveCast_injective hk (congrArg Prod.snd hpair)
        simp [hu]
    · intro h
      have hu : u = dTerminalVertex .w := eq_of_beq h
      fin_cases side
      · refine Or.inl ?_
        simp [hu]
      · refine Or.inr ?_
        simp [hu]
  | lane l =>
    dsimp only [realizeActiveEdge, cc5ActiveOwnIncB]
    fin_cases l <;> dsimp only [cc5DilutionLaneEdge] <;> rw [Sym2.mem_iff] <;>
      constructor
    · rintro (h | h)
      · have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .u =
            cc5DilutionActiveCast hk (dTerminalVertex .u) :=
          (cc5DilutionActiveCast_terminal hk .u).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .A := congrArg Prod.fst hpair
        have hu : u = dTerminalVertex .u :=
          cc5DilutionActiveCast_injective hk (congrArg Prod.snd hpair)
        simp [hs, hu]
      · have hcol : c = cc5DilutionNext x y t c := congrArg PSigma.fst h
        exact absurd hcol hnext.symm
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inl ?_
      have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .u =
          cc5DilutionActiveCast hk (dTerminalVertex .u) :=
        (cc5DilutionActiveCast_terminal hk .u).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .v =
            cc5DilutionActiveCast hk (dTerminalVertex .v) :=
          (cc5DilutionActiveCast_terminal hk .v).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .A := congrArg Prod.fst hpair
        have hu : u = dTerminalVertex .v :=
          cc5DilutionActiveCast_injective hk (congrArg Prod.snd hpair)
        simp [hs, hu]
      · have hcol : c = cc5DilutionNext x y t c := congrArg PSigma.fst h
        exact absurd hcol hnext.symm
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inl ?_
      have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .v =
          cc5DilutionActiveCast hk (dTerminalVertex .v) :=
        (cc5DilutionActiveCast_terminal hk .v).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .y =
            cc5DilutionActiveCast hk (dTerminalVertex .y) :=
          (cc5DilutionActiveCast_terminal hk .y).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .B := congrArg Prod.fst hpair
        have hu : u = dTerminalVertex .y :=
          cc5DilutionActiveCast_injective hk (congrArg Prod.snd hpair)
        simp [hs, hu]
      · have hcol : c = cc5DilutionNext x y t c := congrArg PSigma.fst h
        exact absurd hcol hnext.symm
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inl ?_
      have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .y =
          cc5DilutionActiveCast hk (dTerminalVertex .y) :=
        (cc5DilutionActiveCast_terminal hk .y).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .u =
            cc5DilutionActiveCast hk (dTerminalVertex .u) :=
          (cc5DilutionActiveCast_terminal hk .u).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .B := congrArg Prod.fst hpair
        have hu : u = dTerminalVertex .u :=
          cc5DilutionActiveCast_injective hk (congrArg Prod.snd hpair)
        simp [hs, hu]
      · have hcol : c = cc5DilutionNext x y t c := congrArg PSigma.fst h
        exact absurd hcol hnext.symm
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inl ?_
      have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .u =
          cc5DilutionActiveCast hk (dTerminalVertex .u) :=
        (cc5DilutionActiveCast_terminal hk .u).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]

-- Own-column membership for neutral realizations.
lemma cc5Attempt_ownNeutral_mem_base (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral)
    (e : CC5NeutralTemplateEdge) (side : CC5Side) (u : NVertexCC5) :
    (⟨c, side, cc5DilutionNeutralCast hk u⟩ : CC5DilutionVertex x y t) ∈
      realizeNeutralEdge x y t c hk e ↔
      cc5NeutralOwnIncB e side u = true := by
  have hnext : cc5DilutionNext x y t c ≠ c := cc5Attempt_Next_ne_self x y t hx ht c
  cases e with
  | internal s' a b =>
    dsimp only [realizeNeutralEdge, cc5NeutralOwnIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · have hpair := eq_of_heq (PSigma.mk.inj h).2
        have hs : side = s' := congrArg Prod.fst hpair
        have hu : u = a :=
          cc5DilutionNeutralCast_injective hk (congrArg Prod.snd hpair)
        simp [hs, hu]
      · have hpair := eq_of_heq (PSigma.mk.inj h).2
        have hs : side = s' := congrArg Prod.fst hpair
        have hu : u = b :=
          cc5DilutionNeutralCast_injective hk (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hs, hu⟩ := h
      rcases hu with hu | hu
      · refine Or.inl ?_
        simp [eq_of_beq hs, eq_of_beq hu]
      · refine Or.inr ?_
        simp [eq_of_beq hs, eq_of_beq hu]
  | rung =>
    have hrw : cc5DilutionRungEdge x y t c =
        s((⟨c, .A, cc5DilutionNeutralCast hk (nTerminalVertex .w)⟩ :
            CC5DilutionVertex x y t),
          (⟨c, .B, cc5DilutionNeutralCast hk (nTerminalVertex .w)⟩ :
            CC5DilutionVertex x y t)) := by
      dsimp only [cc5DilutionRungEdge]
      rw [← cc5DilutionNeutralCast_terminal hk .w]
    dsimp only [realizeNeutralEdge, cc5NeutralOwnIncB]
    rw [hrw, Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · have hpair := eq_of_heq (PSigma.mk.inj h).2
        have hu : u = nTerminalVertex .w :=
          cc5DilutionNeutralCast_injective hk (congrArg Prod.snd hpair)
        simp [hu]
      · have hpair := eq_of_heq (PSigma.mk.inj h).2
        have hu : u = nTerminalVertex .w :=
          cc5DilutionNeutralCast_injective hk (congrArg Prod.snd hpair)
        simp [hu]
    · intro h
      have hu : u = nTerminalVertex .w := eq_of_beq h
      fin_cases side
      · refine Or.inl ?_
        simp [hu]
      · refine Or.inr ?_
        simp [hu]
  | lane l =>
    dsimp only [realizeNeutralEdge, cc5NeutralOwnIncB]
    fin_cases l <;> dsimp only [cc5DilutionLaneEdge] <;> rw [Sym2.mem_iff] <;>
      constructor
    · rintro (h | h)
      · have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .u =
            cc5DilutionNeutralCast hk (nTerminalVertex .u) :=
          (cc5DilutionNeutralCast_terminal hk .u).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .A := congrArg Prod.fst hpair
        have hu : u = nTerminalVertex .u :=
          cc5DilutionNeutralCast_injective hk (congrArg Prod.snd hpair)
        simp [hs, hu]
      · have hcol : c = cc5DilutionNext x y t c := congrArg PSigma.fst h
        exact absurd hcol hnext.symm
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inl ?_
      have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .u =
          cc5DilutionNeutralCast hk (nTerminalVertex .u) :=
        (cc5DilutionNeutralCast_terminal hk .u).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .v =
            cc5DilutionNeutralCast hk (nTerminalVertex .v) :=
          (cc5DilutionNeutralCast_terminal hk .v).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .A := congrArg Prod.fst hpair
        have hu : u = nTerminalVertex .v :=
          cc5DilutionNeutralCast_injective hk (congrArg Prod.snd hpair)
        simp [hs, hu]
      · have hcol : c = cc5DilutionNext x y t c := congrArg PSigma.fst h
        exact absurd hcol hnext.symm
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inl ?_
      have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .v =
          cc5DilutionNeutralCast hk (nTerminalVertex .v) :=
        (cc5DilutionNeutralCast_terminal hk .v).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .y =
            cc5DilutionNeutralCast hk (nTerminalVertex .y) :=
          (cc5DilutionNeutralCast_terminal hk .y).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .B := congrArg Prod.fst hpair
        have hu : u = nTerminalVertex .y :=
          cc5DilutionNeutralCast_injective hk (congrArg Prod.snd hpair)
        simp [hs, hu]
      · have hcol : c = cc5DilutionNext x y t c := congrArg PSigma.fst h
        exact absurd hcol hnext.symm
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inl ?_
      have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .y =
          cc5DilutionNeutralCast hk (nTerminalVertex .y) :=
        (cc5DilutionNeutralCast_terminal hk .y).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .u =
            cc5DilutionNeutralCast hk (nTerminalVertex .u) :=
          (cc5DilutionNeutralCast_terminal hk .u).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .B := congrArg Prod.fst hpair
        have hu : u = nTerminalVertex .u :=
          cc5DilutionNeutralCast_injective hk (congrArg Prod.snd hpair)
        simp [hs, hu]
      · have hcol : c = cc5DilutionNext x y t c := congrArg PSigma.fst h
        exact absurd hcol hnext.symm
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inl ?_
      have hT : cc5DilutionTerminal (cc5DilutionWord x y t c) .u =
          cc5DilutionNeutralCast hk (nTerminalVertex .u) :=
        (cc5DilutionNeutralCast_terminal hk .u).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]

-- Landing membership: active realization at `c` seen from `Next c` (active target).
lemma cc5Attempt_landActiveFromActive_mem_base (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .active)
    (hk' : cc5DilutionWord x y t (cc5DilutionNext x y t c) = .active)
    (e : CC5ActiveTemplateEdge) (side : CC5Side) (u : DVertexCC5) :
    (⟨cc5DilutionNext x y t c, side, cc5DilutionActiveCast hk' u⟩ :
      CC5DilutionVertex x y t) ∈
      realizeActiveEdge x y t c hk e ↔
      cc5ActiveLandIncB e side u = true := by
  have hnext : cc5DilutionNext x y t c ≠ c := cc5Attempt_Next_ne_self x y t hx ht c
  cases e with
  | internal s' a b =>
    dsimp only [realizeActiveEdge, cc5ActiveLandIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
    · intro h
      exact absurd h (by simp)
  | rung =>
    dsimp only [realizeActiveEdge, cc5DilutionRungEdge, cc5ActiveLandIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
    · intro h
      exact absurd h (by simp)
  | lane l =>
    dsimp only [realizeActiveEdge, cc5ActiveLandIncB]
    fin_cases l <;> dsimp only [cc5DilutionLaneEdge] <;> rw [Sym2.mem_iff] <;>
      constructor
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .v =
            cc5DilutionActiveCast hk' (dTerminalVertex .v) :=
          (cc5DilutionActiveCast_terminal hk' .v).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .B := congrArg Prod.fst hpair
        have hu : u = dTerminalVertex .v :=
          cc5DilutionActiveCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .v =
            cc5DilutionActiveCast hk' (dTerminalVertex .v) :=
          (cc5DilutionActiveCast_terminal hk' .v).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionActiveCast hk' (dTerminalVertex .x) :=
          (cc5DilutionActiveCast_terminal hk' .x).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .B := congrArg Prod.fst hpair
        have hu : u = dTerminalVertex .x :=
          cc5DilutionActiveCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionActiveCast hk' (dTerminalVertex .x) :=
          (cc5DilutionActiveCast_terminal hk' .x).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionActiveCast hk' (dTerminalVertex .x) :=
          (cc5DilutionActiveCast_terminal hk' .x).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .A := congrArg Prod.fst hpair
        have hu : u = dTerminalVertex .x :=
          cc5DilutionActiveCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionActiveCast hk' (dTerminalVertex .x) :=
          (cc5DilutionActiveCast_terminal hk' .x).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .y =
            cc5DilutionActiveCast hk' (dTerminalVertex .y) :=
          (cc5DilutionActiveCast_terminal hk' .y).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .A := congrArg Prod.fst hpair
        have hu : u = dTerminalVertex .y :=
          cc5DilutionActiveCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .y =
            cc5DilutionActiveCast hk' (dTerminalVertex .y) :=
          (cc5DilutionActiveCast_terminal hk' .y).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]

-- Landing membership: active realization at `c` seen from `Next c` (neutral target).
lemma cc5Attempt_landNeutralFromActive_mem_base (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .active)
    (hk' : cc5DilutionWord x y t (cc5DilutionNext x y t c) = .neutral)
    (e : CC5ActiveTemplateEdge) (side : CC5Side) (u : NVertexCC5) :
    (⟨cc5DilutionNext x y t c, side, cc5DilutionNeutralCast hk' u⟩ :
      CC5DilutionVertex x y t) ∈
      realizeActiveEdge x y t c hk e ↔
      activeToNeutralLandIncB e side u = true := by
  have hnext : cc5DilutionNext x y t c ≠ c := cc5Attempt_Next_ne_self x y t hx ht c
  cases e with
  | internal s' a b =>
    dsimp only [realizeActiveEdge, activeToNeutralLandIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
    · intro h
      exact absurd h (by simp)
  | rung =>
    dsimp only [realizeActiveEdge, cc5DilutionRungEdge, activeToNeutralLandIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
    · intro h
      exact absurd h (by simp)
  | lane l =>
    dsimp only [realizeActiveEdge, activeToNeutralLandIncB]
    fin_cases l <;> dsimp only [cc5DilutionLaneEdge] <;> rw [Sym2.mem_iff] <;>
      constructor
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .v =
            cc5DilutionNeutralCast hk' (nTerminalVertex .v) :=
          (cc5DilutionNeutralCast_terminal hk' .v).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .B := congrArg Prod.fst hpair
        have hu : u = nTerminalVertex .v :=
          cc5DilutionNeutralCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .v =
            cc5DilutionNeutralCast hk' (nTerminalVertex .v) :=
          (cc5DilutionNeutralCast_terminal hk' .v).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionNeutralCast hk' (nTerminalVertex .x) :=
          (cc5DilutionNeutralCast_terminal hk' .x).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .B := congrArg Prod.fst hpair
        have hu : u = nTerminalVertex .x :=
          cc5DilutionNeutralCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionNeutralCast hk' (nTerminalVertex .x) :=
          (cc5DilutionNeutralCast_terminal hk' .x).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionNeutralCast hk' (nTerminalVertex .x) :=
          (cc5DilutionNeutralCast_terminal hk' .x).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .A := congrArg Prod.fst hpair
        have hu : u = nTerminalVertex .x :=
          cc5DilutionNeutralCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionNeutralCast hk' (nTerminalVertex .x) :=
          (cc5DilutionNeutralCast_terminal hk' .x).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .y =
            cc5DilutionNeutralCast hk' (nTerminalVertex .y) :=
          (cc5DilutionNeutralCast_terminal hk' .y).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .A := congrArg Prod.fst hpair
        have hu : u = nTerminalVertex .y :=
          cc5DilutionNeutralCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .y =
            cc5DilutionNeutralCast hk' (nTerminalVertex .y) :=
          (cc5DilutionNeutralCast_terminal hk' .y).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]

-- Landing membership: neutral realization at `c` seen from `Next c` (active target).
lemma cc5Attempt_landActiveFromNeutral_mem_base (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral)
    (hk' : cc5DilutionWord x y t (cc5DilutionNext x y t c) = .active)
    (e : CC5NeutralTemplateEdge) (side : CC5Side) (u : DVertexCC5) :
    (⟨cc5DilutionNext x y t c, side, cc5DilutionActiveCast hk' u⟩ :
      CC5DilutionVertex x y t) ∈
      realizeNeutralEdge x y t c hk e ↔
      neutralToActiveLandIncB e side u = true := by
  have hnext : cc5DilutionNext x y t c ≠ c := cc5Attempt_Next_ne_self x y t hx ht c
  cases e with
  | internal s' a b =>
    dsimp only [realizeNeutralEdge, neutralToActiveLandIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
    · intro h
      exact absurd h (by simp)
  | rung =>
    dsimp only [realizeNeutralEdge, cc5DilutionRungEdge, neutralToActiveLandIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
    · intro h
      exact absurd h (by simp)
  | lane l =>
    dsimp only [realizeNeutralEdge, neutralToActiveLandIncB]
    fin_cases l <;> dsimp only [cc5DilutionLaneEdge] <;> rw [Sym2.mem_iff] <;>
      constructor
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .v =
            cc5DilutionActiveCast hk' (dTerminalVertex .v) :=
          (cc5DilutionActiveCast_terminal hk' .v).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .B := congrArg Prod.fst hpair
        have hu : u = dTerminalVertex .v :=
          cc5DilutionActiveCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .v =
            cc5DilutionActiveCast hk' (dTerminalVertex .v) :=
          (cc5DilutionActiveCast_terminal hk' .v).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionActiveCast hk' (dTerminalVertex .x) :=
          (cc5DilutionActiveCast_terminal hk' .x).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .B := congrArg Prod.fst hpair
        have hu : u = dTerminalVertex .x :=
          cc5DilutionActiveCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionActiveCast hk' (dTerminalVertex .x) :=
          (cc5DilutionActiveCast_terminal hk' .x).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionActiveCast hk' (dTerminalVertex .x) :=
          (cc5DilutionActiveCast_terminal hk' .x).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .A := congrArg Prod.fst hpair
        have hu : u = dTerminalVertex .x :=
          cc5DilutionActiveCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionActiveCast hk' (dTerminalVertex .x) :=
          (cc5DilutionActiveCast_terminal hk' .x).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .y =
            cc5DilutionActiveCast hk' (dTerminalVertex .y) :=
          (cc5DilutionActiveCast_terminal hk' .y).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .A := congrArg Prod.fst hpair
        have hu : u = dTerminalVertex .y :=
          cc5DilutionActiveCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .y =
            cc5DilutionActiveCast hk' (dTerminalVertex .y) :=
          (cc5DilutionActiveCast_terminal hk' .y).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]

-- Landing membership: neutral realization at `c` seen from `Next c` (neutral target).
lemma cc5Attempt_landNeutralFromNeutral_mem_base (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral)
    (hk' : cc5DilutionWord x y t (cc5DilutionNext x y t c) = .neutral)
    (e : CC5NeutralTemplateEdge) (side : CC5Side) (u : NVertexCC5) :
    (⟨cc5DilutionNext x y t c, side, cc5DilutionNeutralCast hk' u⟩ :
      CC5DilutionVertex x y t) ∈
      realizeNeutralEdge x y t c hk e ↔
      cc5NeutralLandIncB e side u = true := by
  have hnext : cc5DilutionNext x y t c ≠ c := cc5Attempt_Next_ne_self x y t hx ht c
  cases e with
  | internal s' a b =>
    dsimp only [realizeNeutralEdge, cc5NeutralLandIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
    · intro h
      exact absurd h (by simp)
  | rung =>
    dsimp only [realizeNeutralEdge, cc5DilutionRungEdge, cc5NeutralLandIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
    · intro h
      exact absurd h (by simp)
  | lane l =>
    dsimp only [realizeNeutralEdge, cc5NeutralLandIncB]
    fin_cases l <;> dsimp only [cc5DilutionLaneEdge] <;> rw [Sym2.mem_iff] <;>
      constructor
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .v =
            cc5DilutionNeutralCast hk' (nTerminalVertex .v) :=
          (cc5DilutionNeutralCast_terminal hk' .v).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .B := congrArg Prod.fst hpair
        have hu : u = nTerminalVertex .v :=
          cc5DilutionNeutralCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .v =
            cc5DilutionNeutralCast hk' (nTerminalVertex .v) :=
          (cc5DilutionNeutralCast_terminal hk' .v).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionNeutralCast hk' (nTerminalVertex .x) :=
          (cc5DilutionNeutralCast_terminal hk' .x).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .B := congrArg Prod.fst hpair
        have hu : u = nTerminalVertex .x :=
          cc5DilutionNeutralCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionNeutralCast hk' (nTerminalVertex .x) :=
          (cc5DilutionNeutralCast_terminal hk' .x).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionNeutralCast hk' (nTerminalVertex .x) :=
          (cc5DilutionNeutralCast_terminal hk' .x).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .A := congrArg Prod.fst hpair
        have hu : u = nTerminalVertex .x :=
          cc5DilutionNeutralCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x =
            cc5DilutionNeutralCast hk' (nTerminalVertex .x) :=
          (cc5DilutionNeutralCast_terminal hk' .x).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]
    · rintro (h | h)
      · have hcol : cc5DilutionNext x y t c = c := congrArg PSigma.fst h
        exact absurd hcol hnext
      · have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .y =
            cc5DilutionNeutralCast hk' (nTerminalVertex .y) :=
          (cc5DilutionNeutralCast_terminal hk' .y).symm
        have hpair := eq_of_heq (PSigma.mk.inj h).2
        rw [hT] at hpair
        have hs : side = .A := congrArg Prod.fst hpair
        have hu : u = nTerminalVertex .y :=
          cc5DilutionNeutralCast_injective hk' (congrArg Prod.snd hpair)
        simp [hs, hu]
    · intro h
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp h
      refine Or.inr ?_
      have hT : cc5DilutionTerminal
              (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .y =
            cc5DilutionNeutralCast hk' (nTerminalVertex .y) :=
          (cc5DilutionNeutralCast_terminal hk' .y).symm
      simp [eq_of_beq hs, eq_of_beq hu, hT]

-- Boolean compatibility for active realizations.
def cc5AttemptActiveCompat : CC5ActiveTemplateEdge -> CC5ActiveTemplateEdge -> Bool
  | .internal s a b, .internal s' a' b' =>
      s == s' && ((a == a' && b == b') || (a == b' && b == a'))
  | .rung, .rung => true
  | .lane l, .lane l' => l == l'
  | _, _ => false

lemma cc5Attempt_active_eq_or_compat (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .active)
    (e1 e2 : CC5ActiveTemplateEdge)
    (h : realizeActiveEdge x y t c hk e1 = realizeActiveEdge x y t c hk e2) :
    e1 = e2 ∨ cc5AttemptActiveCompat e1 e2 = true := by
  have hnext : cc5DilutionNext x y t c ≠ c := cc5Attempt_Next_ne_self x y t hx ht c
  rcases e1 with ⟨sa, ua, va⟩ | _ | ⟨ta⟩ <;>
    rcases e2 with ⟨sb, ub, vb⟩ | _ | ⟨tb⟩
  · dsimp only [realizeActiveEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs : sa = sb := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h1).2)
      have hua : ua = ub :=
        cc5DilutionActiveCast_injective hk (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h1).2))
      have hvb : va = vb :=
        cc5DilutionActiveCast_injective hk (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h2).2))
      subst hs
      subst hua
      subst hvb
      exact Or.inl rfl
    · have hs : sa = sb := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h1).2)
      have hab : ua = vb :=
        cc5DilutionActiveCast_injective hk (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h1).2))
      have hba : va = ub :=
        cc5DilutionActiveCast_injective hk (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h2).2))
      refine Or.inr ?_
      show (sa == sb && ((ua == ub && va == vb) || (ua == vb && va == ub))) = true
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · rw [hs]
        exact beq_self_eq_true sb
      · simp only [Bool.or_eq_true, Bool.and_eq_true]
        refine Or.inr ⟨?_, ?_⟩
        · rw [hab]
          exact beq_self_eq_true vb
        · rw [hba]
          exact beq_self_eq_true ub
  · dsimp only [realizeActiveEdge, cc5DilutionRungEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs1 : sa = .A := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h1).2)
      have hs2 : sa = .B := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h2).2)
      rw [hs1] at hs2
      exact absurd hs2 (by decide)
    · have hs1 : sa = .B := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h1).2)
      have hs2 : sa = .A := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h2).2)
      rw [hs1] at hs2
      exact absurd hs2 (by decide)
  · fin_cases tb <;> dsimp only [realizeActiveEdge, cc5DilutionLaneEdge] at h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
  · dsimp only [realizeActiveEdge, cc5DilutionRungEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs1 : .A = sb := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h1).2)
      have hs2 : .B = sb := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h2).2)
      rw [← hs1] at hs2
      exact absurd hs2 (by decide)
    · have hs1 : .A = sb := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h1).2)
      have hs2 : .B = sb := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h2).2)
      rw [← hs1] at hs2
      exact absurd hs2 (by decide)
  · exact Or.inl rfl
  · fin_cases tb <;> dsimp only [realizeActiveEdge, cc5DilutionRungEdge,
        cc5DilutionLaneEdge] at h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
  · fin_cases ta <;> dsimp only [realizeActiveEdge, cc5DilutionLaneEdge] at h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
  · fin_cases ta <;> dsimp only [realizeActiveEdge, cc5DilutionRungEdge,
        cc5DilutionLaneEdge] at h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
  · fin_cases ta <;> fin_cases tb <;>
      dsimp only [realizeActiveEdge, cc5DilutionLaneEdge] at h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (cc5DilutionTerminal_injective _
            (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h1).2))) (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (cc5DilutionTerminal_injective _
            (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h1).2))) (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact Or.inl rfl
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact Or.inl rfl
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (cc5DilutionTerminal_injective _
            (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h1).2))) (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (cc5DilutionTerminal_injective _
            (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h1).2))) (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact Or.inl rfl
    · exact absurd (congrArg PSigma.fst h1) hnext.symm

-- Boolean compatibility for neutral realizations.
def cc5AttemptNeutralCompat : CC5NeutralTemplateEdge -> CC5NeutralTemplateEdge -> Bool
  | .internal s a b, .internal s' a' b' =>
      s == s' && ((a == a' && b == b') || (a == b' && b == a'))
  | .rung, .rung => true
  | .lane l, .lane l' => l == l'
  | _, _ => false

lemma cc5Attempt_neutral_eq_or_compat (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral)
    (e1 e2 : CC5NeutralTemplateEdge)
    (h : realizeNeutralEdge x y t c hk e1 = realizeNeutralEdge x y t c hk e2) :
    e1 = e2 ∨ cc5AttemptNeutralCompat e1 e2 = true := by
  have hnext : cc5DilutionNext x y t c ≠ c := cc5Attempt_Next_ne_self x y t hx ht c
  rcases e1 with ⟨sa, ua, va⟩ | _ | ⟨ta⟩ <;>
    rcases e2 with ⟨sb, ub, vb⟩ | _ | ⟨tb⟩
  · dsimp only [realizeNeutralEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs : sa = sb := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h1).2)
      have hua : ua = ub :=
        cc5DilutionNeutralCast_injective hk (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h1).2))
      have hvb : va = vb :=
        cc5DilutionNeutralCast_injective hk (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h2).2))
      subst hs
      subst hua
      subst hvb
      exact Or.inl rfl
    · have hs : sa = sb := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h1).2)
      have hab : ua = vb :=
        cc5DilutionNeutralCast_injective hk (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h1).2))
      have hba : va = ub :=
        cc5DilutionNeutralCast_injective hk (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h2).2))
      refine Or.inr ?_
      show (sa == sb && ((ua == ub && va == vb) || (ua == vb && va == ub))) = true
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · rw [hs]
        exact beq_self_eq_true sb
      · simp only [Bool.or_eq_true, Bool.and_eq_true]
        refine Or.inr ⟨?_, ?_⟩
        · rw [hab]
          exact beq_self_eq_true vb
        · rw [hba]
          exact beq_self_eq_true ub
  · dsimp only [realizeNeutralEdge, cc5DilutionRungEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs1 : sa = .A := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h1).2)
      have hs2 : sa = .B := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h2).2)
      rw [hs1] at hs2
      exact absurd hs2 (by decide)
    · have hs1 : sa = .B := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h1).2)
      have hs2 : sa = .A := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h2).2)
      rw [hs1] at hs2
      exact absurd hs2 (by decide)
  · fin_cases tb <;> dsimp only [realizeNeutralEdge, cc5DilutionLaneEdge] at h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
  · dsimp only [realizeNeutralEdge, cc5DilutionRungEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs1 : .A = sb := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h1).2)
      have hs2 : .B = sb := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h2).2)
      rw [← hs1] at hs2
      exact absurd hs2 (by decide)
    · have hs1 : .A = sb := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h1).2)
      have hs2 : .B = sb := congrArg Prod.fst (eq_of_heq (PSigma.mk.inj h2).2)
      rw [← hs1] at hs2
      exact absurd hs2 (by decide)
  · exact Or.inl rfl
  · fin_cases tb <;> dsimp only [realizeNeutralEdge, cc5DilutionRungEdge,
        cc5DilutionLaneEdge] at h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (congrArg PSigma.fst h2) hnext.symm
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
  · fin_cases ta <;> dsimp only [realizeNeutralEdge, cc5DilutionLaneEdge] at h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
  · fin_cases ta <;> dsimp only [realizeNeutralEdge, cc5DilutionRungEdge,
        cc5DilutionLaneEdge] at h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
    · exact absurd (congrArg PSigma.fst h2) hnext
  · fin_cases ta <;> fin_cases tb <;>
      dsimp only [realizeNeutralEdge, cc5DilutionLaneEdge] at h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (cc5DilutionTerminal_injective _
            (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h1).2))) (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (cc5DilutionTerminal_injective _
            (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h1).2))) (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact Or.inl rfl
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact Or.inl rfl
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (cc5DilutionTerminal_injective _
            (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h1).2))) (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · have hpair := eq_of_heq (PSigma.mk.inj h1).2; simp only [Prod.mk.injEq] at hpair;
            exact absurd hpair.1 (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact absurd (cc5DilutionTerminal_injective _
            (congrArg Prod.snd (eq_of_heq (PSigma.mk.inj h1).2))) (by decide)
    · exact absurd (congrArg PSigma.fst h1) hnext.symm
    · exact Or.inl rfl
    · exact absurd (congrArg PSigma.fst h1) hnext.symm

lemma cc5Attempt_activeCompat_concat_all (r : Fin 4) :
    (cc5ActiveTemplateEdges 0 r ++ cc5ActiveTemplateEdges 1 r ++
      cc5ActiveTemplateEdges 2 r).all
      (fun a => (cc5ActiveTemplateEdges 0 r ++ cc5ActiveTemplateEdges 1 r ++
        cc5ActiveTemplateEdges 2 r).all
        (fun b => !(cc5AttemptActiveCompat a b) || a == b)) = true := by
  fin_cases r <;> decide

lemma cc5Attempt_neutralCompat_concat_all (s : Fin 2) :
    (cc5NeutralTemplateEdges 0 s ++ cc5NeutralTemplateEdges 1 s ++
      cc5NeutralTemplateEdges 2 s).all
      (fun a => (cc5NeutralTemplateEdges 0 s ++ cc5NeutralTemplateEdges 1 s ++
        cc5NeutralTemplateEdges 2 s).all
        (fun b => !(cc5AttemptNeutralCompat a b) || a == b)) = true := by
  fin_cases s <;> decide

lemma cc5Attempt_activeCompat_concat (r : Fin 4) (e1 e2 : CC5ActiveTemplateEdge)
    (h1 : e1 ∈ cc5ActiveTemplateEdges 0 r ++ cc5ActiveTemplateEdges 1 r ++
      cc5ActiveTemplateEdges 2 r)
    (h2 : e2 ∈ cc5ActiveTemplateEdges 0 r ++ cc5ActiveTemplateEdges 1 r ++
      cc5ActiveTemplateEdges 2 r)
    (h : cc5AttemptActiveCompat e1 e2 = true) : e1 = e2 := by
  have hall := cc5Attempt_activeCompat_concat_all r
  have h1' := List.all_eq_true.mp hall e1 h1
  have h2' := List.all_eq_true.mp h1' e2 h2
  rw [h] at h2'
  simpa using h2'

lemma cc5Attempt_neutralCompat_concat (s : Fin 2) (e1 e2 : CC5NeutralTemplateEdge)
    (h1 : e1 ∈ cc5NeutralTemplateEdges 0 s ++ cc5NeutralTemplateEdges 1 s ++
      cc5NeutralTemplateEdges 2 s)
    (h2 : e2 ∈ cc5NeutralTemplateEdges 0 s ++ cc5NeutralTemplateEdges 1 s ++
      cc5NeutralTemplateEdges 2 s)
    (h : cc5AttemptNeutralCompat e1 e2 = true) : e1 = e2 := by
  have hall := cc5Attempt_neutralCompat_concat_all s
  have h1' := List.all_eq_true.mp hall e1 h1
  have h2' := List.all_eq_true.mp h1' e2 h2
  rw [h] at h2'
  simpa using h2'

lemma cc5Attempt_active_injOn_union (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .active)
    (r : Fin 4) :
    Set.InjOn (realizeActiveEdge x y t c hk)
      ↑((cc5ActiveTemplateEdges 0 r).toFinset ∪ (cc5ActiveTemplateEdges 1 r).toFinset ∪
        (cc5ActiveTemplateEdges 2 r).toFinset) := by
  have hconv : ∀ e : CC5ActiveTemplateEdge,
      e ∈ (cc5ActiveTemplateEdges 0 r).toFinset ∪ (cc5ActiveTemplateEdges 1 r).toFinset ∪
        (cc5ActiveTemplateEdges 2 r).toFinset →
      e ∈ cc5ActiveTemplateEdges 0 r ++ cc5ActiveTemplateEdges 1 r ++
        cc5ActiveTemplateEdges 2 r := by
    intro e he
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_append] at he ⊢
    tauto
  intro e1 he1 e2 he2 heq
  rcases cc5Attempt_active_eq_or_compat x y t hx ht c hk e1 e2 heq with h | h
  · exact h
  · exact cc5Attempt_activeCompat_concat r e1 e2 (hconv e1 (Finset.mem_coe.mp he1))
      (hconv e2 (Finset.mem_coe.mp he2)) h

lemma cc5Attempt_neutral_injOn_union (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral)
    (s : Fin 2) :
    Set.InjOn (realizeNeutralEdge x y t c hk)
      ↑((cc5NeutralTemplateEdges 0 s).toFinset ∪ (cc5NeutralTemplateEdges 1 s).toFinset ∪
        (cc5NeutralTemplateEdges 2 s).toFinset) := by
  have hconv : ∀ e : CC5NeutralTemplateEdge,
      e ∈ (cc5NeutralTemplateEdges 0 s).toFinset ∪ (cc5NeutralTemplateEdges 1 s).toFinset ∪
        (cc5NeutralTemplateEdges 2 s).toFinset →
      e ∈ cc5NeutralTemplateEdges 0 s ++ cc5NeutralTemplateEdges 1 s ++
        cc5NeutralTemplateEdges 2 s := by
    intro e he
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_append] at he ⊢
    tauto
  intro e1 he1 e2 he2 heq
  rcases cc5Attempt_neutral_eq_or_compat x y t hx ht c hk e1 e2 heq with h | h
  · exact h
  · exact cc5Attempt_neutralCompat_concat s e1 e2 (hconv e1 (Finset.mem_coe.mp he1))
      (hconv e2 (Finset.mem_coe.mp he2)) h

lemma cc5Attempt_active_injOn_single (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .active)
    (j : Fin 3) (r : Fin 4) :
    Set.InjOn (realizeActiveEdge x y t c hk) ↑((cc5ActiveTemplateEdges j r).toFinset) := by
  refine (cc5Attempt_active_injOn_union x y t hx ht c hk r).mono ?_
  intro a ha
  simp only [Finset.mem_coe, List.mem_toFinset] at ha
  fin_cases j <;>
    simp only [Finset.mem_coe, Finset.mem_union, List.mem_toFinset] <;>
    simp_all

lemma cc5Attempt_neutral_injOn_single (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral)
    (j : Fin 3) (s : Fin 2) :
    Set.InjOn (realizeNeutralEdge x y t c hk) ↑((cc5NeutralTemplateEdges j s).toFinset) := by
  refine (cc5Attempt_neutral_injOn_union x y t hx ht c hk s).mono ?_
  intro a ha
  simp only [Finset.mem_coe, List.mem_toFinset] at ha
  fin_cases j <;>
    simp only [Finset.mem_coe, Finset.mem_union, List.mem_toFinset] <;>
    simp_all

lemma cc5Attempt_active_coord_pair (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .active)
    (e : CC5ActiveTemplateEdge) (a b : CC5DilutionVertex x y t)
    (h : realizeActiveEdge x y t c hk e = s(a, b)) :
    (a.1 = c ∧ b.1 = c) ∨ (a.1 = c ∧ b.1 = cc5DilutionNext x y t c) ∨
      (a.1 = cc5DilutionNext x y t c ∧ b.1 = c) := by
  cases e with
  | internal s' u v =>
    dsimp only [realizeActiveEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(congrArg PSigma.fst h1).symm, (congrArg PSigma.fst h2).symm⟩
    · exact Or.inl ⟨(congrArg PSigma.fst h2).symm, (congrArg PSigma.fst h1).symm⟩
  | rung =>
    dsimp only [realizeActiveEdge, cc5DilutionRungEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(congrArg PSigma.fst h1).symm, (congrArg PSigma.fst h2).symm⟩
    · exact Or.inl ⟨(congrArg PSigma.fst h2).symm, (congrArg PSigma.fst h1).symm⟩
  | lane l =>
    fin_cases l <;> dsimp only [realizeActiveEdge, cc5DilutionLaneEdge] at h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨(congrArg PSigma.fst h1).symm, (congrArg PSigma.fst h2).symm⟩)
    · exact Or.inr (Or.inr ⟨(congrArg PSigma.fst h2).symm, (congrArg PSigma.fst h1).symm⟩)
    · exact Or.inr (Or.inl ⟨(congrArg PSigma.fst h1).symm, (congrArg PSigma.fst h2).symm⟩)
    · exact Or.inr (Or.inr ⟨(congrArg PSigma.fst h2).symm, (congrArg PSigma.fst h1).symm⟩)
    · exact Or.inr (Or.inl ⟨(congrArg PSigma.fst h1).symm, (congrArg PSigma.fst h2).symm⟩)
    · exact Or.inr (Or.inr ⟨(congrArg PSigma.fst h2).symm, (congrArg PSigma.fst h1).symm⟩)
    · exact Or.inr (Or.inl ⟨(congrArg PSigma.fst h1).symm, (congrArg PSigma.fst h2).symm⟩)
    · exact Or.inr (Or.inr ⟨(congrArg PSigma.fst h2).symm, (congrArg PSigma.fst h1).symm⟩)

lemma cc5Attempt_neutral_coord_pair (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral)
    (e : CC5NeutralTemplateEdge) (a b : CC5DilutionVertex x y t)
    (h : realizeNeutralEdge x y t c hk e = s(a, b)) :
    (a.1 = c ∧ b.1 = c) ∨ (a.1 = c ∧ b.1 = cc5DilutionNext x y t c) ∨
      (a.1 = cc5DilutionNext x y t c ∧ b.1 = c) := by
  cases e with
  | internal s' u v =>
    dsimp only [realizeNeutralEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(congrArg PSigma.fst h1).symm, (congrArg PSigma.fst h2).symm⟩
    · exact Or.inl ⟨(congrArg PSigma.fst h2).symm, (congrArg PSigma.fst h1).symm⟩
  | rung =>
    dsimp only [realizeNeutralEdge, cc5DilutionRungEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(congrArg PSigma.fst h1).symm, (congrArg PSigma.fst h2).symm⟩
    · exact Or.inl ⟨(congrArg PSigma.fst h2).symm, (congrArg PSigma.fst h1).symm⟩
  | lane l =>
    fin_cases l <;> dsimp only [realizeNeutralEdge, cc5DilutionLaneEdge] at h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨(congrArg PSigma.fst h1).symm, (congrArg PSigma.fst h2).symm⟩)
    · exact Or.inr (Or.inr ⟨(congrArg PSigma.fst h2).symm, (congrArg PSigma.fst h1).symm⟩)
    · exact Or.inr (Or.inl ⟨(congrArg PSigma.fst h1).symm, (congrArg PSigma.fst h2).symm⟩)
    · exact Or.inr (Or.inr ⟨(congrArg PSigma.fst h2).symm, (congrArg PSigma.fst h1).symm⟩)
    · exact Or.inr (Or.inl ⟨(congrArg PSigma.fst h1).symm, (congrArg PSigma.fst h2).symm⟩)
    · exact Or.inr (Or.inr ⟨(congrArg PSigma.fst h2).symm, (congrArg PSigma.fst h1).symm⟩)
    · exact Or.inr (Or.inl ⟨(congrArg PSigma.fst h1).symm, (congrArg PSigma.fst h2).symm⟩)
    · exact Or.inr (Or.inr ⟨(congrArg PSigma.fst h2).symm, (congrArg PSigma.fst h1).symm⟩)

-- Pure column arithmetic: endpoint columns in two distinct stars force a 2-cycle.
lemma cc5Attempt_colpair_ne (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    {c1 c2 : Fin (cc5DilutionColumnCount x y t)} (hcol : c1 ≠ c2)
    {a1 b1 : Fin (cc5DilutionColumnCount x y t)}
    (h1 : (a1 = c1 ∧ b1 = c1) ∨ (a1 = c1 ∧ b1 = cc5DilutionNext x y t c1) ∨
      (a1 = cc5DilutionNext x y t c1 ∧ b1 = c1))
    (h2 : (a1 = c2 ∧ b1 = c2) ∨ (a1 = c2 ∧ b1 = cc5DilutionNext x y t c2) ∨
      (a1 = cc5DilutionNext x y t c2 ∧ b1 = c2)) :
    False := by
  have hnn2 := cc5Attempt_no_two_cycle x y t hx ht c2
  have hinj := cc5Attempt_Next_injective x y t
  rcases h1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
    rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
  · exact hcol (hx1.symm.trans hx2)
  · exact hcol (hx1.symm.trans hx2)
  · exact hcol (hy1.symm.trans hy2)
  · exact hcol (hx1.symm.trans hx2)
  · exact hcol (hx1.symm.trans hx2)
  · have h12 : c1 = cc5DilutionNext x y t c2 := hx1.symm.trans hx2
    have h21 : cc5DilutionNext x y t c1 = c2 := hy1.symm.trans hy2
    rw [h12] at h21
    exact hnn2 h21
  · exact hcol (hy1.symm.trans hy2)
  · have h12 : c1 = cc5DilutionNext x y t c2 := hy1.symm.trans hy2
    have h21 : cc5DilutionNext x y t c1 = c2 := hx1.symm.trans hx2
    rw [h12] at h21
    exact hnn2 h21
  · exact hcol (hinj (hx1.symm.trans hx2))

lemma cc5Attempt_crossAA_ne (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    {c1 c2 : Fin (cc5DilutionColumnCount x y t)} (hcol : c1 ≠ c2)
    (hk1 : cc5DilutionWord x y t c1 = .active)
    (hk2 : cc5DilutionWord x y t c2 = .active)
    (e1 e2 : CC5ActiveTemplateEdge) :
    realizeActiveEdge x y t c1 hk1 e1 ≠ realizeActiveEdge x y t c2 hk2 e2 := by
  intro heq
  obtain ⟨a, b, hab⟩ := sym2_exists (realizeActiveEdge x y t c1 hk1 e1)
  rw [hab] at heq
  exact cc5Attempt_colpair_ne x y t hx ht hcol
    (cc5Attempt_active_coord_pair x y t c1 hk1 e1 a b hab)
    (cc5Attempt_active_coord_pair x y t c2 hk2 e2 a b heq.symm)

lemma cc5Attempt_crossNN_ne (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    {c1 c2 : Fin (cc5DilutionColumnCount x y t)} (hcol : c1 ≠ c2)
    (hk1 : cc5DilutionWord x y t c1 = .neutral)
    (hk2 : cc5DilutionWord x y t c2 = .neutral)
    (e1 e2 : CC5NeutralTemplateEdge) :
    realizeNeutralEdge x y t c1 hk1 e1 ≠ realizeNeutralEdge x y t c2 hk2 e2 := by
  intro heq
  obtain ⟨a, b, hab⟩ := sym2_exists (realizeNeutralEdge x y t c1 hk1 e1)
  rw [hab] at heq
  exact cc5Attempt_colpair_ne x y t hx ht hcol
    (cc5Attempt_neutral_coord_pair x y t c1 hk1 e1 a b hab)
    (cc5Attempt_neutral_coord_pair x y t c2 hk2 e2 a b heq.symm)

lemma cc5Attempt_crossAN_ne (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    {c1 c2 : Fin (cc5DilutionColumnCount x y t)} (hcol : c1 ≠ c2)
    (hk1 : cc5DilutionWord x y t c1 = .active)
    (hk2 : cc5DilutionWord x y t c2 = .neutral)
    (e1 : CC5ActiveTemplateEdge) (e2 : CC5NeutralTemplateEdge) :
    realizeActiveEdge x y t c1 hk1 e1 ≠ realizeNeutralEdge x y t c2 hk2 e2 := by
  intro heq
  obtain ⟨a, b, hab⟩ := sym2_exists (realizeActiveEdge x y t c1 hk1 e1)
  rw [hab] at heq
  exact cc5Attempt_colpair_ne x y t hx ht hcol
    (cc5Attempt_active_coord_pair x y t c1 hk1 e1 a b hab)
    (cc5Attempt_neutral_coord_pair x y t c2 hk2 e2 a b heq.symm)

lemma cc5Attempt_crossNA_ne (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    {c1 c2 : Fin (cc5DilutionColumnCount x y t)} (hcol : c1 ≠ c2)
    (hk1 : cc5DilutionWord x y t c1 = .neutral)
    (hk2 : cc5DilutionWord x y t c2 = .active)
    (e1 : CC5NeutralTemplateEdge) (e2 : CC5ActiveTemplateEdge) :
    realizeNeutralEdge x y t c1 hk1 e1 ≠ realizeActiveEdge x y t c2 hk2 e2 := by
  intro heq
  obtain ⟨a, b, hab⟩ := sym2_exists (realizeNeutralEdge x y t c1 hk1 e1)
  rw [hab] at heq
  exact cc5Attempt_colpair_ne x y t hx ht hcol
    (cc5Attempt_neutral_coord_pair x y t c1 hk1 e1 a b hab)
    (cc5Attempt_active_coord_pair x y t c2 hk2 e2 a b heq.symm)

-- Unfolding equations for `cc5DilutionColEdges`, normalized to a given `hk`.
lemma cc5Attempt_colEdges_active_eq (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c0 : Fin (cc5DilutionColumnCount x y t)) (hk0 : cc5DilutionWord x y t c0 = .active)
    (j : Fin 3) :
    cc5DilutionColEdges x y t c0 j =
      ((cc5ActiveTemplateEdges j (cc5ActiveColPhase x y t c0)).toFinset).image
        (realizeActiveEdge x y t c0 hk0) := by
  have h0 : c0.val < 4 * t * x := by
    dsimp only [cc5DilutionWord] at hk0
    split_ifs at hk0 with h
    exact h
  dsimp only [cc5DilutionColEdges]
  rw [dite_eq_left h0]

lemma cc5Attempt_colEdges_neutral_eq (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c0 : Fin (cc5DilutionColumnCount x y t)) (hk0 : cc5DilutionWord x y t c0 = .neutral)
    (j : Fin 3) :
    cc5DilutionColEdges x y t c0 j =
      ((cc5NeutralTemplateEdges j (cc5NeutralColPhase x y t c0)).toFinset).image
        (realizeNeutralEdge x y t c0 hk0) := by
  have h0 : ¬ c0.val < 4 * t * x := by
    dsimp only [cc5DilutionWord] at hk0
    split_ifs at hk0 with h
    exact h
  dsimp only [cc5DilutionColEdges]
  rw [dite_eq_right h0]

-- Own-column filter cards.
lemma cc5Attempt_ownCardActive (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c0 : Fin (cc5DilutionColumnCount x y t)) (hk0 : cc5DilutionWord x y t c0 = .active)
    (j : Fin 3) (side : CC5Side) (u : DVertexCC5) :
    ((cc5DilutionColEdges x y t c0 j).filter
      (fun e => (⟨c0, side, cc5DilutionActiveCast hk0 u⟩ : CC5DilutionVertex x y t) ∈ e)).card =
      cc5ActiveOwnIncCount j (cc5ActiveColPhase x y t c0) side u := by
  rw [cc5Attempt_colEdges_active_eq x y t c0 hk0 j,
    cc5Attempt_image_filter_card
      (cc5Attempt_active_injOn_single x y t hx ht c0 hk0 j (cc5ActiveColPhase x y t c0)),
    Finset.filter_congr (fun a _ =>
      cc5Attempt_ownActive_mem_base x y t hx ht c0 hk0 a side u)]
  rfl

lemma cc5Attempt_ownCardNeutral (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c0 : Fin (cc5DilutionColumnCount x y t)) (hk0 : cc5DilutionWord x y t c0 = .neutral)
    (j : Fin 3) (side : CC5Side) (u : NVertexCC5) :
    ((cc5DilutionColEdges x y t c0 j).filter
      (fun e => (⟨c0, side, cc5DilutionNeutralCast hk0 u⟩ : CC5DilutionVertex x y t) ∈ e)).card =
      cc5NeutralOwnIncCount j (cc5NeutralColPhase x y t c0) side u := by
  rw [cc5Attempt_colEdges_neutral_eq x y t c0 hk0 j,
    cc5Attempt_image_filter_card
      (cc5Attempt_neutral_injOn_single x y t hx ht c0 hk0 j (cc5NeutralColPhase x y t c0)),
    Finset.filter_congr (fun a _ =>
      cc5Attempt_ownNeutral_mem_base x y t hx ht c0 hk0 a side u)]
  rfl

-- Incoming-column filter cards (active target, active source).
lemma cc5Attempt_landCardAA (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c0 : Fin (cc5DilutionColumnCount x y t)) (hk0 : cc5DilutionWord x y t c0 = .active)
    (prev : Fin (cc5DilutionColumnCount x y t)) (hNP : cc5DilutionNext x y t prev = c0)
    (hkP : cc5DilutionWord x y t prev = .active)
    (j : Fin 3) (side : CC5Side) (u : DVertexCC5) :
    ((cc5DilutionColEdges x y t prev j).filter
      (fun e => (⟨c0, side, cc5DilutionActiveCast hk0 u⟩ : CC5DilutionVertex x y t) ∈ e)).card =
      cc5ActiveLandIncCount j (cc5ActiveColPhase x y t prev) side u := by
  have hkN : cc5DilutionWord x y t (cc5DilutionNext x y t prev) = .active := by
    rw [hNP]
    exact hk0
  have hveq : (⟨c0, side, cc5DilutionActiveCast hk0 u⟩ : CC5DilutionVertex x y t) =
      ⟨cc5DilutionNext x y t prev, side, cc5DilutionActiveCast hkN u⟩ := by
    subst hNP
    rfl
  rw [cc5Attempt_colEdges_active_eq x y t prev hkP j,
    cc5Attempt_image_filter_card
      (cc5Attempt_active_injOn_single x y t hx ht prev hkP j (cc5ActiveColPhase x y t prev))]
  have hmem : ∀ e ∈ (cc5ActiveTemplateEdges j (cc5ActiveColPhase x y t prev)).toFinset,
      ((⟨c0, side, cc5DilutionActiveCast hk0 u⟩ : CC5DilutionVertex x y t) ∈
        realizeActiveEdge x y t prev hkP e ↔
        cc5ActiveLandIncB e side u = true) := by
    intro e _
    rw [hveq]
    exact cc5Attempt_landActiveFromActive_mem_base x y t hx ht prev hkP hkN e side u
  rw [Finset.filter_congr hmem]
  rfl

-- Incoming-column filter cards (neutral target, active source).
lemma cc5Attempt_landCardNA (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c0 : Fin (cc5DilutionColumnCount x y t)) (hk0 : cc5DilutionWord x y t c0 = .neutral)
    (prev : Fin (cc5DilutionColumnCount x y t)) (hNP : cc5DilutionNext x y t prev = c0)
    (hkP : cc5DilutionWord x y t prev = .active)
    (j : Fin 3) (side : CC5Side) (u : NVertexCC5) :
    ((cc5DilutionColEdges x y t prev j).filter
      (fun e => (⟨c0, side, cc5DilutionNeutralCast hk0 u⟩ : CC5DilutionVertex x y t) ∈ e)).card =
      activeToNeutralLandIncCount j (cc5ActiveColPhase x y t prev) side u := by
  have hkN : cc5DilutionWord x y t (cc5DilutionNext x y t prev) = .neutral := by
    rw [hNP]
    exact hk0
  have hveq : (⟨c0, side, cc5DilutionNeutralCast hk0 u⟩ : CC5DilutionVertex x y t) =
      ⟨cc5DilutionNext x y t prev, side, cc5DilutionNeutralCast hkN u⟩ := by
    subst hNP
    rfl
  rw [cc5Attempt_colEdges_active_eq x y t prev hkP j,
    cc5Attempt_image_filter_card
      (cc5Attempt_active_injOn_single x y t hx ht prev hkP j (cc5ActiveColPhase x y t prev))]
  have hmem : ∀ e ∈ (cc5ActiveTemplateEdges j (cc5ActiveColPhase x y t prev)).toFinset,
      ((⟨c0, side, cc5DilutionNeutralCast hk0 u⟩ : CC5DilutionVertex x y t) ∈
        realizeActiveEdge x y t prev hkP e ↔
        activeToNeutralLandIncB e side u = true) := by
    intro e _
    rw [hveq]
    exact cc5Attempt_landNeutralFromActive_mem_base x y t hx ht prev hkP hkN e side u
  rw [Finset.filter_congr hmem]
  rfl

-- Incoming-column filter cards (active target, neutral source).
lemma cc5Attempt_landCardAN (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c0 : Fin (cc5DilutionColumnCount x y t)) (hk0 : cc5DilutionWord x y t c0 = .active)
    (prev : Fin (cc5DilutionColumnCount x y t)) (hNP : cc5DilutionNext x y t prev = c0)
    (hkP : cc5DilutionWord x y t prev = .neutral)
    (j : Fin 3) (side : CC5Side) (u : DVertexCC5) :
    ((cc5DilutionColEdges x y t prev j).filter
      (fun e => (⟨c0, side, cc5DilutionActiveCast hk0 u⟩ : CC5DilutionVertex x y t) ∈ e)).card =
      neutralToActiveLandIncCount j (cc5NeutralColPhase x y t prev) side u := by
  have hkN : cc5DilutionWord x y t (cc5DilutionNext x y t prev) = .active := by
    rw [hNP]
    exact hk0
  have hveq : (⟨c0, side, cc5DilutionActiveCast hk0 u⟩ : CC5DilutionVertex x y t) =
      ⟨cc5DilutionNext x y t prev, side, cc5DilutionActiveCast hkN u⟩ := by
    subst hNP
    rfl
  rw [cc5Attempt_colEdges_neutral_eq x y t prev hkP j,
    cc5Attempt_image_filter_card
      (cc5Attempt_neutral_injOn_single x y t hx ht prev hkP j (cc5NeutralColPhase x y t prev))]
  have hmem : ∀ e ∈ (cc5NeutralTemplateEdges j (cc5NeutralColPhase x y t prev)).toFinset,
      ((⟨c0, side, cc5DilutionActiveCast hk0 u⟩ : CC5DilutionVertex x y t) ∈
        realizeNeutralEdge x y t prev hkP e ↔
        neutralToActiveLandIncB e side u = true) := by
    intro e _
    rw [hveq]
    exact cc5Attempt_landActiveFromNeutral_mem_base x y t hx ht prev hkP hkN e side u
  rw [Finset.filter_congr hmem]
  rfl

-- Incoming-column filter cards (neutral target, neutral source).
lemma cc5Attempt_landCardNN (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c0 : Fin (cc5DilutionColumnCount x y t)) (hk0 : cc5DilutionWord x y t c0 = .neutral)
    (prev : Fin (cc5DilutionColumnCount x y t)) (hNP : cc5DilutionNext x y t prev = c0)
    (hkP : cc5DilutionWord x y t prev = .neutral)
    (j : Fin 3) (side : CC5Side) (u : NVertexCC5) :
    ((cc5DilutionColEdges x y t prev j).filter
      (fun e => (⟨c0, side, cc5DilutionNeutralCast hk0 u⟩ : CC5DilutionVertex x y t) ∈ e)).card =
      cc5NeutralLandIncCount j (cc5NeutralColPhase x y t prev) side u := by
  have hkN : cc5DilutionWord x y t (cc5DilutionNext x y t prev) = .neutral := by
    rw [hNP]
    exact hk0
  have hveq : (⟨c0, side, cc5DilutionNeutralCast hk0 u⟩ : CC5DilutionVertex x y t) =
      ⟨cc5DilutionNext x y t prev, side, cc5DilutionNeutralCast hkN u⟩ := by
    subst hNP
    rfl
  rw [cc5Attempt_colEdges_neutral_eq x y t prev hkP j,
    cc5Attempt_image_filter_card
      (cc5Attempt_neutral_injOn_single x y t hx ht prev hkP j (cc5NeutralColPhase x y t prev))]
  have hmem : ∀ e ∈ (cc5NeutralTemplateEdges j (cc5NeutralColPhase x y t prev)).toFinset,
      ((⟨c0, side, cc5DilutionNeutralCast hk0 u⟩ : CC5DilutionVertex x y t) ∈
        realizeNeutralEdge x y t prev hkP e ↔
        cc5NeutralLandIncB e side u = true) := by
    intro e _
    rw [hveq]
    exact cc5Attempt_landNeutralFromNeutral_mem_base x y t hx ht prev hkP hkN e side u
  rw [Finset.filter_congr hmem]
  rfl

lemma cc5Attempt_attaining_eq_biUnion (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (j : Fin 3) :
    cc5DilutionAttainingEdgeSetOfTables x y t hx ht j =
      Finset.univ.biUnion (fun c => cc5DilutionColEdges x y t c j) := by
  rfl

-- Distinct columns own disjoint attaining pieces (any two colours).
lemma cc5Attempt_colEdges_disjoint (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hcol : c1 ≠ c2)
    (j1 j2 : Fin 3) :
    Disjoint (cc5DilutionColEdges x y t c1 j1) (cc5DilutionColEdges x y t c2 j2) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  cases hk1 : cc5DilutionWord x y t c1 with
  | active =>
    cases hk2 : cc5DilutionWord x y t c2 with
    | active =>
      rw [cc5Attempt_colEdges_active_eq x y t c1 hk1 j1] at he1
      rw [cc5Attempt_colEdges_active_eq x y t c2 hk2 j2] at he2
      obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨e2, _, h2eq⟩ := Finset.mem_image.mp he2
      exact cc5Attempt_crossAA_ne x y t hx ht hcol hk1 hk2 e1 e2 h2eq.symm
    | neutral =>
      rw [cc5Attempt_colEdges_active_eq x y t c1 hk1 j1] at he1
      rw [cc5Attempt_colEdges_neutral_eq x y t c2 hk2 j2] at he2
      obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨e2, _, h2eq⟩ := Finset.mem_image.mp he2
      exact cc5Attempt_crossAN_ne x y t hx ht hcol hk1 hk2 e1 e2 h2eq.symm
  | neutral =>
    cases hk2 : cc5DilutionWord x y t c2 with
    | active =>
      rw [cc5Attempt_colEdges_neutral_eq x y t c1 hk1 j1] at he1
      rw [cc5Attempt_colEdges_active_eq x y t c2 hk2 j2] at he2
      obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨e2, _, h2eq⟩ := Finset.mem_image.mp he2
      exact cc5Attempt_crossNA_ne x y t hx ht hcol hk1 hk2 e1 e2 h2eq.symm
    | neutral =>
      rw [cc5Attempt_colEdges_neutral_eq x y t c1 hk1 j1] at he1
      rw [cc5Attempt_colEdges_neutral_eq x y t c2 hk2 j2] at he2
      obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨e2, _, h2eq⟩ := Finset.mem_image.mp he2
      exact cc5Attempt_crossNN_ne x y t hx ht hcol hk1 hk2 e1 e2 h2eq.symm

-- Support reduction: only the own column and its predecessor can contribute.
lemma cc5Attempt_support_sum (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)] (j : Fin 3)
    (c0 : Fin (cc5DilutionColumnCount x y t)) (side0 : CC5Side)
    (u0 : cc5DilutionLocalVertex (cc5DilutionWord x y t c0)) :
    (((cc5DilutionAttainingEdgeSetOfTables x y t hx ht j).filter
      (fun e => (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) ∈ e))).card =
      (((cc5DilutionColEdges x y t c0 j).filter
        (fun e => (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) ∈ e))).card +
      (((cc5DilutionColEdges x y t (cc5DilutionPrev x y t c0) j).filter
        (fun e => (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) ∈ e))).card := by
  have hempty : ∀ c : Fin (cc5DilutionColumnCount x y t), c ≠ c0 →
      c ≠ cc5DilutionPrev x y t c0 →
      ((cc5DilutionColEdges x y t c j).filter
        (fun e => (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) ∈ e)) = ∅ := by
    intro c hc1 hc2
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he_img, he_v⟩ := Finset.mem_filter.mp he
    have hmem : (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) ∈ e := he_v
    have hcoord := cc5DilutionColEdges_endpoints x y t c j e he_img
      (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) hmem
    rcases hcoord with h | h
    · exact hc1 h.symm
    · have h2eq : cc5DilutionNext x y t c = c0 := h.symm
      have hcp : c = cc5DilutionPrev x y t c0 := by
        have h1 := cc5DilutionPrev_next x y t c
        rw [h2eq] at h1
        exact h1.symm
      exact hc2 hcp
  have hrestrict : (Finset.univ : Finset (Fin (cc5DilutionColumnCount x y t))).biUnion
      (fun c : Fin (cc5DilutionColumnCount x y t) =>
        ((cc5DilutionColEdges x y t c j).filter
          (fun e => (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) ∈ e))) =
      ({c0, cc5DilutionPrev x y t c0} : Finset (Fin (cc5DilutionColumnCount x y t))).biUnion
      (fun c : Fin (cc5DilutionColumnCount x y t) =>
        ((cc5DilutionColEdges x y t c j).filter
          (fun e => (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) ∈ e))) := by
    ext e
    constructor
    · intro he
      rw [Finset.mem_biUnion] at he
      obtain ⟨c, -, he⟩ := he
      by_cases h1 : c = c0
      · refine Finset.mem_biUnion.mpr ⟨c0, ?_, ?_⟩
        · simp
        · rw [h1] at he
          exact he
      by_cases h2 : c = cc5DilutionPrev x y t c0
      · refine Finset.mem_biUnion.mpr ⟨cc5DilutionPrev x y t c0, ?_, ?_⟩
        · simp
        · rw [h2] at he
          exact he
      rw [hempty c h1 h2] at he
      exact absurd he (by simp)
    · intro he
      rw [Finset.mem_biUnion] at he
      obtain ⟨c, hc, he⟩ := he
      rcases Finset.mem_insert.mp hc with h1 | h1
      · refine Finset.mem_biUnion.mpr ⟨c0, Finset.mem_univ _, ?_⟩
        rw [h1] at he
        exact he
      · refine Finset.mem_biUnion.mpr ⟨cc5DilutionPrev x y t c0, Finset.mem_univ _, ?_⟩
        rw [Finset.mem_singleton.mp h1] at he
        exact he
  have htwo : ({c0, cc5DilutionPrev x y t c0} :
      Finset (Fin (cc5DilutionColumnCount x y t))).biUnion
      (fun c : Fin (cc5DilutionColumnCount x y t) =>
        ((cc5DilutionColEdges x y t c j).filter
          (fun e => (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) ∈ e))) =
      ((fun c : Fin (cc5DilutionColumnCount x y t) =>
        ((cc5DilutionColEdges x y t c j).filter
          (fun e => (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) ∈ e))) c0 ∪
      (fun c : Fin (cc5DilutionColumnCount x y t) =>
        ((cc5DilutionColEdges x y t c j).filter
          (fun e => (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) ∈ e)))
        (cc5DilutionPrev x y t c0)) := by
    ext e
    constructor
    · intro he
      rw [Finset.mem_biUnion] at he
      obtain ⟨c, hc, he⟩ := he
      rcases Finset.mem_insert.mp hc with h1 | h1
      · rw [h1] at he
        exact Finset.mem_union_left _ he
      · rw [Finset.mem_singleton.mp h1] at he
        exact Finset.mem_union_right _ he
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · exact Finset.mem_biUnion.mpr ⟨c0, Finset.mem_insert_self _ _, he⟩
      · exact Finset.mem_biUnion.mpr ⟨cc5DilutionPrev x y t c0,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), he⟩
  have hne : c0 ≠ cc5DilutionPrev x y t c0 := by
    intro hcon
    have h1 := cc5DilutionNext_prev x y t c0
    rw [← hcon] at h1
    exact cc5Attempt_Next_ne_self x y t hx ht c0 h1
  have hdisj : Disjoint
      (((cc5DilutionColEdges x y t c0 j).filter
        (fun e => (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) ∈ e)))
      (((cc5DilutionColEdges x y t (cc5DilutionPrev x y t c0) j).filter
        (fun e => (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) ∈ e))) :=
    Disjoint.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
      (cc5Attempt_colEdges_disjoint x y t hx ht c0
        (cc5DilutionPrev x y t c0) hne j j)
  rw [cc5Attempt_attaining_eq_biUnion x y t hx ht j, Finset.filter_biUnion,
    hrestrict, htwo, Finset.card_union_of_disjoint hdisj]

lemma cc5Attempt_add_one_val4 (a : Fin 4) : (a + 1).val = (a.val + 1) % 4 := by
  rw [Fin.val_add, Fin.val_one']

-- Incidence at an active vertex.
lemma cc5Attempt_incident_active (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)] (j : Fin 3)
    (c0 : Fin (cc5DilutionColumnCount x y t)) (hk0 : cc5DilutionWord x y t c0 = .active)
    (side0 : CC5Side) (u0' : DVertexCC5) :
    (((cc5DilutionAttainingEdgeSetOfTables x y t hx ht j).filter
      (fun e => (⟨c0, side0, cc5DilutionActiveCast hk0 u0'⟩ :
        CC5DilutionVertex x y t) ∈ e))).card = 1 := by
  rw [cc5Attempt_support_sum x y t hx ht j c0 side0 (cc5DilutionActiveCast hk0 u0')]
  have hN' : cc5DilutionColumnCount x y t = 4 * (t * x) + 2 * (t * y) := by
    dsimp [cc5DilutionColumnCount]
    ring
  have h4tx : 4 * t * x = 4 * (t * x) := by ring
  have htx : 1 ≤ t * x := by
    have h1 : (1 : Nat) ≤ t := ht
    have h2 : (1 : Nat) ≤ x := hx
    have h := Nat.mul_le_mul h1 h2
    simpa using h
  have hc0A : c0.val < 4 * (t * x) := by
    have h := (cc5Attempt_word_active_iff x y t c0).mp hk0
    rw [h4tx] at h
    exact h
  have hph0 : (cc5ActiveColPhase x y t c0).val = c0.val % 4 := rfl
  by_cases hz : c0.val = 0
  · have hPrevEq := cc5Attempt_Prev_of_zero x y t c0 hz
    have hPrevVal : (cc5DilutionPrev x y t c0).val =
        cc5DilutionColumnCount x y t - 1 := by
      rw [hPrevEq]
    have hNP : cc5DilutionNext x y t (cc5DilutionPrev x y t c0) = c0 :=
      cc5DilutionNext_prev x y t c0
    by_cases hy : y = 0
    · have hty0 : t * y = 0 := by rw [hy, Nat.mul_zero]
      have hkP : cc5DilutionWord x y t (cc5DilutionPrev x y t c0) = .active :=
        (cc5Attempt_word_active_iff x y t _).mpr (by rw [h4tx]; omega)
      rw [cc5Attempt_ownCardActive x y t hx ht c0 hk0 j side0 u0',
        cc5Attempt_landCardAA x y t hx ht c0 hk0 _ hNP hkP j side0 u0']
      have hr0 : cc5ActiveColPhase x y t c0 = 0 := by
        apply Fin.ext
        show c0.val % 4 = 0
        omega
      have hrP : cc5ActiveColPhase x y t (cc5DilutionPrev x y t c0) = 3 := by
        apply Fin.ext
        show (cc5DilutionPrev x y t c0).val % 4 = 3
        omega
      rw [hr0, hrP]
      exact cc5_active_wrap_incidence j side0 u0'
    · have hypos : 0 < y := by omega
      have hty1 : 1 ≤ t * y := by
        have h1 : (1 : Nat) ≤ t := ht
        have h2 : (1 : Nat) ≤ y := hypos
        have h := Nat.mul_le_mul h1 h2
        simpa using h
      have hkP : cc5DilutionWord x y t (cc5DilutionPrev x y t c0) = .neutral :=
        (cc5Attempt_word_neutral_iff x y t _).mpr (by rw [h4tx]; omega)
      rw [cc5Attempt_ownCardActive x y t hx ht c0 hk0 j side0 u0',
        cc5Attempt_landCardAN x y t hx ht c0 hk0 _ hNP hkP j side0 u0']
      have hr0 : cc5ActiveColPhase x y t c0 = 0 := by
        apply Fin.ext
        show c0.val % 4 = 0
        omega
      have hsP : cc5NeutralColPhase x y t (cc5DilutionPrev x y t c0) = 1 := by
        apply Fin.ext
        show ((cc5DilutionPrev x y t c0).val - 4 * t * x) % 2 = 1
        rw [h4tx]
        omega
      rw [hr0, hsP]
      exact cc5_neutral_to_active_incidence j side0 u0'
  · have hpos : 0 < c0.val := by omega
    have hPrevEq := cc5Attempt_Prev_of_pos x y t c0 hpos
    have hPrevVal : (cc5DilutionPrev x y t c0).val = c0.val - 1 := by
      rw [hPrevEq]
    have hkP : cc5DilutionWord x y t (cc5DilutionPrev x y t c0) = .active :=
      (cc5Attempt_word_active_iff x y t _).mpr (by rw [h4tx]; omega)
    have hNP : cc5DilutionNext x y t (cc5DilutionPrev x y t c0) = c0 :=
      cc5DilutionNext_prev x y t c0
    have hphP : (cc5ActiveColPhase x y t (cc5DilutionPrev x y t c0)).val =
        (cc5DilutionPrev x y t c0).val % 4 := rfl
    rw [cc5Attempt_ownCardActive x y t hx ht c0 hk0 j side0 u0',
      cc5Attempt_landCardAA x y t hx ht c0 hk0 _ hNP hkP j side0 u0']
    by_cases hr0z : (cc5ActiveColPhase x y t c0).val = 0
    · have hr0 : cc5ActiveColPhase x y t c0 = 0 := by
        apply Fin.ext
        show c0.val % 4 = 0
        omega
      have hrP : cc5ActiveColPhase x y t (cc5DilutionPrev x y t c0) = 3 := by
        apply Fin.ext
        show (cc5DilutionPrev x y t c0).val % 4 = 3
        omega
      rw [hr0, hrP]
      exact cc5_active_wrap_incidence j side0 u0'
    · have hrP3 : (cc5ActiveColPhase x y t (cc5DilutionPrev x y t c0)).val < 3 := by
        show (cc5DilutionPrev x y t c0).val % 4 < 3
        omega
      have e1 : (⟨(cc5ActiveColPhase x y t (cc5DilutionPrev x y t c0)).val, hrP3⟩ :
          Fin 3).castSucc =
          cc5ActiveColPhase x y t (cc5DilutionPrev x y t c0) := by
        apply Fin.ext
        rfl
      have e2 : (⟨(cc5ActiveColPhase x y t (cc5DilutionPrev x y t c0)).val, hrP3⟩ :
          Fin 3).castSucc + 1 = cc5ActiveColPhase x y t c0 := by
        apply Fin.ext
        show (((⟨(cc5ActiveColPhase x y t (cc5DilutionPrev x y t c0)).val, hrP3⟩ :
          Fin 3).castSucc + 1 : Fin 4)).val = (cc5ActiveColPhase x y t c0).val
        rw [cc5Attempt_add_one_val4]
        show (((⟨(cc5ActiveColPhase x y t (cc5DilutionPrev x y t c0)).val, hrP3⟩ :
          Fin 3).castSucc).val + 1) % 4 = (cc5ActiveColPhase x y t c0).val
        omega
      rw [← e1, ← e2]
      exact cc5_active_internal_incidence j
        ⟨(cc5ActiveColPhase x y t (cc5DilutionPrev x y t c0)).val, hrP3⟩ side0 u0'

-- Incidence at a neutral vertex.
lemma cc5Attempt_incident_neutral (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)] (j : Fin 3)
    (c0 : Fin (cc5DilutionColumnCount x y t)) (hk0 : cc5DilutionWord x y t c0 = .neutral)
    (side0 : CC5Side) (u0' : NVertexCC5) :
    (((cc5DilutionAttainingEdgeSetOfTables x y t hx ht j).filter
      (fun e => (⟨c0, side0, cc5DilutionNeutralCast hk0 u0'⟩ :
        CC5DilutionVertex x y t) ∈ e))).card = 1 := by
  rw [cc5Attempt_support_sum x y t hx ht j c0 side0 (cc5DilutionNeutralCast hk0 u0')]
  have hN' : cc5DilutionColumnCount x y t = 4 * (t * x) + 2 * (t * y) := by
    dsimp [cc5DilutionColumnCount]
    ring
  have h4tx : 4 * t * x = 4 * (t * x) := by ring
  have htx : 1 ≤ t * x := by
    have h1 : (1 : Nat) ≤ t := ht
    have h2 : (1 : Nat) ≤ x := hx
    have h := Nat.mul_le_mul h1 h2
    simpa using h
  have hc0Age : 4 * (t * x) ≤ c0.val := by
    have h := (cc5Attempt_word_neutral_iff x y t c0).mp hk0
    rw [h4tx] at h
    omega
  have hpos : 0 < c0.val := by omega
  have hPrevEq := cc5Attempt_Prev_of_pos x y t c0 hpos
  have hPrevVal : (cc5DilutionPrev x y t c0).val = c0.val - 1 := by
    rw [hPrevEq]
  have hNP : cc5DilutionNext x y t (cc5DilutionPrev x y t c0) = c0 :=
    cc5DilutionNext_prev x y t c0
  have hs0val : (cc5NeutralColPhase x y t c0).val = (c0.val - 4 * t * x) % 2 := rfl
  have hsPval : (cc5NeutralColPhase x y t (cc5DilutionPrev x y t c0)).val =
      ((cc5DilutionPrev x y t c0).val - 4 * t * x) % 2 := rfl
  by_cases hcA : c0.val = 4 * (t * x)
  · have hkP : cc5DilutionWord x y t (cc5DilutionPrev x y t c0) = .active :=
      (cc5Attempt_word_active_iff x y t _).mpr (by rw [h4tx]; omega)
    rw [cc5Attempt_ownCardNeutral x y t hx ht c0 hk0 j side0 u0',
      cc5Attempt_landCardNA x y t hx ht c0 hk0 _ hNP hkP j side0 u0']
    have hs0 : cc5NeutralColPhase x y t c0 = 0 := by
      apply Fin.ext
      show (c0.val - 4 * t * x) % 2 = 0
      omega
    have hrP : cc5ActiveColPhase x y t (cc5DilutionPrev x y t c0) = 3 := by
      apply Fin.ext
      show (cc5DilutionPrev x y t c0).val % 4 = 3
      omega
    rw [hs0, hrP]
    exact cc5_active_to_neutral_incidence j side0 u0'
  · have hcAgt : 4 * (t * x) < c0.val := by omega
    have hkP : cc5DilutionWord x y t (cc5DilutionPrev x y t c0) = .neutral :=
      (cc5Attempt_word_neutral_iff x y t _).mpr (by rw [h4tx]; omega)
    rw [cc5Attempt_ownCardNeutral x y t hx ht c0 hk0 j side0 u0',
      cc5Attempt_landCardNN x y t hx ht c0 hk0 _ hNP hkP j side0 u0']
    by_cases hs1 : (cc5NeutralColPhase x y t c0).val = 1
    · have hs0 : cc5NeutralColPhase x y t c0 = 1 := by
        apply Fin.ext
        show (c0.val - 4 * t * x) % 2 = 1
        omega
      have hsP : cc5NeutralColPhase x y t (cc5DilutionPrev x y t c0) = 0 := by
        apply Fin.ext
        show ((cc5DilutionPrev x y t c0).val - 4 * t * x) % 2 = 0
        omega
      rw [hs0, hsP]
      exact cc5_neutral_internal_incidence j side0 u0'
    · have hlt : (cc5NeutralColPhase x y t c0).val < 2 :=
        (cc5NeutralColPhase x y t c0).isLt
      have hs0 : cc5NeutralColPhase x y t c0 = 0 := by
        apply Fin.ext
        show (c0.val - 4 * t * x) % 2 = 0
        omega
      have hsP : cc5NeutralColPhase x y t (cc5DilutionPrev x y t c0) = 1 := by
        apply Fin.ext
        show ((cc5DilutionPrev x y t c0).val - 4 * t * x) % 2 = 1
        omega
      rw [hs0, hsP]
      exact cc5_neutral_wrap_incidence j side0 u0'

lemma cc5Attempt_incident (x y t : Nat) (hx : 0 < x) (ht : 0 < t) (j : Fin 3)
    (v : CC5DilutionVertex x y t) :
    (((cc5DilutionAttainingEdgeSetOfTables x y t hx ht j).filter
      (fun e => v ∈ e))).card = 1 := by
  have := cc5Attempt_NeZero x y t hx ht
  cases hkind : cc5DilutionWord x y t v.1 with
  | active =>
    obtain ⟨c0, side0, u0⟩ := v
    have hk0 : cc5DilutionWord x y t c0 = .active := hkind
    obtain ⟨u0', hpre⟩ := cc5Attempt_activeCast_surjective _ hk0 u0
    have hveq : (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) =
        (⟨c0, side0, cc5DilutionActiveCast hk0 u0'⟩ : CC5DilutionVertex x y t) :=
      congrArg
        (fun u : cc5DilutionLocalVertex (cc5DilutionWord x y t c0) =>
          (⟨c0, side0, u⟩ : CC5DilutionVertex x y t)) hpre.symm
    rw [hveq]
    exact cc5Attempt_incident_active x y t hx ht j c0 hk0 side0 u0'
  | neutral =>
    obtain ⟨c0, side0, u0⟩ := v
    have hk0 : cc5DilutionWord x y t c0 = .neutral := hkind
    obtain ⟨u0', hpre⟩ := cc5Attempt_neutralCast_surjective _ hk0 u0
    have hveq : (⟨c0, side0, u0⟩ : CC5DilutionVertex x y t) =
        (⟨c0, side0, cc5DilutionNeutralCast hk0 u0'⟩ : CC5DilutionVertex x y t) :=
      congrArg
        (fun u : cc5DilutionLocalVertex (cc5DilutionWord x y t c0) =>
          (⟨c0, side0, u⟩ : CC5DilutionVertex x y t)) hpre.symm
    rw [hveq]
    exact cc5Attempt_incident_neutral x y t hx ht j c0 hk0 side0 u0'

-- Perfect-matching half of `cc5DilutionAttainingEdgeSetOfTables_isPerfectMatching`.
theorem cc5Attempt_isPerfectMatching
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) (j : Fin 3) :
    Cubic.Matching.IsPerfectMatchingEdges (cc5DilutionGraph x y t) (cc5DilutionAttainingEdgeSetOfTables x y t hx ht j) := by
  refine ⟨cc5DilutionAttainingEdgeSetOfTables_subset x y t hx ht j, ?_⟩
  intro v
  exact cc5Attempt_incident x y t hx ht j v

-- Active per-column union values as a Nat function.
def cc5AttemptGnat : Nat -> Nat
  | k =>
    match k % 4 with
    | 0 => 69
    | 1 => 70
    | 2 => 68
    | _ => 71

lemma cc5Attempt_matchPhase_agree (r : Fin 4) :
    (match r with
      | (0 : Fin 4) => (69 : Nat)
      | (1 : Fin 4) => 70
      | (2 : Fin 4) => 68
      | (3 : Fin 4) => 71) =
      match r.val with
      | 0 => (69 : Nat)
      | 1 => 70
      | 2 => 68
      | _ => 71 := by
  fin_cases r <;> decide

-- Per-column triple-union card in Nat terms.
lemma cc5Attempt_perColumnCard (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    ((cc5DilutionColEdges x y t c 0 ∪ cc5DilutionColEdges x y t c 1 ∪
      cc5DilutionColEdges x y t c 2)).card =
      if _h : c.val < 4 * t * x then cc5AttemptGnat c.val else 21 := by
  split_ifs with h
  · have hk : cc5DilutionWord x y t c = .active := by
      dsimp [cc5DilutionWord]
      rw [ite_eq_left h]
    have hunion : (cc5DilutionColEdges x y t c 0 ∪ cc5DilutionColEdges x y t c 1 ∪
        cc5DilutionColEdges x y t c 2) =
        (((cc5ActiveTemplateEdges 0 (cc5ActiveColPhase x y t c)).toFinset ∪
          (cc5ActiveTemplateEdges 1 (cc5ActiveColPhase x y t c)).toFinset ∪
          (cc5ActiveTemplateEdges 2 (cc5ActiveColPhase x y t c)).toFinset).image
          (realizeActiveEdge x y t c hk)) := by
      rw [cc5Attempt_colEdges_active_eq x y t c hk 0,
        cc5Attempt_colEdges_active_eq x y t c hk 1,
        cc5Attempt_colEdges_active_eq x y t c hk 2,
        ← Finset.image_union, ← Finset.image_union]
    rw [hunion,
      Finset.card_image_of_injOn
        (cc5Attempt_active_injOn_union x y t hx ht c hk
          (cc5ActiveColPhase x y t c)),
      cc5ActiveTemplate_union_card]
    have hbr := cc5Attempt_matchPhase_agree (cc5ActiveColPhase x y t c)
    have hph : (cc5ActiveColPhase x y t c).val = c.val % 4 := rfl
    have hG : cc5AttemptGnat c.val =
        (match c.val % 4 with | 0 => (69 : Nat) | 1 => 70 | 2 => 68 | _ => 71) := rfl
    rw [hph] at hbr
    rw [hG]
    exact hbr
  · have hk : cc5DilutionWord x y t c = .neutral := by
      dsimp [cc5DilutionWord]
      rw [ite_eq_right h]
    have hunion : (cc5DilutionColEdges x y t c 0 ∪ cc5DilutionColEdges x y t c 1 ∪
        cc5DilutionColEdges x y t c 2) =
        (((cc5NeutralTemplateEdges 0 (cc5NeutralColPhase x y t c)).toFinset ∪
          (cc5NeutralTemplateEdges 1 (cc5NeutralColPhase x y t c)).toFinset ∪
          (cc5NeutralTemplateEdges 2 (cc5NeutralColPhase x y t c)).toFinset).image
          (realizeNeutralEdge x y t c hk)) := by
      rw [cc5Attempt_colEdges_neutral_eq x y t c hk 0,
        cc5Attempt_colEdges_neutral_eq x y t c hk 1,
        cc5Attempt_colEdges_neutral_eq x y t c hk 2,
        ← Finset.image_union, ← Finset.image_union]
    rw [hunion,
      Finset.card_image_of_injOn
        (cc5Attempt_neutral_injOn_union x y t hx ht c hk
          (cc5NeutralColPhase x y t c)),
      cc5NeutralTemplate_union_card]

lemma cc5Attempt_biUnion_union {α : Type*} {β : Type*} [DecidableEq β] (s : Finset α)
    (f g : α → Finset β) :
    s.biUnion f ∪ s.biUnion g = s.biUnion (fun a => f a ∪ g a) := by
  ext e
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (⟨i, hi, hf⟩ | ⟨i, hi, hg⟩)
    · exact ⟨i, hi, Or.inl hf⟩
    · exact ⟨i, hi, Or.inr hg⟩
  · rintro ⟨i, hi, hf | hg⟩
    · exact Or.inl ⟨i, hi, hf⟩
    · exact Or.inr ⟨i, hi, hg⟩

lemma cc5Attempt_blockSum (M : Nat) :
    ∑ k ∈ Finset.range (4 * M), cc5AttemptGnat k = M * 278 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : 4 * (M + 1) = 4 * M + 4 := by ring
    have h2 := Finset.sum_range_add_sum_Ico (fun k => cc5AttemptGnat k)
      (show 4 * M ≤ 4 * M + 4 by omega)
    have hIco : ∑ k ∈ Finset.Ico (4 * M) (4 * M + 4), cc5AttemptGnat k = 278 := by
      have himg : Finset.Ico (4 * M) (4 * M + 4) =
          (Finset.range 4).image (fun i => 4 * M + i) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro h
          exact ⟨k - 4 * M, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [himg, Finset.sum_image (by
        intro a _ b _ hab
        dsimp at hab
        omega)]
      have e0 : (4 * M + 0) % 4 = 0 := by omega
      have e1 : (4 * M + 1) % 4 = 1 := by omega
      have e2 : (4 * M + 2) % 4 = 2 := by omega
      have e3 : (4 * M + 3) % 4 = 3 := by omega
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, cc5AttemptGnat, e0, e1, e2, e3]
    rw [hsplit, ← h2, ih, hIco]
    ring

-- Covered half of `cc5DilutionAttainingEdgeSetOfTables_covered`.
theorem cc5Attempt_covered
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (cc5DilutionAttainingEdgeSetOfTables x y t hx ht 0 ∪
      cc5DilutionAttainingEdgeSetOfTables x y t hx ht 1 ∪
      cc5DilutionAttainingEdgeSetOfTables x y t hx ht 2).card =
        dilutionCoverage cc5DilutionData x y t := by
  have := cc5Attempt_NeZero x y t hx ht
  have hN' : cc5DilutionColumnCount x y t = 4 * (t * x) + 2 * (t * y) := by
    dsimp [cc5DilutionColumnCount]
    ring
  have h4tx : 4 * t * x = 4 * (t * x) := by ring
  have hA_le_N : 4 * t * x ≤ cc5DilutionColumnCount x y t := by omega
  have hgroup : (cc5DilutionAttainingEdgeSetOfTables x y t hx ht 0 ∪
      cc5DilutionAttainingEdgeSetOfTables x y t hx ht 1 ∪
      cc5DilutionAttainingEdgeSetOfTables x y t hx ht 2) =
      Finset.univ.biUnion (fun c =>
        cc5DilutionColEdges x y t c 0 ∪ cc5DilutionColEdges x y t c 1 ∪
          cc5DilutionColEdges x y t c 2) := by
    simp only [cc5Attempt_attaining_eq_biUnion, cc5Attempt_biUnion_union]
  have hblocks : ((Finset.univ :
      Finset (Fin (cc5DilutionColumnCount x y t))) : Set _).PairwiseDisjoint
      (fun c => cc5DilutionColEdges x y t c 0 ∪ cc5DilutionColEdges x y t c 1 ∪
        cc5DilutionColEdges x y t c 2) := by
    intro a _ b _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hea heb
    obtain ⟨j1, hj1⟩ : ∃ j : Fin 3, e ∈ cc5DilutionColEdges x y t a j := by
      rcases Finset.mem_union.mp hea with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨j2, hj2⟩ : ∃ j : Fin 3, e ∈ cc5DilutionColEdges x y t b j := by
      rcases Finset.mem_union.mp heb with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    exact Finset.disjoint_left.mp
      (cc5Attempt_colEdges_disjoint x y t hx ht a b hne j1 j2) hj1 hj2
  rw [hgroup, Finset.card_biUnion hblocks]
  have hsum1 : (∑ c : Fin (cc5DilutionColumnCount x y t),
      (cc5DilutionColEdges x y t c 0 ∪ cc5DilutionColEdges x y t c 1 ∪
        cc5DilutionColEdges x y t c 2).card) =
      ∑ k ∈ Finset.range (cc5DilutionColumnCount x y t),
        (if h : k < 4 * t * x then cc5AttemptGnat k else 21) := by
    have hcongr : ∀ c : Fin (cc5DilutionColumnCount x y t),
        c ∈ Finset.univ →
        (cc5DilutionColEdges x y t c 0 ∪ cc5DilutionColEdges x y t c 1 ∪
          cc5DilutionColEdges x y t c 2).card =
          (if h : c.val < 4 * t * x then cc5AttemptGnat c.val else 21) :=
      fun c _ => cc5Attempt_perColumnCard x y t hx ht c
    rw [Finset.sum_congr rfl hcongr]
    exact Fin.sum_univ_eq_sum_range
      (fun k => if h : k < 4 * t * x then cc5AttemptGnat k else 21) _
  rw [hsum1]
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun k => if h : k < 4 * t * x then cc5AttemptGnat k else 21) hA_le_N
  have hact : ∑ k ∈ Finset.range (4 * t * x),
      (if h : k < 4 * t * x then cc5AttemptGnat k else 21) =
      ∑ k ∈ Finset.range (4 * t * x), cc5AttemptGnat k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [dite_eq_left (Finset.mem_range.mp hk)]
  have hneut : ∑ k ∈ Finset.Ico (4 * t * x) (cc5DilutionColumnCount x y t),
      (if h : k < 4 * t * x then cc5AttemptGnat k else 21) =
      ∑ k ∈ Finset.Ico (4 * t * x) (cc5DilutionColumnCount x y t), 21 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hle : 4 * t * x ≤ k := (Finset.mem_Ico.mp hk).1
    rw [dite_eq_right (by omega)]
  rw [← hsplit, hact, hneut, Finset.sum_const, Nat.card_Ico]
  have hactSum : ∑ k ∈ Finset.range (4 * t * x), cc5AttemptGnat k = (t * x) * 278 := by
    rw [h4tx]
    exact cc5Attempt_blockSum (t * x)
  have hNA : cc5DilutionColumnCount x y t - 4 * t * x = 2 * (t * y) := by omega
  rw [hactSum, hNA]
  simp only [nsmul_eq_mul]
  dsimp [dilutionCoverage, cc5DilutionData]
  ring

theorem cc5DilutionAttainingEdgeSetOfTables_isPerfectMatching
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) (j : Fin 3) :
    Cubic.Matching.IsPerfectMatchingEdges (cc5DilutionGraph x y t) (cc5DilutionAttainingEdgeSetOfTables x y t hx ht j) :=
  cc5Attempt_isPerfectMatching x y t hx ht j

theorem cc5DilutionAttainingEdgeSetOfTables_covered
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (cc5DilutionAttainingEdgeSetOfTables x y t hx ht 0 ∪
      cc5DilutionAttainingEdgeSetOfTables x y t hx ht 1 ∪
      cc5DilutionAttainingEdgeSetOfTables x y t hx ht 2).card =
        dilutionCoverage cc5DilutionData x y t :=
  cc5Attempt_covered x y t hx ht

end SnarkBounds
