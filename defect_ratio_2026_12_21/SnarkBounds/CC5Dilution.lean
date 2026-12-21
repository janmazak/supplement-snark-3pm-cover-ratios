module

public import Cubic.GraphData
public import SnarkBounds.IntervalDilution
public import SnarkBounds.MatchingCertificate
public import SnarkBounds.BlockJunctionWalk
public import Cubic.Basic
public import SnarkBounds.CC5Construction
public import SnarkBounds.FourPoleClosureGirth

@[expose] public section


/-!
# The cyclic-connectivity-5 neutral dilution

This module corresponds to `thm:cc5interval`. It shares the terminal roles and
joining pattern of `cc5Lift`, while allowing the exact seven-vertex neutral
five-pole in selected columns.
-/

namespace SnarkBounds

open SimpleGraph Finset

abbrev NVertexCC5 := Fin 7

def nInternalEdges : Finset (Sym2 NVertexCC5) :=
  ([s(0,1), s(0,5), s(1,6), s(2,4), s(2,5), s(3,5), s(3,6),
    s(4,6)] : List (Sym2 NVertexCC5)).toFinset

def nGraphCC5 : SimpleGraph NVertexCC5 := Cubic.GraphData.graphOfEdgeFinset nInternalEdges

instance nGraphCC5DecidableAdj : DecidableRel nGraphCC5.Adj :=
  Cubic.GraphData.graphOfEdgeFinsetDecidableAdj nInternalEdges

/-- Fixed terminal order `(u,v,w,x,y) = (1,2,3,4,0)`. -/
def nTerminalVertex : DTerminal -> NVertexCC5
  | .u => 1
  | .v => 2
  | .w => 3
  | .x => 4
  | .y => 0

theorem nTerminalVertex_injective : Function.Injective nTerminalVertex := by
  intro a b h
  have key : ∀ a b : DTerminal, nTerminalVertex a = nTerminalVertex b → a = b := by
    decide +kernel
  exact key a b h

lemma nGraphCC5_edgeFinset_eq : nGraphCC5.edgeFinset = nInternalEdges :=
  Cubic.GraphData.graphOfEdgeFinset_edgeFinset nInternalEdges (by decide)

theorem nGraphCC5_terminal_degree (s : DTerminal) :
    (SimpleGraph.incident nGraphCC5 (nTerminalVertex s)).card = 2 := by
  rw [SimpleGraph.incident, nGraphCC5_edgeFinset_eq]
  fin_cases s <;> decide

theorem nGraphCC5_nonterminal_degree (z : NVertexCC5)
    (h : ∀ s, z ≠ nTerminalVertex s) :
    (SimpleGraph.incident nGraphCC5 z).card = 3 := by
  rw [SimpleGraph.incident, nGraphCC5_edgeFinset_eq]
  revert z h
  decide

inductive CC5DilutionKind
  | active | neutral
  deriving DecidableEq, Repr

instance : Fintype CC5DilutionKind where
  elems := {.active, .neutral}
  complete := by
    intro k
    cases k <;> simp

def cc5DilutionLocalVertex : CC5DilutionKind -> Type
  | .active => DVertexCC5
  | .neutral => NVertexCC5

instance (k : CC5DilutionKind) : Fintype (cc5DilutionLocalVertex k) := by
  cases k
  · change Fintype DVertexCC5
    infer_instance
  · change Fintype NVertexCC5
    infer_instance

instance (k : CC5DilutionKind) : DecidableEq (cc5DilutionLocalVertex k) := by
  cases k
  · change DecidableEq DVertexCC5
    infer_instance
  · change DecidableEq NVertexCC5
    infer_instance

def cc5DilutionLocalGraph : (k : CC5DilutionKind) ->
    SimpleGraph (cc5DilutionLocalVertex k)
  | .active => dGraph
  | .neutral => nGraphCC5

/-- Transport a D-pole vertex into a column known to be active.  Keeping this
dependent cast behind a named function makes embeddings of active columns
usable without asking downstream proofs to manipulate `Eq.rec` terms. -/
def cc5DilutionActiveCast {k : CC5DilutionKind} (hk : k = .active) :
    DVertexCC5 -> cc5DilutionLocalVertex k :=
  fun u => cast (congrArg cc5DilutionLocalVertex hk.symm) u

lemma cc5DilutionActiveCast_injective {k : CC5DilutionKind}
    (hk : k = .active) : Function.Injective (cc5DilutionActiveCast hk) := by
  cases hk
  intro u v huv
  exact huv

lemma cc5DilutionActiveCast_adj {k : CC5DilutionKind}
    (hk : k = .active) {u v : DVertexCC5} (huv : dGraph.Adj u v) :
    (cc5DilutionLocalGraph k).Adj
      (cc5DilutionActiveCast hk u) (cc5DilutionActiveCast hk v) := by
  cases hk
  exact huv

/-- Transport a neutral-pole vertex into a column known to be neutral. -/
def cc5DilutionNeutralCast {k : CC5DilutionKind} (hk : k = .neutral) :
    NVertexCC5 -> cc5DilutionLocalVertex k :=
  fun u => cast (congrArg cc5DilutionLocalVertex hk.symm) u

lemma cc5DilutionNeutralCast_injective {k : CC5DilutionKind}
    (hk : k = .neutral) : Function.Injective (cc5DilutionNeutralCast hk) := by
  cases hk
  intro u v huv
  exact huv

lemma cc5DilutionNeutralCast_adj {k : CC5DilutionKind}
    (hk : k = .neutral) {u v : NVertexCC5} (huv : nGraphCC5.Adj u v) :
    (cc5DilutionLocalGraph k).Adj
      (cc5DilutionNeutralCast hk u) (cc5DilutionNeutralCast hk v) := by
  cases hk
  exact huv

noncomputable instance (k : CC5DilutionKind) :
    DecidableRel (cc5DilutionLocalGraph k).Adj := by
  cases k
  · exact dGraphDecidableAdj
  · exact nGraphCC5DecidableAdj

def cc5DilutionTerminal (k : CC5DilutionKind) :
    DTerminal -> cc5DilutionLocalVertex k := by
  cases k
  · exact dTerminalVertex
  · exact nTerminalVertex

lemma cc5DilutionTerminal_injective (k : CC5DilutionKind) :
    Function.Injective (cc5DilutionTerminal k) := by
  cases k
  · exact dTerminalVertex_injective
  · exact nTerminalVertex_injective

lemma cc5DilutionTerminal_eq_iff (k : CC5DilutionKind) (a b : DTerminal) :
    cc5DilutionTerminal k a = cc5DilutionTerminal k b ↔ a = b :=
  (cc5DilutionTerminal_injective k).eq_iff

/-- Active casts preserve the ordered terminal map. -/
lemma cc5DilutionActiveCast_terminal {k : CC5DilutionKind}
    (hk : k = .active) (s : DTerminal) :
    cc5DilutionActiveCast hk (dTerminalVertex s) =
      cc5DilutionTerminal k s := by
  cases hk
  rfl

/-- Neutral casts preserve the ordered terminal map. -/
lemma cc5DilutionNeutralCast_terminal {k : CC5DilutionKind}
    (hk : k = .neutral) (s : DTerminal) :
    cc5DilutionNeutralCast hk (nTerminalVertex s) =
      cc5DilutionTerminal k s := by
  cases hk
  rfl

def cc5DilutionColumnCount (x y t : Nat) : Nat := 4 * t * x + 2 * t * y

def cc5DilutionWord (x y t : Nat) :
    Fin (cc5DilutionColumnCount x y t) -> CC5DilutionKind :=
  fun i => if i.val < 4 * t * x then .active else .neutral

abbrev CC5DilutionVertex (x y t : Nat) :=
  (i : Fin (cc5DilutionColumnCount x y t)) ×'
    (CC5Side × cc5DilutionLocalVertex (cc5DilutionWord x y t i))

lemma cc5DilutionSide_eq_of_eq {x y t : Nat}
    {a b : CC5DilutionVertex x y t} (h : a = b) :
    a.2.1 = b.2.1 := congrArg (fun z => z.2.1) h

def cc5DilutionNext (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (i : Fin (cc5DilutionColumnCount x y t)) :
    Fin (cc5DilutionColumnCount x y t) :=
  ⟨(i.val + 1) % cc5DilutionColumnCount x y t,
    Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩

def cc5DilutionInternalRel (x y t : Nat)
    (a b : CC5DilutionVertex x y t) : Prop :=
  ∃ i side u v,
    a = ⟨i, side, u⟩ ∧ b = ⟨i, side, v⟩ ∧
      (cc5DilutionLocalGraph (cc5DilutionWord x y t i)).Adj u v

def cc5DilutionJoiningRel (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (a b : CC5DilutionVertex x y t) : Prop :=
  ∃ i,
    let k := cc5DilutionWord x y t i
    let j := cc5DilutionNext x y t i
    let k' := cc5DilutionWord x y t j
    (a = ⟨i, .A, cc5DilutionTerminal k .w⟩ ∧
      b = ⟨i, .B, cc5DilutionTerminal k .w⟩) ∨
    (b = ⟨i, .A, cc5DilutionTerminal k .w⟩ ∧
      a = ⟨i, .B, cc5DilutionTerminal k .w⟩) ∨
    (a = ⟨i, .A, cc5DilutionTerminal k .u⟩ ∧
      b = ⟨j, .B, cc5DilutionTerminal k' .v⟩) ∨
    (b = ⟨i, .A, cc5DilutionTerminal k .u⟩ ∧
      a = ⟨j, .B, cc5DilutionTerminal k' .v⟩) ∨
    (a = ⟨i, .A, cc5DilutionTerminal k .v⟩ ∧
      b = ⟨j, .B, cc5DilutionTerminal k' .x⟩) ∨
    (b = ⟨i, .A, cc5DilutionTerminal k .v⟩ ∧
      a = ⟨j, .B, cc5DilutionTerminal k' .x⟩) ∨
    (a = ⟨i, .B, cc5DilutionTerminal k .y⟩ ∧
      b = ⟨j, .A, cc5DilutionTerminal k' .x⟩) ∨
    (b = ⟨i, .B, cc5DilutionTerminal k .y⟩ ∧
      a = ⟨j, .A, cc5DilutionTerminal k' .x⟩) ∨
    (a = ⟨i, .B, cc5DilutionTerminal k .u⟩ ∧
      b = ⟨j, .A, cc5DilutionTerminal k' .y⟩) ∨
    (b = ⟨i, .B, cc5DilutionTerminal k .u⟩ ∧
      a = ⟨j, .A, cc5DilutionTerminal k' .y⟩)

noncomputable def cc5DilutionGraph (x y t : Nat) :
    SimpleGraph (CC5DilutionVertex x y t) :=
  if h : 0 < cc5DilutionColumnCount x y t then
    letI : NeZero (cc5DilutionColumnCount x y t) := ⟨Nat.ne_of_gt h⟩
    SimpleGraph.fromRel fun a b =>
      cc5DilutionInternalRel x y t a b ∨ cc5DilutionJoiningRel x y t a b
  else ⊥

noncomputable instance cc5DilutionGraphDecidableAdj (x y t : Nat) :
    DecidableRel (cc5DilutionGraph x y t).Adj := Classical.decRel _

lemma cc5DilutionColumnCount_pos (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    0 < cc5DilutionColumnCount x y t := by
  dsimp [cc5DilutionColumnCount]
  have : 0 < 4 * t * x := by positivity
  omega

lemma cc5DilutionGraph_eq_fromRel (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)] :
    cc5DilutionGraph x y t =
      SimpleGraph.fromRel (fun a b =>
        cc5DilutionInternalRel x y t a b ∨ cc5DilutionJoiningRel x y t a b) := by
  dsimp [cc5DilutionGraph]
  rw [dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne _))]

def cc5DilutionPrev (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (i : Fin (cc5DilutionColumnCount x y t)) :
    Fin (cc5DilutionColumnCount x y t) :=
  i - 1

lemma cc5DilutionNext_prev (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)] (i : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionNext x y t (cc5DilutionPrev x y t i) = i := by
  have hnext (j : Fin (cc5DilutionColumnCount x y t)) :
      cc5DilutionNext x y t j = j + 1 := by
    apply Fin.ext
    simp [cc5DilutionNext, Fin.val_add]
  rw [hnext]
  exact sub_add_cancel i 1

lemma cc5DilutionPrev_next (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)] (i : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionPrev x y t (cc5DilutionNext x y t i) = i := by
  have hnext (j : Fin (cc5DilutionColumnCount x y t)) :
      cc5DilutionNext x y t j = j + 1 := by
    apply Fin.ext
    simp [cc5DilutionNext, Fin.val_add]
  rw [hnext]
  exact add_sub_cancel_right i 1

def cc5DilutionExternalNeighbor (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (i : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal) :
    CC5DilutionVertex x y t := by
  let j := cc5DilutionNext x y t i
  let p := cc5DilutionPrev x y t i
  cases side with
  | A =>
    cases s with
    | u => exact ⟨j, .B, cc5DilutionTerminal (cc5DilutionWord x y t j) .v⟩
    | v => exact ⟨j, .B, cc5DilutionTerminal (cc5DilutionWord x y t j) .x⟩
    | w => exact ⟨i, .B, cc5DilutionTerminal (cc5DilutionWord x y t i) .w⟩
    | x => exact ⟨p, .B, cc5DilutionTerminal (cc5DilutionWord x y t p) .y⟩
    | y => exact ⟨p, .B, cc5DilutionTerminal (cc5DilutionWord x y t p) .u⟩
  | B =>
    cases s with
    | u => exact ⟨j, .A, cc5DilutionTerminal (cc5DilutionWord x y t j) .y⟩
    | v => exact ⟨p, .A, cc5DilutionTerminal (cc5DilutionWord x y t p) .u⟩
    | w => exact ⟨i, .A, cc5DilutionTerminal (cc5DilutionWord x y t i) .w⟩
    | x => exact ⟨p, .A, cc5DilutionTerminal (cc5DilutionWord x y t p) .v⟩
    | y => exact ⟨j, .A, cc5DilutionTerminal (cc5DilutionWord x y t j) .x⟩

def cc5DilutionLocalEmbedding (x y t : Nat)
    (i : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) :
    cc5DilutionLocalVertex (cc5DilutionWord x y t i) ↪
      CC5DilutionVertex x y t :=
  { toFun := fun u => ⟨i, side, u⟩
    inj' := by
      intro u v huv
      have hpair : (side, u) = (side, v) := eq_of_heq (PSigma.mk.inj huv).2
      exact congrArg Prod.snd hpair }

noncomputable def cc5DilutionInternalNeighbors (x y t : Nat)
    (i : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (u : cc5DilutionLocalVertex (cc5DilutionWord x y t i)) :
    Finset (CC5DilutionVertex x y t) :=
  ((cc5DilutionLocalGraph (cc5DilutionWord x y t i)).neighborFinset u).image
    (cc5DilutionLocalEmbedding x y t i side)

noncomputable def cc5DilutionExternalNeighbors (x y t : Nat) (z : CC5DilutionVertex x y t)
    (_hx : 0 < x) (_ht : 0 < t) : Finset (CC5DilutionVertex x y t) :=
  (cc5DilutionGraph x y t).neighborFinset z \
    cc5DilutionInternalNeighbors x y t z.1 z.2.1 z.2.2

lemma cc5DilutionInternalNeighbors_subset (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t) (i : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (u : cc5DilutionLocalVertex (cc5DilutionWord x y t i)) :
    cc5DilutionInternalNeighbors x y t i side u ⊆
      (cc5DilutionGraph x y t).neighborFinset
        (⟨i, side, u⟩ : CC5DilutionVertex x y t) := by
  intro z hz
  rw [cc5DilutionInternalNeighbors, Finset.mem_image] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  let : NeZero (cc5DilutionColumnCount x y t) :=
    ⟨Nat.ne_of_gt (cc5DilutionColumnCount_pos x y t hx ht)⟩
  have hadj : (cc5DilutionGraph x y t).Adj
      (⟨i, side, u⟩ : CC5DilutionVertex x y t)
      (⟨i, side, v⟩ : CC5DilutionVertex x y t) := by
    rw [cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
    have hvadj : (cc5DilutionLocalGraph (cc5DilutionWord x y t i)).Adj u v :=
      (SimpleGraph.mem_neighborFinset
        (cc5DilutionLocalGraph (cc5DilutionWord x y t i)) u v).mp hv
    have hne : (⟨i, side, u⟩ : CC5DilutionVertex x y t) ≠
        ⟨i, side, v⟩ := by
      intro h
      have hpair : (side, u) = (side, v) := eq_of_heq (PSigma.mk.inj h).2
      exact hvadj.ne (congrArg Prod.snd hpair)
    exact ⟨hne, Or.inl (Or.inl (show cc5DilutionInternalRel x y t
        (⟨i, side, u⟩ : CC5DilutionVertex x y t)
        (⟨i, side, v⟩ : CC5DilutionVertex x y t) from
      ⟨i, side, u, v, rfl, rfl, hvadj⟩))⟩
  exact (SimpleGraph.mem_neighborFinset (cc5DilutionGraph x y t)
    (⟨i, side, u⟩ : CC5DilutionVertex x y t)
    (⟨i, side, v⟩ : CC5DilutionVertex x y t)).mpr hadj

lemma cc5Dilution_neighborFinset_union_internal_external
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (i : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (u : cc5DilutionLocalVertex (cc5DilutionWord x y t i)) :
    (cc5DilutionGraph x y t).neighborFinset
        (⟨i, side, u⟩ : CC5DilutionVertex x y t) =
      cc5DilutionInternalNeighbors x y t i side u ∪
        cc5DilutionExternalNeighbors x y t ⟨i, side, u⟩ hx ht := by
  unfold cc5DilutionExternalNeighbors
  rw [Finset.union_sdiff_of_subset]
  exact cc5DilutionInternalNeighbors_subset x y t hx ht i side u

lemma cc5DilutionInternalNeighbors_disjoint_external
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (i : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (u : cc5DilutionLocalVertex (cc5DilutionWord x y t i)) :
    Disjoint (cc5DilutionInternalNeighbors x y t i side u)
      (cc5DilutionExternalNeighbors x y t ⟨i, side, u⟩ hx ht) := by
  rw [Finset.disjoint_left]
  intro z hzInternal hzExternal
  exact (Finset.mem_sdiff.mp hzExternal).2 hzInternal

lemma cc5DilutionJoiningRel_symm {x y t : Nat}
    [NeZero (cc5DilutionColumnCount x y t)]
    {a b : CC5DilutionVertex x y t} (h : cc5DilutionJoiningRel x y t a b) :
    cc5DilutionJoiningRel x y t b a := by
  obtain ⟨i0, h0⟩ := h
  refine ⟨i0, ?_⟩
  rcases h0 with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))))))

lemma cc5DilutionJoiningRel_side_ne {x y t : Nat}
    [NeZero (cc5DilutionColumnCount x y t)]
    {a b : CC5DilutionVertex x y t} (h : cc5DilutionJoiningRel x y t a b) :
    a.2.1 ≠ b.2.1 := by
  obtain ⟨i0, h0⟩ := h
  rcases h0 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals
    intro hcon
    cases hcon

lemma cc5DilutionJoiningRel_forward (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (i : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal) :
    cc5DilutionJoiningRel x y t
      ⟨i, side, cc5DilutionTerminal (cc5DilutionWord x y t i) s⟩
      (cc5DilutionExternalNeighbor x y t i side s) := by
  cases side with
  | A =>
    cases s with
    | u => refine ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    | v => refine ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    | w => refine ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    | x =>
      refine ⟨cc5DilutionPrev x y t i,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))⟩
      exact ⟨rfl, by rw [cc5DilutionNext_prev]⟩
    | y =>
      refine ⟨cc5DilutionPrev x y t i,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))))⟩
      exact ⟨rfl, by rw [cc5DilutionNext_prev]⟩
  | B =>
    cases s with
    | u =>
      refine ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))⟩
    | v =>
      refine ⟨cc5DilutionPrev x y t i,
        Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
      exact ⟨rfl, by rw [cc5DilutionNext_prev]⟩
    | w => refine ⟨i, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | x =>
      refine ⟨cc5DilutionPrev x y t i,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩
      exact ⟨rfl, by rw [cc5DilutionNext_prev]⟩
    | y =>
      refine ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩

lemma not_cc5DilutionJoiningRel_of_nonterminal (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (i : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (u : cc5DilutionLocalVertex (cc5DilutionWord x y t i))
    (hu : ∀ s : DTerminal, u ≠ cc5DilutionTerminal (cc5DilutionWord x y t i) s)
    (b : CC5DilutionVertex x y t) :
    ¬ cc5DilutionJoiningRel x y t ⟨i, side, u⟩ b := by
  intro h
  obtain ⟨i0, h0⟩ := h
  rcases h0 with (⟨h1, -⟩ | ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨-, h1⟩)
  all_goals
    have hi := congrArg PSigma.fst h1
    dsimp at hi
    cases hi
    have hpair : (side, u) = _ := eq_of_heq (PSigma.mk.inj h1).2
    exact hu _ (congrArg Prod.snd hpair)

lemma cc5DilutionJoiningRel_unique (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (i : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal)
    (b : CC5DilutionVertex x y t)
    (h : cc5DilutionJoiningRel x y t
      ⟨i, side, cc5DilutionTerminal (cc5DilutionWord x y t i) s⟩ b) :
    b = cc5DilutionExternalNeighbor x y t i side s := by
  obtain ⟨i0, h0⟩ := h
  rcases h0 with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · -- (i0, A, w) and (i0, B, w)
    have hi := congrArg PSigma.fst h1
    dsimp at hi
    cases hi
    have hpair : (side, cc5DilutionTerminal (cc5DilutionWord x y t i) s) = (.A, cc5DilutionTerminal (cc5DilutionWord x y t i) .w) :=
      eq_of_heq (PSigma.mk.inj h1).2
    have hside : side = .A := congrArg Prod.fst hpair
    have hs : s = .w := (cc5DilutionTerminal_eq_iff _ _ _).mp (congrArg Prod.snd hpair)
    cases hside; cases hs
    exact h2
  · -- (i0, A, w) and (i0, B, w) (reversed)
    have hi := congrArg PSigma.fst h2
    dsimp at hi
    cases hi
    have hpair : (side, cc5DilutionTerminal (cc5DilutionWord x y t i) s) = (.B, cc5DilutionTerminal (cc5DilutionWord x y t i) .w) :=
      eq_of_heq (PSigma.mk.inj h2).2
    have hside : side = .B := congrArg Prod.fst hpair
    have hs : s = .w := (cc5DilutionTerminal_eq_iff _ _ _).mp (congrArg Prod.snd hpair)
    cases hside; cases hs
    exact h1
  · -- (i0, A, u) and (j0, B, v)
    have hi := congrArg PSigma.fst h1
    dsimp at hi
    cases hi
    have hpair : (side, cc5DilutionTerminal (cc5DilutionWord x y t i) s) = (.A, cc5DilutionTerminal (cc5DilutionWord x y t i) .u) :=
      eq_of_heq (PSigma.mk.inj h1).2
    have hside : side = .A := congrArg Prod.fst hpair
    have hs : s = .u := (cc5DilutionTerminal_eq_iff _ _ _).mp (congrArg Prod.snd hpair)
    cases hside; cases hs
    exact h2
  · -- (i0, A, u) and (j0, B, v) (reversed)
    have hi := congrArg PSigma.fst h2
    dsimp at hi
    cases hi
    have hpair : (side, cc5DilutionTerminal (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) s) =
        (.B, cc5DilutionTerminal (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) .v) :=
      eq_of_heq (PSigma.mk.inj h2).2
    have hside : side = .B := congrArg Prod.fst hpair
    have hs : s = .v := (cc5DilutionTerminal_eq_iff _ _ _).mp (congrArg Prod.snd hpair)
    cases hside; cases hs
    dsimp [cc5DilutionExternalNeighbor]
    rw [cc5DilutionPrev_next]
    exact h1
  · -- (i0, A, v) and (j0, B, x)
    have hi := congrArg PSigma.fst h1
    dsimp at hi
    cases hi
    have hpair : (side, cc5DilutionTerminal (cc5DilutionWord x y t i) s) = (.A, cc5DilutionTerminal (cc5DilutionWord x y t i) .v) :=
      eq_of_heq (PSigma.mk.inj h1).2
    have hside : side = .A := congrArg Prod.fst hpair
    have hs : s = .v := (cc5DilutionTerminal_eq_iff _ _ _).mp (congrArg Prod.snd hpair)
    cases hside; cases hs
    exact h2
  · -- (i0, A, v) and (j0, B, x) (reversed)
    have hi := congrArg PSigma.fst h2
    dsimp at hi
    cases hi
    have hpair : (side, cc5DilutionTerminal (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) s) =
        (.B, cc5DilutionTerminal (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) .x) :=
      eq_of_heq (PSigma.mk.inj h2).2
    have hside : side = .B := congrArg Prod.fst hpair
    have hs : s = .x := (cc5DilutionTerminal_eq_iff _ _ _).mp (congrArg Prod.snd hpair)
    cases hside; cases hs
    dsimp [cc5DilutionExternalNeighbor]
    rw [cc5DilutionPrev_next]
    exact h1
  · -- (i0, B, y) and (j0, A, x)
    have hi := congrArg PSigma.fst h1
    dsimp at hi
    cases hi
    have hpair : (side, cc5DilutionTerminal (cc5DilutionWord x y t i) s) = (.B, cc5DilutionTerminal (cc5DilutionWord x y t i) .y) :=
      eq_of_heq (PSigma.mk.inj h1).2
    have hside : side = .B := congrArg Prod.fst hpair
    have hs : s = .y := (cc5DilutionTerminal_eq_iff _ _ _).mp (congrArg Prod.snd hpair)
    cases hside; cases hs
    exact h2
  · -- (i0, B, y) and (j0, A, x) (reversed)
    have hi := congrArg PSigma.fst h2
    dsimp at hi
    cases hi
    have hpair : (side, cc5DilutionTerminal (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) s) =
        (.A, cc5DilutionTerminal (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) .x) :=
      eq_of_heq (PSigma.mk.inj h2).2
    have hside : side = .A := congrArg Prod.fst hpair
    have hs : s = .x := (cc5DilutionTerminal_eq_iff _ _ _).mp (congrArg Prod.snd hpair)
    cases hside; cases hs
    dsimp [cc5DilutionExternalNeighbor]
    rw [cc5DilutionPrev_next]
    exact h1
  · -- (i0, B, u) and (j0, A, y)
    have hi := congrArg PSigma.fst h1
    dsimp at hi
    cases hi
    have hpair : (side, cc5DilutionTerminal (cc5DilutionWord x y t i) s) = (.B, cc5DilutionTerminal (cc5DilutionWord x y t i) .u) :=
      eq_of_heq (PSigma.mk.inj h1).2
    have hside : side = .B := congrArg Prod.fst hpair
    have hs : s = .u := (cc5DilutionTerminal_eq_iff _ _ _).mp (congrArg Prod.snd hpair)
    cases hside; cases hs
    exact h2
  · -- (i0, B, u) and (j0, A, y) (reversed)
    have hi := congrArg PSigma.fst h2
    dsimp at hi
    cases hi
    have hpair : (side, cc5DilutionTerminal (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) s) =
        (.A, cc5DilutionTerminal (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) .y) :=
      eq_of_heq (PSigma.mk.inj h2).2
    have hside : side = .A := congrArg Prod.fst hpair
    have hs : s = .y := (cc5DilutionTerminal_eq_iff _ _ _).mp (congrArg Prod.snd hpair)
    cases hside; cases hs
    dsimp [cc5DilutionExternalNeighbor]
    rw [cc5DilutionPrev_next]
    exact h1

lemma cc5DilutionExternalNeighbors_eq_empty_nonterminal (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t) (i : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (u : cc5DilutionLocalVertex (cc5DilutionWord x y t i))
    (hu : ∀ s : DTerminal, u ≠ cc5DilutionTerminal (cc5DilutionWord x y t i) s) :
    cc5DilutionExternalNeighbors x y t ⟨i, side, u⟩ hx ht = ∅ := by
  have : NeZero (cc5DilutionColumnCount x y t) :=
    ⟨Nat.ne_of_gt (cc5DilutionColumnCount_pos x y t hx ht)⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [cc5DilutionExternalNeighbors, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hz
  obtain ⟨hadj, hnot_int⟩ := hz
  rw [cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with ((hint | hjoin) | (hint | hjoin))
  · obtain ⟨i', side', u', v', h1, h2, hvadj⟩ := hint
    have hi := congrArg PSigma.fst h1
    dsimp at hi
    cases hi
    have hpair : (side, u) = (side', u') := eq_of_heq (PSigma.mk.inj h1).2
    have hside : side = side' := congrArg Prod.fst hpair
    have hu' : u = u' := congrArg Prod.snd hpair
    subst hside hu'
    have hz_eq : z = ⟨i, side, v'⟩ := h2
    rw [hz_eq] at hnot_int
    have hz_int : (⟨i, side, v'⟩ : CC5DilutionVertex x y t) ∈
        cc5DilutionInternalNeighbors x y t i side u := by
      rw [cc5DilutionInternalNeighbors, Finset.mem_image]
      exact ⟨v', (SimpleGraph.mem_neighborFinset _ _ _).mpr hvadj, rfl⟩
    exact hnot_int hz_int
  · exact not_cc5DilutionJoiningRel_of_nonterminal x y t i side u hu z hjoin
  · obtain ⟨i', side', u', v', h1, h2, hvadj⟩ := hint
    have hi := congrArg PSigma.fst h2
    dsimp at hi
    cases hi
    have hpair : (side, u) = (side', v') := eq_of_heq (PSigma.mk.inj h2).2
    have hside : side = side' := congrArg Prod.fst hpair
    have hv' : u = v' := congrArg Prod.snd hpair
    subst hside hv'
    have hz_eq : z = ⟨i, side, u'⟩ := h1
    rw [hz_eq] at hnot_int
    have hz_int : (⟨i, side, u'⟩ : CC5DilutionVertex x y t) ∈
        cc5DilutionInternalNeighbors x y t i side u := by
      rw [cc5DilutionInternalNeighbors, Finset.mem_image]
      exact ⟨u', (SimpleGraph.mem_neighborFinset _ _ _).mpr hvadj.symm, rfl⟩
    exact hnot_int hz_int
  · have hjoin' := cc5DilutionJoiningRel_symm hjoin
    exact not_cc5DilutionJoiningRel_of_nonterminal x y t i side u hu z hjoin'

lemma cc5DilutionExternalNeighbors_eq_singleton_terminal (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t) (i : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (s : DTerminal) :
    cc5DilutionExternalNeighbors x y t
      ⟨i, side, cc5DilutionTerminal (cc5DilutionWord x y t i) s⟩ hx ht =
      {cc5DilutionExternalNeighbor x y t i side s} := by
  ext z
  rw [Finset.mem_singleton, cc5DilutionExternalNeighbors, Finset.mem_sdiff,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨hadj, hnot_int⟩
    rw [cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with ((hint | hjoin) | (hint | hjoin))
    · obtain ⟨i', side', u', v', h1, h2, hvadj⟩ := hint
      have hi := congrArg PSigma.fst h1
      dsimp at hi
      cases hi
      have hpair : (side, cc5DilutionTerminal (cc5DilutionWord x y t i) s) = (side', u') :=
        eq_of_heq (PSigma.mk.inj h1).2
      have hside : side = side' := congrArg Prod.fst hpair
      have hu' : cc5DilutionTerminal (cc5DilutionWord x y t i) s = u' := congrArg Prod.snd hpair
      subst hside hu'
      have hz_eq : z = ⟨i, side, v'⟩ := h2
      rw [hz_eq] at hnot_int
      have hz_int : (⟨i, side, v'⟩ : CC5DilutionVertex x y t) ∈
          cc5DilutionInternalNeighbors x y t i side (cc5DilutionTerminal (cc5DilutionWord x y t i) s) := by
        rw [cc5DilutionInternalNeighbors, Finset.mem_image]
        exact ⟨v', (SimpleGraph.mem_neighborFinset _ _ _).mpr hvadj, rfl⟩
      exact False.elim (hnot_int hz_int)
    · exact cc5DilutionJoiningRel_unique x y t i side s z hjoin
    · obtain ⟨i', side', u', v', h1, h2, hvadj⟩ := hint
      have hi := congrArg PSigma.fst h2
      dsimp at hi
      cases hi
      have hpair : (side, cc5DilutionTerminal (cc5DilutionWord x y t i) s) = (side', v') :=
        eq_of_heq (PSigma.mk.inj h2).2
      have hside : side = side' := congrArg Prod.fst hpair
      have hv' : cc5DilutionTerminal (cc5DilutionWord x y t i) s = v' := congrArg Prod.snd hpair
      subst hside hv'
      have hz_eq : z = ⟨i, side, u'⟩ := h1
      rw [hz_eq] at hnot_int
      have hz_int : (⟨i, side, u'⟩ : CC5DilutionVertex x y t) ∈
          cc5DilutionInternalNeighbors x y t i side (cc5DilutionTerminal (cc5DilutionWord x y t i) s) := by
        rw [cc5DilutionInternalNeighbors, Finset.mem_image]
        exact ⟨u', (SimpleGraph.mem_neighborFinset _ _ _).mpr hvadj.symm, rfl⟩
      exact False.elim (hnot_int hz_int)
    · have hjoin' := cc5DilutionJoiningRel_symm hjoin
      exact cc5DilutionJoiningRel_unique x y t i side s z hjoin'
  · intro hz
    rw [hz]
    have hjoin := cc5DilutionJoiningRel_forward x y t i side s
    have hside_ne := cc5DilutionJoiningRel_side_ne hjoin
    have hne : (⟨i, side, cc5DilutionTerminal (cc5DilutionWord x y t i) s⟩ : CC5DilutionVertex x y t) ≠
        cc5DilutionExternalNeighbor x y t i side s := by
      intro hcon
      exact hside_ne (cc5DilutionSide_eq_of_eq hcon)
    have hadj : (cc5DilutionGraph x y t).Adj
        ⟨i, side, cc5DilutionTerminal (cc5DilutionWord x y t i) s⟩
        (cc5DilutionExternalNeighbor x y t i side s) := by
      rw [cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
      exact ⟨hne, Or.inl (Or.inr hjoin)⟩
    refine ⟨hadj, ?_⟩
    intro hint
    rw [cc5DilutionInternalNeighbors, Finset.mem_image] at hint
    obtain ⟨v, -, heq⟩ := hint
    have hside_eq : (cc5DilutionExternalNeighbor x y t i side s).2.1 = side :=
      (cc5DilutionSide_eq_of_eq heq).symm
    exact hside_ne hside_eq.symm

/- This is the sole construction-specific incidence lemma.  Its proof is the
ten-case finite analysis of `cc5DilutionJoiningRel`: split on `side`, then on
the active/neutral local type and the five terminal constructors.  The ten
joining clauses give one distinct external vertex exactly at terminals and
none at nonterminals. -/
lemma cc5DilutionExternalNeighbors_card
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (i : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (u : cc5DilutionLocalVertex (cc5DilutionWord x y t i)) :
    (cc5DilutionExternalNeighbors x y t ⟨i, side, u⟩ hx ht).card =
      if ∃ s : DTerminal, u = cc5DilutionTerminal (cc5DilutionWord x y t i) s
      then 1 else 0 := by
  let : NeZero (cc5DilutionColumnCount x y t) :=
    ⟨Nat.ne_of_gt (cc5DilutionColumnCount_pos x y t hx ht)⟩
  have : NeZero (cc5DilutionColumnCount x y t) :=
    ⟨Nat.ne_of_gt (cc5DilutionColumnCount_pos x y t hx ht)⟩
  by_cases hterm : ∃ s : DTerminal, u = cc5DilutionTerminal (cc5DilutionWord x y t i) s
  · obtain ⟨s, rfl⟩ := hterm
    rw [ite_eq_left ⟨s, rfl⟩]
    rw [cc5DilutionExternalNeighbors_eq_singleton_terminal x y t hx ht i side s]
    exact Finset.card_singleton _
  · rw [ite_eq_right hterm]
    have hu : ∀ s : DTerminal, u ≠ cc5DilutionTerminal (cc5DilutionWord x y t i) s := by
      intro s hs
      exact hterm ⟨s, hs⟩
    rw [cc5DilutionExternalNeighbors_eq_empty_nonterminal x y t hx ht i side u hu]
    exact Finset.card_empty

lemma cc5Dilution_neighbor_diff_col_mem_external (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (b a : CC5DilutionVertex x y t)
    (hadj : (cc5DilutionGraph x y t).Adj b a) (hdiff : a.1 ≠ b.1) :
    a ∈ cc5DilutionExternalNeighbors x y t b hx ht := by
  rw [cc5DilutionExternalNeighbors, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
  refine ⟨hadj, ?_⟩
  intro hin
  rw [cc5DilutionInternalNeighbors, Finset.mem_image] at hin
  obtain ⟨u, hu, heq⟩ := hin
  have hcol : a.1 = b.1 := by rw [← heq]; rfl
  exact hdiff hcol

lemma cc5Dilution_consecutive_junction_returns (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (a b c : CC5DilutionVertex x y t)
    (hab : (cc5DilutionGraph x y t).Adj a b)
    (hbc : (cc5DilutionGraph x y t).Adj b c)
    (hjab : a.1 ≠ b.1) (hjbc : b.1 ≠ c.1) :
    a = c := by
  have ha_ext := cc5Dilution_neighbor_diff_col_mem_external x y t hx ht b a hab.symm hjab
  have hc_ext := cc5Dilution_neighbor_diff_col_mem_external x y t hx ht b c hbc hjbc.symm
  obtain ⟨bi, b_side, bu⟩ := b
  have hcard := cc5DilutionExternalNeighbors_card x y t hx ht bi b_side bu
  split_ifs at hcard with hterm
  · have h1 : (cc5DilutionExternalNeighbors x y t ⟨bi, b_side, bu⟩ hx ht).card = 1 := hcard
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have haw : a = w := by rw [hw] at ha_ext; exact Finset.mem_singleton.mp ha_ext
    have hcw : c = w := by rw [hw] at hc_ext; exact Finset.mem_singleton.mp hc_ext
    rw [haw, hcw]
  · have h0 : (cc5DilutionExternalNeighbors x y t ⟨bi, b_side, bu⟩ hx ht).card = 0 := hcard
    rw [Finset.card_eq_zero] at h0
    rw [h0] at ha_ext
    simp at ha_ext

lemma cc5Dilution_adj_diff_col_joining (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    {a b : CC5DilutionVertex x y t}
    (hadj : (cc5DilutionGraph x y t).Adj a b) (hdiff : a.1 ≠ b.1) :
    cc5DilutionJoiningRel x y t a b ∨ cc5DilutionJoiningRel x y t b a := by
  have hpos := cc5DilutionColumnCount_pos x y t hx ht
  dsimp [cc5DilutionGraph] at hadj
  rw [dite_eq_left hpos] at hadj
  have hrel := hadj.2
  rcases hrel with hrel | hrel
  · rcases hrel with hInt | hJoin
    · obtain ⟨i, side, u, v, h1, h2, hadjL⟩ := hInt
      have ha1 : a.1 = i := congrArg PSigma.fst h1
      have hb1 : b.1 = i := congrArg PSigma.fst h2
      rw [ha1, hb1] at hdiff
      exact (hdiff rfl).elim
    · exact Or.inl hJoin
  · rcases hrel with hInt | hJoin
    · obtain ⟨i, side, u, v, h1, h2, hadjL⟩ := hInt
      have hb1 : b.1 = i := congrArg PSigma.fst h1
      have ha1 : a.1 = i := congrArg PSigma.fst h2
      rw [ha1, hb1] at hdiff
      exact (hdiff rfl).elim
    · exact Or.inr hJoin

lemma cc5Dilution_adj_diff_col_next_cases (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    {a b : CC5DilutionVertex x y t}
    (hadj : (cc5DilutionGraph x y t).Adj a b) (hdiff : a.1 ≠ b.1) :
    b.1 = cc5DilutionNext x y t a.1 ∨ a.1 = cc5DilutionNext x y t b.1 := by
  have hj := cc5Dilution_adj_diff_col_joining x y t hx ht hadj hdiff
  have hcases (u v : CC5DilutionVertex x y t) (huv_diff : u.1 ≠ v.1) (h : cc5DilutionJoiningRel x y t u v) :
      v.1 = cc5DilutionNext x y t u.1 ∨ u.1 = cc5DilutionNext x y t v.1 := by
    obtain ⟨i, hcase⟩ := h
    rcases hcase with ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have ha1 : u.1 = i := congrArg PSigma.fst ha
      have hb1 : v.1 = i := congrArg PSigma.fst hb
      rw [ha1, hb1] at huv_diff; contradiction
    · have ha1 : u.1 = i := congrArg PSigma.fst ha
      have hb1 : v.1 = i := congrArg PSigma.fst hb
      rw [ha1, hb1] at huv_diff; contradiction
    · have ha1 : u.1 = i := congrArg PSigma.fst ha
      have hb1 : v.1 = cc5DilutionNext x y t i := congrArg PSigma.fst hb
      rw [ha1, hb1]; left; rfl
    · have ha1 : u.1 = cc5DilutionNext x y t i := congrArg PSigma.fst ha
      have hb1 : v.1 = i := congrArg PSigma.fst hb
      rw [ha1, hb1]; right; rfl
    · have ha1 : u.1 = i := congrArg PSigma.fst ha
      have hb1 : v.1 = cc5DilutionNext x y t i := congrArg PSigma.fst hb
      rw [ha1, hb1]; left; rfl
    · have ha1 : u.1 = cc5DilutionNext x y t i := congrArg PSigma.fst ha
      have hb1 : v.1 = i := congrArg PSigma.fst hb
      rw [ha1, hb1]; right; rfl
    · have ha1 : u.1 = i := congrArg PSigma.fst ha
      have hb1 : v.1 = cc5DilutionNext x y t i := congrArg PSigma.fst hb
      rw [ha1, hb1]; left; rfl
    · have ha1 : u.1 = cc5DilutionNext x y t i := congrArg PSigma.fst ha
      have hb1 : v.1 = i := congrArg PSigma.fst hb
      rw [ha1, hb1]; right; rfl
    · have ha1 : u.1 = i := congrArg PSigma.fst ha
      have hb1 : v.1 = cc5DilutionNext x y t i := congrArg PSigma.fst hb
      rw [ha1, hb1]; left; rfl
    · have ha1 : u.1 = cc5DilutionNext x y t i := congrArg PSigma.fst ha
      have hb1 : v.1 = i := congrArg PSigma.fst hb
      rw [ha1, hb1]; right; rfl
  rcases hj with hjoin | hjoin
  · exact hcases a b hdiff hjoin
  · exact (hcases b a hdiff.symm hjoin).symm

lemma cc5DilutionLocalGraph_neighbor_card
    (k : CC5DilutionKind) (u : cc5DilutionLocalVertex k) :
    ((cc5DilutionLocalGraph k).neighborFinset u).card =
      if ∃ s : DTerminal, u = cc5DilutionTerminal k s then 2 else 3 := by
  classical
  cases k
  · change DVertexCC5 at u
    change (dGraph.neighborFinset u).card =
      if ∃ s : DTerminal, u = dTerminalVertex s then 2 else 3
    by_cases h : ∃ s : DTerminal, u = dTerminalVertex s
    · obtain ⟨s, rfl⟩ := h
      rw [ite_eq_left ⟨s, rfl⟩]
      rw [← incident_card_eq_neighborFinset]
      exact dGraph_terminal_degree s
    · rw [ite_eq_right h]
      rw [← incident_card_eq_neighborFinset]
      exact dGraph_nonterminal_degree u (fun s hs => h ⟨s, hs⟩)
  · change NVertexCC5 at u
    change (nGraphCC5.neighborFinset u).card =
      if ∃ s : DTerminal, u = nTerminalVertex s then 2 else 3
    by_cases h : ∃ s : DTerminal, u = nTerminalVertex s
    · obtain ⟨s, rfl⟩ := h
      rw [ite_eq_left ⟨s, rfl⟩]
      rw [← incident_card_eq_neighborFinset]
      exact nGraphCC5_terminal_degree s
    · rw [ite_eq_right h]
      rw [← incident_card_eq_neighborFinset]
      exact nGraphCC5_nonterminal_degree u (fun s hs => h ⟨s, hs⟩)

lemma cc5DilutionInternalNeighbors_card (x y t : Nat)
    (i : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (u : cc5DilutionLocalVertex (cc5DilutionWord x y t i)) :
    (cc5DilutionInternalNeighbors x y t i side u).card =
      if ∃ s : DTerminal, u = cc5DilutionTerminal (cc5DilutionWord x y t i) s
      then 2 else 3 := by
  rw [cc5DilutionInternalNeighbors,
    Finset.card_image_of_injective _
      (cc5DilutionLocalEmbedding x y t i side).injective]
  exact cc5DilutionLocalGraph_neighbor_card
    (cc5DilutionWord x y t i) u

lemma cc5_sum_fin_prefix (N K x y : Nat) (hK : K ≤ N) :
    (∑ i : Fin N, if i.val < K then x else y) = K * x + (N - K) * y := by
  induction N generalizing K with
  | zero =>
      have hzero : K = 0 := by omega
      subst K
      simp
  | succ N ih =>
      by_cases hK0 : K = 0
      · subst K
        simp
      · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := by
          exact ⟨K - 1, by omega⟩
        have hK' : K' ≤ N := by omega
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_succ]
        have hsum :
            (∑ i : Fin N, if i.val + 1 < K' + 1 then x else y) =
              ∑ i : Fin N, if i.val < K' then x else y := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : i.val < K'
          · simp [h]
          · simp [h]
        rw [hsum, ih K' hK']
        have hsub : N + 1 - (K' + 1) = N - K' := by omega
        rw [hsub]
        simp only [Nat.succ_mul]
        omega

lemma cc5DilutionGraph_vertex_card_eq (x y t : Nat) :
    Fintype.card (CC5DilutionVertex x y t) = 200 * t * x + 28 * t * y := by
  dsimp [CC5DilutionVertex]
  rw [Fintype.card_congr (Equiv.psigmaEquivSigma _), Fintype.card_sigma]
  have h_each (i : Fin (cc5DilutionColumnCount x y t)) :
      Fintype.card (CC5Side × cc5DilutionLocalVertex (cc5DilutionWord x y t i)) =
      if i.val < 4 * t * x then 50 else 14 := by
    by_cases h : i.val < 4 * t * x
    · have hi : cc5DilutionWord x y t i = .active := by
        dsimp [cc5DilutionWord]
        simp [h]
      rw [hi, ite_eq_left h]
      decide
    · have hi : cc5DilutionWord x y t i = .neutral := by
        dsimp [cc5DilutionWord]
        simp [h]
      rw [hi, ite_eq_right h]
      decide
  simp_rw [h_each]
  have hK : 4 * t * x ≤ cc5DilutionColumnCount x y t := by
    dsimp [cc5DilutionColumnCount]; omega
  have h_sum := cc5_sum_fin_prefix (cc5DilutionColumnCount x y t) (4 * t * x) 50 14 hK
  dsimp [cc5DilutionColumnCount] at h_sum ⊢
  rw [h_sum]
  have : 4 * t * x + 2 * t * y - 4 * t * x = 2 * t * y := by omega
  rw [this]
  ring

/- Easy assembly task after `cc5DilutionExternalNeighbors_card`: obtain
`⟨i, side, u⟩`, split on terminal existence, and use
`cc5Dilution_neighborFinset_union_internal_external`.  Rewrite the union
cardinality with `Finset.card_union_of_disjoint` and
`cc5DilutionInternalNeighbors_disjoint_external`; rewrite the internal image
cardinality with `Finset.card_image_of_injective` and the corresponding local
degree theorem (`dGraph_terminal_degree`/`dGraph_nonterminal_degree` or their
neutral analogues).  The terminal branch contributes `2 + 1`; the
nonterminal branch contributes `3 + 0`. -/
theorem cc5DilutionGraph_incident_edges
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (z : CC5DilutionVertex x y t) :
    (SimpleGraph.incident (cc5DilutionGraph x y t) z).card = 3 := by
  obtain ⟨i, side, u⟩ := z
  rw [incident_card_eq_neighborFinset]
  by_cases h : ∃ s : DTerminal, u = cc5DilutionTerminal (cc5DilutionWord x y t i) s
  · obtain ⟨s, rfl⟩ := h
    rw [cc5Dilution_neighborFinset_union_internal_external,
      Finset.card_union_of_disjoint
        (cc5DilutionInternalNeighbors_disjoint_external x y t hx ht i side
          (cc5DilutionTerminal (cc5DilutionWord x y t i) s)),
      cc5DilutionInternalNeighbors_card,
      cc5DilutionExternalNeighbors_card]
    simp
    all_goals assumption
  · rw [cc5Dilution_neighborFinset_union_internal_external,
      Finset.card_union_of_disjoint
        (cc5DilutionInternalNeighbors_disjoint_external x y t hx ht i side u),
      cc5DilutionInternalNeighbors_card,
      cc5DilutionExternalNeighbors_card]
    simp [h]
    all_goals assumption

theorem cc5DilutionGraph_cubic (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    IsCubic (cc5DilutionGraph x y t) :=
  cc5DilutionGraph_incident_edges x y t hx ht

theorem cc5DilutionGraph_edge_card (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (cc5DilutionGraph x y t).edgeFinset.card =
      dilutionEdges cc5DilutionData x y t := by
  have hc := cc5DilutionGraph_cubic x y t hx ht
  have h_count := cubic_edge_count (cc5DilutionGraph x y t) hc
  have h_vcard := cc5DilutionGraph_vertex_card_eq x y t
  have h2 : 2 * (cc5DilutionGraph x y t).edgeFinset.card =
      2 * (2 * t * (150 * x + 21 * y)) := by
    calc
      2 * (cc5DilutionGraph x y t).edgeFinset.card = 3 * Fintype.card (CC5DilutionVertex x y t) := h_count
      _ = 3 * (200 * t * x + 28 * t * y) := by rw [h_vcard]
      _ = 2 * (2 * t * (150 * x + 21 * y)) := by ring
  have h3 : (cc5DilutionGraph x y t).edgeFinset.card = 2 * t * (150 * x + 21 * y) :=
    Nat.eq_of_mul_eq_mul_left (by decide) h2
  dsimp [dilutionEdges, cc5DilutionData]
  rw [h3]

/-- Embed the active D-pole on side A of column zero. -/
noncomputable def cc5DilutionFirstPoleEmbedding
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    DVertexCC5 ↪ CC5DilutionVertex x y t := by
  have hcount : 0 < cc5DilutionColumnCount x y t := by
    dsimp [cc5DilutionColumnCount]
    have hactive : 0 < 4 * t * x := by positivity
    omega
  let i : Fin (cc5DilutionColumnCount x y t) := ⟨0, hcount⟩
  have hi : cc5DilutionWord x y t i = .active := by
    dsimp [cc5DilutionWord, i]
    rw [ite_eq_left]
    positivity
  exact
    { toFun := fun u => ⟨i, .A, cc5DilutionActiveCast hi u⟩
      inj' := by
        intro u v huv
        change (⟨i, (.A, cc5DilutionActiveCast hi u)⟩ :
            CC5DilutionVertex x y t) =
          ⟨i, (.A, cc5DilutionActiveCast hi v)⟩ at huv
        have hlocal : cc5DilutionActiveCast hi u =
            cc5DilutionActiveCast hi v := by
          simpa only [PSigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] using huv
        exact cc5DilutionActiveCast_injective hi hlocal }

/-- Internal edges of the first active D-pole remain global edges. -/
noncomputable def cc5DilutionFirstPoleHom
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    dGraph →g cc5DilutionGraph x y t where
  toFun := cc5DilutionFirstPoleEmbedding x y t hx ht
  map_rel' := by
    intro u v huv
    have hcount : 0 < cc5DilutionColumnCount x y t := by
      dsimp [cc5DilutionColumnCount]
      have hactive : 0 < 4 * t * x := by positivity
      omega
    let i : Fin (cc5DilutionColumnCount x y t) := ⟨0, hcount⟩
    have hi : cc5DilutionWord x y t i = .active := by
      dsimp [cc5DilutionWord, i]
      rw [ite_eq_left]
      positivity
    dsimp [cc5DilutionGraph]
    rw [dite_eq_left hcount, SimpleGraph.fromRel_adj]
    refine ⟨fun heq =>
      huv.ne ((cc5DilutionFirstPoleEmbedding x y t hx ht).injective heq), ?_⟩
    left
    left
    refine ⟨i, .A, cc5DilutionActiveCast hi u,
      cc5DilutionActiveCast hi v, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · exact cc5DilutionActiveCast_adj hi huv

noncomputable def cc5DilutionFirstPoleCycle5
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (cc5DilutionGraph x y t).Walk
      (cc5DilutionFirstPoleEmbedding x y t hx ht 0)
      (cc5DilutionFirstPoleEmbedding x y t hx ht 0) :=
  dCycle5.map (cc5DilutionFirstPoleHom x y t hx ht)

lemma cc5DilutionFirstPoleCycle5_isCycle
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (cc5DilutionFirstPoleCycle5 x y t hx ht).IsCycle :=
  dCycle5_isCycle.map (cc5DilutionFirstPoleEmbedding x y t hx ht).injective

lemma cc5DilutionFirstPoleCycle5_length
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (cc5DilutionFirstPoleCycle5 x y t hx ht).length = 5 := by
  have hmap := SimpleGraph.Walk.length_map
    (cc5DilutionFirstPoleHom x y t hx ht) dCycle5
  simp only [cc5DilutionFirstPoleCycle5] at ⊢
  convert hmap using 1
  · rfl
  · rfl

/- The A-side active pole in the first column. -/
noncomputable def cc5DilutionFirstPoleShore
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    Finset (CC5DilutionVertex x y t) := by
  exact Finset.univ.map (cc5DilutionFirstPoleEmbedding x y t hx ht)

/- The opposite copy of the same active pole is used to certify the
complementary shore.  Keeping this embedding separate avoids dependent casts
inside the induced-subgraph membership proofs. -/
noncomputable def cc5DilutionFirstPoleBEmbedding
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    DVertexCC5 ↪ CC5DilutionVertex x y t := by
  have hcount := cc5DilutionColumnCount_pos x y t hx ht
  let i : Fin (cc5DilutionColumnCount x y t) := ⟨0, hcount⟩
  have hi : cc5DilutionWord x y t i = .active := by
    dsimp [cc5DilutionWord, i]
    rw [ite_eq_left]
    positivity
  exact
    { toFun := fun u => ⟨i, .B, cc5DilutionActiveCast hi u⟩
      inj' := by
        intro u v huv
        change (⟨i, (.B, cc5DilutionActiveCast hi u)⟩ :
            CC5DilutionVertex x y t) =
          ⟨i, (.B, cc5DilutionActiveCast hi v)⟩ at huv
        have hlocal : cc5DilutionActiveCast hi u =
            cc5DilutionActiveCast hi v := by
          simpa only [PSigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] using huv
        exact cc5DilutionActiveCast_injective hi hlocal }

noncomputable def cc5DilutionFirstPoleBHom
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    dGraph →g cc5DilutionGraph x y t where
  toFun := cc5DilutionFirstPoleBEmbedding x y t hx ht
  map_rel' := by
    intro u v huv
    have hcount := cc5DilutionColumnCount_pos x y t hx ht
    let i : Fin (cc5DilutionColumnCount x y t) := ⟨0, hcount⟩
    have hi : cc5DilutionWord x y t i = .active := by
      dsimp [cc5DilutionWord, i]
      rw [ite_eq_left]
      positivity
    dsimp [cc5DilutionGraph]
    rw [dite_eq_left hcount, SimpleGraph.fromRel_adj]
    refine ⟨fun heq =>
      huv.ne ((cc5DilutionFirstPoleBEmbedding x y t hx ht).injective heq), ?_⟩
    left
    left
    refine ⟨i, .B, cc5DilutionActiveCast hi u,
      cc5DilutionActiveCast hi v, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · exact cc5DilutionActiveCast_adj hi huv

noncomputable def cc5DilutionFirstPoleInducedHom
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    dGraph →g (cc5DilutionGraph x y t).induce
      (cc5DilutionFirstPoleShore x y t hx ht : Set (CC5DilutionVertex x y t)) where
  toFun := fun u => ⟨cc5DilutionFirstPoleEmbedding x y t hx ht u, by
    simp [cc5DilutionFirstPoleShore]⟩
  map_rel' := by
    intro u v huv
    exact (cc5DilutionFirstPoleHom x y t hx ht).map_rel huv

noncomputable def cc5DilutionFirstPoleBInducedHom
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    dGraph →g (cc5DilutionGraph x y t).induce
      ((Finset.univ \ cc5DilutionFirstPoleShore x y t hx ht :
        Finset (CC5DilutionVertex x y t)) : Set (CC5DilutionVertex x y t)) where
  toFun := fun u => ⟨cc5DilutionFirstPoleBEmbedding x y t hx ht u, by
    simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
      Finset.mem_coe]
    simp only [cc5DilutionFirstPoleShore, Finset.mem_map, Finset.mem_univ, true_and]
    rintro ⟨v, heq⟩
    have hside := congrArg (fun z : CC5DilutionVertex x y t => z.2.1) heq
    change CC5Side.A = CC5Side.B at hside
    exact absurd hside (by decide)⟩
  map_rel' := by
    intro u v huv
    exact (cc5DilutionFirstPoleBHom x y t hx ht).map_rel huv

lemma cc5DilutionFirstPoleInducedHom_injective
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    Function.Injective (cc5DilutionFirstPoleInducedHom x y t hx ht) := by
  intro u v huv
  exact (cc5DilutionFirstPoleEmbedding x y t hx ht).injective
    (congrArg Subtype.val huv)

lemma cc5DilutionFirstPoleBInducedHom_injective
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    Function.Injective (cc5DilutionFirstPoleBInducedHom x y t hx ht) := by
  intro u v huv
  exact (cc5DilutionFirstPoleBEmbedding x y t hx ht).injective
    (congrArg Subtype.val huv)

noncomputable def cc5DilutionFirstPoleInducedCycle5
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    ((cc5DilutionGraph x y t).induce
      (cc5DilutionFirstPoleShore x y t hx ht : Set (CC5DilutionVertex x y t))).Walk
      ((cc5DilutionFirstPoleInducedHom x y t hx ht) 0)
      ((cc5DilutionFirstPoleInducedHom x y t hx ht) 0) :=
  dCycle5.map (cc5DilutionFirstPoleInducedHom x y t hx ht)

lemma cc5DilutionFirstPoleInducedCycle5_isCycle
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (cc5DilutionFirstPoleInducedCycle5 x y t hx ht).IsCycle :=
  dCycle5_isCycle.map (cc5DilutionFirstPoleInducedHom_injective x y t hx ht)

noncomputable def cc5DilutionFirstPoleBInducedCycle5
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    ((cc5DilutionGraph x y t).induce
      ((Finset.univ \ cc5DilutionFirstPoleShore x y t hx ht :
        Finset (CC5DilutionVertex x y t)) : Set (CC5DilutionVertex x y t))).Walk
      ((cc5DilutionFirstPoleBInducedHom x y t hx ht) 0)
      ((cc5DilutionFirstPoleBInducedHom x y t hx ht) 0) :=
  dCycle5.map (cc5DilutionFirstPoleBInducedHom x y t hx ht)

lemma cc5DilutionFirstPoleBInducedCycle5_isCycle
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (cc5DilutionFirstPoleBInducedCycle5 x y t hx ht).IsCycle :=
  dCycle5_isCycle.map (cc5DilutionFirstPoleBInducedHom_injective x y t hx ht)

def cc5NColGraphRel (a b : CC5Side × NVertexCC5) : Prop :=
  (a.1 = b.1 ∧ nGraphCC5.Adj a.2 b.2) ∨
  (a.1 = .A ∧ b.1 = .B ∧ a.2 = nTerminalVertex .w ∧ b.2 = nTerminalVertex .w) ∨
  (a.1 = .B ∧ b.1 = .A ∧ a.2 = nTerminalVertex .w ∧ b.2 = nTerminalVertex .w)

instance : DecidableRel cc5NColGraphRel := by
  intro a b; dsimp [cc5NColGraphRel]; infer_instance

def cc5NColGraph : SimpleGraph (CC5Side × NVertexCC5) :=
  SimpleGraph.fromRel cc5NColGraphRel

instance : DecidableRel cc5NColGraph.Adj := by
  intro a b; change Decidable (a ≠ b ∧ (cc5NColGraphRel a b ∨ cc5NColGraphRel b a)); infer_instance

lemma cc5NColGraph_no_triangle (a b c : CC5Side × NVertexCC5) :
    ¬ (cc5NColGraph.Adj a b ∧ cc5NColGraph.Adj b c ∧ cc5NColGraph.Adj c a) := by
  have key : ∀ a b c : CC5Side × NVertexCC5,
      ¬ (cc5NColGraph.Adj a b ∧ cc5NColGraph.Adj b c ∧ cc5NColGraph.Adj c a) := by
    decide +kernel
  exact key a b c

lemma cc5NColGraph_no_four_cycle (a b c d : CC5Side × NVertexCC5) (hac : a ≠ c) (hbd : b ≠ d) :
    ¬ (cc5NColGraph.Adj a b ∧ cc5NColGraph.Adj b c ∧ cc5NColGraph.Adj c d ∧ cc5NColGraph.Adj d a) := by
  have key : ∀ a b c d : CC5Side × NVertexCC5, a ≠ c → b ≠ d →
      ¬ (cc5NColGraph.Adj a b ∧ cc5NColGraph.Adj b c ∧ cc5NColGraph.Adj c d ∧
        cc5NColGraph.Adj d a) := by
    decide +kernel
  exact key a b c d hac hbd

lemma cc5DilutionNext_ne_self (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    let _ : NeZero (cc5DilutionColumnCount x y t) := ⟨Nat.ne_of_gt (cc5DilutionColumnCount_pos x y t hx ht)⟩
    ∀ (i : Fin (cc5DilutionColumnCount x y t)), cc5DilutionNext x y t i ≠ i := by
  intro _ i hi
  have hv : (cc5DilutionNext x y t i).val = i.val := congrArg Fin.val hi
  dsimp [cc5DilutionNext] at hv
  have hC : 1 < cc5DilutionColumnCount x y t := by
    dsimp [cc5DilutionColumnCount]
    have htx : 4 ≤ 4 * t * x := by nlinarith
    omega
  by_cases hlast : i.val + 1 = cc5DilutionColumnCount x y t
  · rw [hlast, Nat.mod_self] at hv
    omega
  · rw [Nat.mod_eq_of_lt] at hv
    · omega
    · have := i.isLt
      omega

def cc5DilutionColGraphRel (k : CC5DilutionKind)
    (a b : CC5Side × cc5DilutionLocalVertex k) : Prop :=
  (a.1 = b.1 ∧ (cc5DilutionLocalGraph k).Adj a.2 b.2) ∨
  (a.1 = .A ∧ b.1 = .B ∧ a.2 = cc5DilutionTerminal k .w ∧ b.2 = cc5DilutionTerminal k .w) ∨
  (a.1 = .B ∧ b.1 = .A ∧ a.2 = cc5DilutionTerminal k .w ∧ b.2 = cc5DilutionTerminal k .w)

def cc5DilutionColGraph (k : CC5DilutionKind) : SimpleGraph (CC5Side × cc5DilutionLocalVertex k) :=
  SimpleGraph.fromRel (cc5DilutionColGraphRel k)

lemma cc5DilutionColGraph_no_triangle (k : CC5DilutionKind)
    (a b c : CC5Side × cc5DilutionLocalVertex k) :
    ¬ ((cc5DilutionColGraph k).Adj a b ∧ (cc5DilutionColGraph k).Adj b c ∧ (cc5DilutionColGraph k).Adj c a) := by
  cases k with
  | active => exact cc5ColGraph_no_triangle a b c
  | neutral => exact cc5NColGraph_no_triangle a b c

lemma cc5DilutionColGraph_no_four_cycle (k : CC5DilutionKind)
    (a b c d : CC5Side × cc5DilutionLocalVertex k) (hac : a ≠ c) (hbd : b ≠ d) :
    ¬ ((cc5DilutionColGraph k).Adj a b ∧ (cc5DilutionColGraph k).Adj b c ∧
       (cc5DilutionColGraph k).Adj c d ∧ (cc5DilutionColGraph k).Adj d a) := by
  cases k with
  | active => exact cc5ColGraph_no_four_cycle a b c d hac hbd
  | neutral => exact cc5NColGraph_no_four_cycle a b c d hac hbd

lemma cc5Dilution_adj_same_col (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (i : Fin (cc5DilutionColumnCount x y t))
    (a b : CC5Side × cc5DilutionLocalVertex (cc5DilutionWord x y t i))
    (hadj : (cc5DilutionGraph x y t).Adj ⟨i, a⟩ ⟨i, b⟩) :
    (cc5DilutionColGraph (cc5DilutionWord x y t i)).Adj a b := by
  have hpos := cc5DilutionColumnCount_pos x y t hx ht
  have : NeZero (cc5DilutionColumnCount x y t) := ⟨Nat.ne_of_gt hpos⟩
  dsimp [cc5DilutionGraph] at hadj
  rw [dite_eq_left hpos] at hadj
  have hne := hadj.1
  have hne_ab : a ≠ b := by
    intro heq
    apply hne
    rw [heq]
  have hnext := cc5DilutionNext_ne_self x y t hx ht
  have hrel := hadj.2
  dsimp [cc5DilutionColGraph]
  rw [SimpleGraph.fromRel_adj]
  refine ⟨hne_ab, ?_⟩
  rcases hrel with hrel | hrel
  · rcases hrel with hInt | hJoin
    · obtain ⟨i', side, u, v, h1, h2, hadjL⟩ := hInt
      cases h1; cases h2
      left; left
      exact ⟨rfl, hadjL⟩
    · obtain ⟨k, hcase⟩ := hJoin
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; cases h2
        left; right; left
        exact ⟨rfl, rfl, rfl, rfl⟩
      · cases h1; cases h2
        left; right; right
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
  · rcases hrel with hInt | hJoin
    · obtain ⟨i', side, u, v, h1, h2, hadjL⟩ := hInt
      cases h1; cases h2
      right; left
      exact ⟨rfl, hadjL⟩
    · obtain ⟨k, hcase⟩ := hJoin
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; cases h2
        right; right; left
        exact ⟨rfl, rfl, rfl, rfl⟩
      · cases h1; cases h2
        right; right; right
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim
      · have hk1 : i = k := congrArg PSigma.fst h1
        have hk2 : i = cc5DilutionNext x y t k := congrArg PSigma.fst h2
        exact (hnext k (hk1.symm.trans hk2).symm).elim

/-- Local short-cycle obligation for one active or neutral CC5 dilution
column.  This is a finite check against the two local graph alphabets. -/
theorem cc5DilutionCycle_length_local
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (v : CC5DilutionVertex x y t)
    (p : (cc5DilutionGraph x y t).Walk v v) (hp : p.IsCycle)
    (hlocal : (walkVisitedBlocks
      (fun z : CC5DilutionVertex x y t => z.1) p).card <= 1) :
    5 <= p.length := by
  have hpos := cc5DilutionColumnCount_pos x y t hx ht
  have : NeZero (cc5DilutionColumnCount x y t) := ⟨Nat.ne_of_gt hpos⟩
  by_contra! hlt
  have hBpos : 0 < (walkVisitedBlocks (fun z : CC5DilutionVertex x y t => z.1) p).card := by
    apply Finset.card_pos.mpr
    refine ⟨v.1, ?_⟩
    simp only [walkVisitedBlocks, Finset.mem_image]
    exact ⟨v, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p), rfl⟩
  have hBcard : (walkVisitedBlocks (fun z : CC5DilutionVertex x y t => z.1) p).card = 1 := by
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hBcard
  have hBsub : walkVisitedBlocks (fun z : CC5DilutionVertex x y t => z.1) p = {v.1} := by
    have hv : v.1 ∈ walkVisitedBlocks (fun z : CC5DilutionVertex x y t => z.1) p := by
      simp only [walkVisitedBlocks, Finset.mem_image]
      exact ⟨v, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p), rfl⟩
    rw [hc] at hv ⊢
    simp only [Finset.mem_singleton] at hv
    subst hv
    rfl
  have hcol : ∀ w ∈ p.support, (w : CC5DilutionVertex x y t).1 = v.1 := by
    intro w hw
    have hw' : w.1 ∈ walkVisitedBlocks (fun z : CC5DilutionVertex x y t => z.1) p := by
      simp only [walkVisitedBlocks, Finset.mem_image]
      exact ⟨w, List.mem_toFinset.mpr hw, rfl⟩
    simpa [hBsub] using hw'
  obtain ⟨i, v2⟩ := v
  have hcol' : ∀ w ∈ p.support, (w : CC5DilutionVertex x y t).1 = i := hcol
  let k := cc5DilutionWord x y t i
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ x_vert _ h1 p1 =>
    cases p1 with
    | nil =>
      have hloop : ¬ (cc5DilutionGraph x y t).Adj ⟨i, v2⟩ ⟨i, v2⟩ :=
        (cc5DilutionGraph x y t).loopless.irrefl _
      exact hloop h1
    | @cons _ y_vert _ h2 p2 =>
      cases p2 with
      | nil =>
        have hnod := hp.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil,
          Sym2.eq_swap] at hnod
        exact hnod.1 (Or.inl trivial)
      | @cons _ z_vert _ h3 p3 =>
        cases p3 with
        | nil =>
          have hsup : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
              (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).support = [⟨i, v2⟩, x_vert, y_vert, ⟨i, v2⟩] := by
            simp [SimpleGraph.Walk.support_cons]
          have hxs : x_vert ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
              (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).support := by rw [hsup]; simp
          have hys : y_vert ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
              (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).support := by rw [hsup]; simp
          obtain ⟨xi, x2⟩ := x_vert
          have hxi : i = xi := (hcol' ⟨xi, x2⟩ hxs).symm
          subst hxi
          obtain ⟨yi, y2⟩ := y_vert
          have hyi : i = yi := (hcol' ⟨yi, y2⟩ hys).symm
          subst hyi
          have hadj1 := cc5Dilution_adj_same_col x y t hx ht i v2 x2 h1
          have hadj2 := cc5Dilution_adj_same_col x y t hx ht i x2 y2 h2
          have hadj3 := cc5Dilution_adj_same_col x y t hx ht i y2 v2 h3
          exact cc5DilutionColGraph_no_triangle k v2 x2 y2 ⟨hadj1, hadj2, hadj3⟩
        | @cons _ w_vert _ h4 p4 =>
          cases p4 with
          | nil =>
            have hsup : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                  SimpleGraph.Walk.nil)))).support = [⟨i, v2⟩, x_vert, y_vert, z_vert, ⟨i, v2⟩] := by
              simp [SimpleGraph.Walk.support_cons]
            have hnod : (x_vert :: y_vert :: z_vert :: [⟨i, v2⟩]).Nodup := hp.support_nodup
            have hxs : x_vert ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                  SimpleGraph.Walk.nil)))).support := by rw [hsup]; simp
            have hys : y_vert ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                  SimpleGraph.Walk.nil)))).support := by rw [hsup]; simp
            have hzs : z_vert ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                  SimpleGraph.Walk.nil)))).support := by rw [hsup]; simp
            obtain ⟨xi, x2⟩ := x_vert
            have hxi : i = xi := (hcol' ⟨xi, x2⟩ hxs).symm
            subst hxi
            obtain ⟨yi, y2⟩ := y_vert
            have hyi : i = yi := (hcol' ⟨yi, y2⟩ hys).symm
            subst hyi
            obtain ⟨zi, z2⟩ := z_vert
            have hzi : i = zi := (hcol' ⟨zi, z2⟩ hzs).symm
            subst hzi
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
              not_or] at hnod
            have hxz : x2 ≠ z2 := by
              intro heq
              apply hnod.1.2.1
              exact congrArg (fun w => (⟨i, w⟩ : CC5DilutionVertex x y t)) heq
            have hyv : y2 ≠ v2 := by
              intro heq
              apply hnod.2.1.2.1
              exact congrArg (fun w => (⟨i, w⟩ : CC5DilutionVertex x y t)) heq
            have hadj1 := cc5Dilution_adj_same_col x y t hx ht i v2 x2 h1
            have hadj2 := cc5Dilution_adj_same_col x y t hx ht i x2 y2 h2
            have hadj3 := cc5Dilution_adj_same_col x y t hx ht i y2 z2 h3
            have hadj4 := cc5Dilution_adj_same_col x y t hx ht i z2 v2 h4
            exact cc5DilutionColGraph_no_four_cycle k v2 x2 y2 z2 hyv.symm hxz
              ⟨hadj1, hadj2, hadj3, hadj4⟩
          | cons _ _ =>
            simp only [SimpleGraph.Walk.length_cons] at hlt
            omega

noncomputable instance (k : CC5DilutionKind) : DecidableRel (cc5DilutionColGraphRel k) := by
  intro a b; cases k <;> dsimp [cc5DilutionColGraphRel] <;> infer_instance

noncomputable instance (k : CC5DilutionKind) : DecidableRel (cc5DilutionColGraph k).Adj := by
  intro a b; change Decidable (a ≠ b ∧ (cc5DilutionColGraphRel k a b ∨ cc5DilutionColGraphRel k b a)); infer_instance

def cc5DilutionForwardTerminal (k : CC5DilutionKind) (idx : Fin 4) : CC5Side × cc5DilutionLocalVertex k :=
  match idx with
  | 0 => (.A, cc5DilutionTerminal k .u)
  | 1 => (.A, cc5DilutionTerminal k .v)
  | 2 => (.B, cc5DilutionTerminal k .u)
  | 3 => (.B, cc5DilutionTerminal k .y)

def cc5DilutionForwardPartner (k : CC5DilutionKind) (idx : Fin 4) : CC5Side × cc5DilutionLocalVertex k :=
  match idx with
  | 0 => (.B, cc5DilutionTerminal k .v)
  | 1 => (.B, cc5DilutionTerminal k .x)
  | 2 => (.A, cc5DilutionTerminal k .y)
  | 3 => (.A, cc5DilutionTerminal k .x)

lemma cc5Dilution_no_simultaneous_forward_adj (k1 k2 : CC5DilutionKind) (i1 i2 : Fin 4) (hne : i1 ≠ i2) :
    ¬ ((cc5DilutionColGraph k1).Adj (cc5DilutionForwardTerminal k1 i1) (cc5DilutionForwardTerminal k1 i2) ∧
       (cc5DilutionColGraph k2).Adj (cc5DilutionForwardPartner k2 i1) (cc5DilutionForwardPartner k2 i2)) := by
  revert k1 k2 i1 i2 hne
  decide

lemma cc5DilutionPrev_ne_next (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (i : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionPrev x y t i ≠ cc5DilutionNext x y t i := by
  intro heq
  have hC : 4 ≤ cc5DilutionColumnCount x y t := by
    dsimp [cc5DilutionColumnCount]
    have : 1 ≤ t := ht
    have : 1 ≤ x := hx
    nlinarith
  have hnp := cc5DilutionNext_prev x y t i
  have heq2 : i = cc5DilutionNext x y t (cc5DilutionNext x y t i) :=
    hnp.symm.trans (congrArg (cc5DilutionNext x y t) heq)
  have hval := congrArg Fin.val heq2
  dsimp [cc5DilutionNext] at hval
  by_cases h1 : i.val + 1 < cc5DilutionColumnCount x y t
  · rw [Nat.mod_eq_of_lt h1] at hval
    by_cases h2 : i.val + 1 + 1 < cc5DilutionColumnCount x y t
    · rw [Nat.mod_eq_of_lt h2] at hval; omega
    · have : i.val + 1 + 1 = cc5DilutionColumnCount x y t := by omega
      rw [this, Nat.mod_self] at hval; omega
  · have : i.val + 1 = cc5DilutionColumnCount x y t := by omega
    rw [this, Nat.mod_self] at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega

lemma cc5Dilution_ext_neighbor_next_cases (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (i : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal)
    (hnext : (cc5DilutionExternalNeighbor x y t i side s).1 = cc5DilutionNext x y t i) :
    ∃ (k : Fin 4), (⟨side, cc5DilutionTerminal (cc5DilutionWord x y t i) s⟩ : CC5Side × cc5DilutionLocalVertex (cc5DilutionWord x y t i)) =
                     cc5DilutionForwardTerminal (cc5DilutionWord x y t i) k ∧
                   (cc5DilutionExternalNeighbor x y t i side s) =
                     ⟨cc5DilutionNext x y t i, cc5DilutionForwardPartner (cc5DilutionWord x y t (cc5DilutionNext x y t i)) k⟩ := by
  have hnext_ne := cc5DilutionNext_ne_self x y t hx ht
  have hprev_ne := cc5DilutionPrev_ne_next x y t hx ht i
  cases side <;> cases s <;> dsimp [cc5DilutionExternalNeighbor] at hnext ⊢
  · refine ⟨0, rfl, rfl⟩
  · refine ⟨1, rfl, rfl⟩
  · exfalso; exact hnext_ne i hnext.symm
  · exfalso; exact hprev_ne hnext
  · exfalso; exact hprev_ne hnext
  · refine ⟨2, rfl, rfl⟩
  · exfalso; exact hprev_ne hnext
  · exfalso; exact hnext_ne i hnext.symm
  · exfalso; exact hprev_ne hnext
  · refine ⟨3, rfl, rfl⟩

lemma cc5Dilution_neighbor_next_is_forward (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (a b : CC5DilutionVertex x y t)
    (hadj : (cc5DilutionGraph x y t).Adj a b)
    (hnext : b.1 = cc5DilutionNext x y t a.1) :
    ∃ (k : Fin 4), a.2 = cc5DilutionForwardTerminal (cc5DilutionWord x y t a.1) k ∧
                   b = ⟨cc5DilutionNext x y t a.1, cc5DilutionForwardPartner (cc5DilutionWord x y t (cc5DilutionNext x y t a.1)) k⟩ := by
  have hdiff : a.1 ≠ b.1 := by
    intro heq
    have hnext' := hnext
    rw [heq] at hnext'
    exact (cc5DilutionNext_ne_self x y t hx ht b.1 hnext'.symm).elim
  have hb_ext := cc5Dilution_neighbor_diff_col_mem_external x y t hx ht a b hadj hdiff.symm
  obtain ⟨ai, a_side, au⟩ := a
  have hcard := cc5DilutionExternalNeighbors_card x y t hx ht ai a_side au
  split_ifs at hcard with hterm
  · obtain ⟨s, hs⟩ := hterm
    subst hs
    rw [cc5DilutionExternalNeighbors_eq_singleton_terminal x y t hx ht ai a_side s] at hb_ext
    have hb_eq : b = cc5DilutionExternalNeighbor x y t ai a_side s := Finset.mem_singleton.mp hb_ext
    have hnext' : (cc5DilutionExternalNeighbor x y t ai a_side s).1 = cc5DilutionNext x y t ai := by
      rw [← hb_eq]
      exact hnext
    obtain ⟨k, ha2, hb2⟩ := cc5Dilution_ext_neighbor_next_cases x y t hx ht ai a_side s hnext'
    refine ⟨k, ha2, ?_⟩
    rw [hb_eq, hb2]
  · rw [cc5DilutionExternalNeighbors_eq_empty_nonterminal x y t hx ht ai a_side au (by rintro s rfl; exact hterm ⟨s, rfl⟩)] at hb_ext
    simp at hb_ext

lemma cc5Dilution_no_opposite_junctions
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (i j : Fin (cc5DilutionColumnCount x y t))
    (a0 a3 : CC5Side × cc5DilutionLocalVertex (cc5DilutionWord x y t i))
    (a1 a2 : CC5Side × cc5DilutionLocalVertex (cc5DilutionWord x y t j))
    (hij : i ≠ j)
    (h01 : (cc5DilutionGraph x y t).Adj ⟨i, a0⟩ ⟨j, a1⟩)
    (h12 : (cc5DilutionGraph x y t).Adj ⟨j, a1⟩ ⟨j, a2⟩)
    (h23 : (cc5DilutionGraph x y t).Adj ⟨j, a2⟩ ⟨i, a3⟩)
    (h30 : (cc5DilutionGraph x y t).Adj ⟨i, a3⟩ ⟨i, a0⟩)
    (hne03 : a0 ≠ a3)
    (hne12 : a1 ≠ a2) :
    False := by
  have hcases := cc5Dilution_adj_diff_col_next_cases x y t hx ht h01 (by simpa using hij)
  rcases hcases with rfl | rfl
  · obtain ⟨k1, ha0, hb1⟩ := cc5Dilution_neighbor_next_is_forward x y t hx ht ⟨i, a0⟩ ⟨cc5DilutionNext x y t i, a1⟩ h01 rfl
    obtain ⟨k2, ha3, hb2⟩ := cc5Dilution_neighbor_next_is_forward x y t hx ht ⟨i, a3⟩ ⟨cc5DilutionNext x y t i, a2⟩ h23.symm rfl
    have hk_ne : k1 ≠ k2 := by
      rintro rfl
      dsimp at ha0 ha3
      exact hne03 (ha0.trans ha3.symm)
    have ha1_eq : a1 = cc5DilutionForwardPartner (cc5DilutionWord x y t (cc5DilutionNext x y t i)) k1 := by
      cases hb1; rfl
    have ha2_eq : a2 = cc5DilutionForwardPartner (cc5DilutionWord x y t (cc5DilutionNext x y t i)) k2 := by
      cases hb2; rfl
    have hadj_fwd : (cc5DilutionColGraph (cc5DilutionWord x y t i)).Adj
        (cc5DilutionForwardTerminal (cc5DilutionWord x y t i) k1)
        (cc5DilutionForwardTerminal (cc5DilutionWord x y t i) k2) := by
      have hadj := cc5Dilution_adj_same_col x y t hx ht i a0 a3 h30.symm
      dsimp at ha0 ha3
      rwa [ha0, ha3] at hadj
    have hadj_partner : (cc5DilutionColGraph (cc5DilutionWord x y t (cc5DilutionNext x y t i))).Adj
        (cc5DilutionForwardPartner (cc5DilutionWord x y t (cc5DilutionNext x y t i)) k1)
        (cc5DilutionForwardPartner (cc5DilutionWord x y t (cc5DilutionNext x y t i)) k2) := by
      have hadj := cc5Dilution_adj_same_col x y t hx ht (cc5DilutionNext x y t i) a1 a2 h12
      rwa [ha1_eq, ha2_eq] at hadj
    exact cc5Dilution_no_simultaneous_forward_adj (cc5DilutionWord x y t i) (cc5DilutionWord x y t (cc5DilutionNext x y t i)) k1 k2 hk_ne ⟨hadj_fwd, hadj_partner⟩
  · obtain ⟨k1, ha1, hb0⟩ := cc5Dilution_neighbor_next_is_forward x y t hx ht ⟨j, a1⟩ ⟨cc5DilutionNext x y t j, a0⟩ h01.symm rfl
    obtain ⟨k2, ha2, hb3⟩ := cc5Dilution_neighbor_next_is_forward x y t hx ht ⟨j, a2⟩ ⟨cc5DilutionNext x y t j, a3⟩ h23 rfl
    have hk_ne : k1 ≠ k2 := by
      rintro rfl
      dsimp at ha1 ha2
      exact hne12 (ha1.trans ha2.symm)
    have ha0_eq : a0 = cc5DilutionForwardPartner (cc5DilutionWord x y t (cc5DilutionNext x y t j)) k1 := by
      cases hb0; rfl
    have ha3_eq : a3 = cc5DilutionForwardPartner (cc5DilutionWord x y t (cc5DilutionNext x y t j)) k2 := by
      cases hb3; rfl
    have hadj_fwd : (cc5DilutionColGraph (cc5DilutionWord x y t j)).Adj
        (cc5DilutionForwardTerminal (cc5DilutionWord x y t j) k1)
        (cc5DilutionForwardTerminal (cc5DilutionWord x y t j) k2) := by
      have hadj := cc5Dilution_adj_same_col x y t hx ht j a1 a2 h12
      dsimp at ha1 ha2
      rwa [ha1, ha2] at hadj
    have hadj_partner : (cc5DilutionColGraph (cc5DilutionWord x y t (cc5DilutionNext x y t j))).Adj
        (cc5DilutionForwardPartner (cc5DilutionWord x y t (cc5DilutionNext x y t j)) k1)
        (cc5DilutionForwardPartner (cc5DilutionWord x y t (cc5DilutionNext x y t j)) k2) := by
      have hadj := cc5Dilution_adj_same_col x y t hx ht (cc5DilutionNext x y t j) a0 a3 h30.symm
      rwa [ha0_eq, ha3_eq] at hadj
    exact cc5Dilution_no_simultaneous_forward_adj (cc5DilutionWord x y t j) (cc5DilutionWord x y t (cc5DilutionNext x y t j)) k1 k2 hk_ne ⟨hadj_fwd, hadj_partner⟩

noncomputable def cc5DilutionBlockJunctionData (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    BlockJunctionData (cc5DilutionGraph x y t) (Fin (cc5DilutionColumnCount x y t)) where
  blockOf := fun v => v.1
  IsJunction := fun e => Sym2.lift ⟨fun a b => a.1 ≠ b.1, by intros a b; exact propext ne_comm⟩ e
  isJunctionDecidable := by intro e; classical infer_instance
  edge_internal_or_junction := by
    intro a b hadj
    change a.1 ≠ b.1 ∨ a.1 = b.1
    exact ne_or_eq a.1 b.1
  junction_changes_block := by
    intro a b hadj hj
    exact hj
  consecutive_junction_returns := by
    intro a b c hab hbc hj1 hj2
    exact cc5Dilution_consecutive_junction_returns x y t hx ht a b c hab hbc hj1 hj2

lemma cc5Dilution_visitedBlocks_card_eq_one_of_junctionCount_zero
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (v : CC5DilutionVertex x y t)
    (p : (cc5DilutionGraph x y t).Walk v v)
    (h0 : walkJunctionCount (cc5DilutionBlockJunctionData x y t hx ht) p = 0) :
    (walkVisitedBlocks (fun z : CC5DilutionVertex x y t => z.1) p).card = 1 := by
  have := walkVisitedBlocks_card_eq_one_of_junctionCount_zero (cc5DilutionBlockJunctionData x y t hx ht) p h0
  exact this

lemma cc5Dilution_no_cycle_len_3_two_junctions
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (v : CC5DilutionVertex x y t)
    (p : (cc5DilutionGraph x y t).Walk v v) (hp : p.IsCycle)
    (hlen : p.length = 3)
    (h2 : walkJunctionCount (cc5DilutionBlockJunctionData x y t hx ht) p = 2) :
    False := by
  obtain ⟨v1, v2, h1, h2_step, h3, rfl⟩ := matchWalk3 p hlen
  have hnod := hp.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hnod
  have hne12 : v1 ≠ v2 := hnod.1.1
  have hne10 : v1 ≠ v := hnod.1.2.1
  have hne20 : v2 ≠ v := hnod.2.1.1
  let D := cc5DilutionBlockJunctionData x y t hx ht
  have h2' : (([s(v, v1), s(v1, v2), s(v2, v)].filter D.IsJunction)).length = 2 := by
    simpa [walkJunctionCount, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil] using h2
  by_cases hj1 : D.IsJunction s(v, v1) <;>
  by_cases hj2 : D.IsJunction s(v1, v2) <;>
  by_cases hj3 : D.IsJunction s(v2, v)
  · have hlen3 : (([s(v, v1), s(v1, v2), s(v2, v)].filter D.IsJunction)).length = 3 := by
      simp [List.filter, hj1, hj2, hj3]
    omega
  · change v.1 ≠ v1.1 at hj1
    change v1.1 ≠ v2.1 at hj2
    have hret := cc5Dilution_consecutive_junction_returns x y t hx ht v v1 v2 h1 h2_step hj1 hj2
    exact hne20 hret.symm
  · change v.1 ≠ v1.1 at hj1
    change v2.1 ≠ v.1 at hj3
    have hret := cc5Dilution_consecutive_junction_returns x y t hx ht v1 v v2 h1.symm h3.symm hj1.symm hj3.symm
    exact hne12 hret
  · have hlen1 : (([s(v, v1), s(v1, v2), s(v2, v)].filter D.IsJunction)).length = 1 := by
      simp [List.filter, hj1, hj2, hj3]
    omega
  · change v1.1 ≠ v2.1 at hj2
    change v2.1 ≠ v.1 at hj3
    have hret := cc5Dilution_consecutive_junction_returns x y t hx ht v1 v2 v h2_step h3 hj2 hj3
    exact hne10 hret
  · have hlen1 : (([s(v, v1), s(v1, v2), s(v2, v)].filter D.IsJunction)).length = 1 := by
      simp [List.filter, hj1, hj2, hj3]
    omega
  · have hlen1 : (([s(v, v1), s(v1, v2), s(v2, v)].filter D.IsJunction)).length = 1 := by
      simp [List.filter, hj1, hj2, hj3]
    omega
  · have hlen0 : (([s(v, v1), s(v1, v2), s(v2, v)].filter D.IsJunction)).length = 0 := by
      simp [List.filter, hj1, hj2, hj3]
    omega

lemma cc5Dilution_no_cycle_len_4_two_junctions
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (v : CC5DilutionVertex x y t)
    (p : (cc5DilutionGraph x y t).Walk v v) (hp : p.IsCycle)
    (hlen : p.length = 4)
    (h2 : walkJunctionCount (cc5DilutionBlockJunctionData x y t hx ht) p = 2) :
    False := by
  have : NeZero (cc5DilutionColumnCount x y t) := ⟨Nat.ne_of_gt (cc5DilutionColumnCount_pos x y t hx ht)⟩
  obtain ⟨v1, v2, v3, h01, h12, h23, h30, rfl⟩ := matchWalk4 p hlen
  have hnod := hp.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hnod
  have hne12 : v1 ≠ v2 := hnod.1.1
  have hne13 : v1 ≠ v3 := hnod.1.2.1
  have hne10 : v1 ≠ v := hnod.1.2.2.1
  have hne23 : v2 ≠ v3 := hnod.2.1.1
  have hne20 : v2 ≠ v := hnod.2.1.2.1
  have hne30 : v3 ≠ v := hnod.2.2.1.1
  let D := cc5DilutionBlockJunctionData x y t hx ht
  have h2' : (([s(v, v1), s(v1, v2), s(v2, v3), s(v3, v)].filter D.IsJunction)).length = 2 := by
    simpa [walkJunctionCount, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil] using h2
  by_cases hj1 : D.IsJunction s(v, v1) <;>
  by_cases hj2 : D.IsJunction s(v1, v2) <;>
  by_cases hj3 : D.IsJunction s(v2, v3) <;>
  by_cases hj4 : D.IsJunction s(v3, v)
  · have hlen4 : (([s(v, v1), s(v1, v2), s(v2, v3), s(v3, v)].filter D.IsJunction)).length = 4 := by simp [List.filter, hj1, hj2, hj3, hj4]
    omega
  · have hlen3 : (([s(v, v1), s(v1, v2), s(v2, v3), s(v3, v)].filter D.IsJunction)).length = 3 := by simp [List.filter, hj1, hj2, hj3, hj4]
    omega
  · have hlen3 : (([s(v, v1), s(v1, v2), s(v2, v3), s(v3, v)].filter D.IsJunction)).length = 3 := by simp [List.filter, hj1, hj2, hj3, hj4]
    omega
  · change v.1 ≠ v1.1 at hj1; change v1.1 ≠ v2.1 at hj2
    have hret := cc5Dilution_consecutive_junction_returns x y t hx ht v v1 v2 h01 h12 hj1 hj2
    exact hne20 hret.symm
  · have hlen3 : (([s(v, v1), s(v1, v2), s(v2, v3), s(v3, v)].filter D.IsJunction)).length = 3 := by simp [List.filter, hj1, hj2, hj3, hj4]
    omega
  · change v.1 ≠ v1.1 at hj1
    change v2.1 ≠ v3.1 at hj3
    change ¬ (v1.1 ≠ v2.1) at hj2
    change ¬ (v3.1 ≠ v.1) at hj4
    push Not at hj2 hj4
    rcases v with ⟨i0, a0⟩
    rcases v3 with ⟨i3, a3⟩
    rcases v1 with ⟨j1, a1⟩
    rcases v2 with ⟨j2, a2⟩
    dsimp at hj1 hj2 hj3 hj4 hne30 hne12 ⊢
    subst hj4; subst hj2
    have hne03_local : a0 ≠ a3 := by intro heq; apply hne30; rw [heq]
    have hne12_local : a1 ≠ a2 := by intro heq; apply hne12; rw [heq]
    exact cc5Dilution_no_opposite_junctions x y t hx ht i3 j1 a0 a3 a1 a2 hj1 h01 h12 h23 h30 hne03_local hne12_local
  · change v.1 ≠ v1.1 at hj1; change v3.1 ≠ v.1 at hj4
    have hret := cc5Dilution_consecutive_junction_returns x y t hx ht v1 v v3 h01.symm h30.symm hj1.symm hj4.symm
    exact hne13 hret
  · have hlen1 : (([s(v, v1), s(v1, v2), s(v2, v3), s(v3, v)].filter D.IsJunction)).length = 1 := by simp [List.filter, hj1, hj2, hj3, hj4]
    omega
  · have hlen3 : (([s(v, v1), s(v1, v2), s(v2, v3), s(v3, v)].filter D.IsJunction)).length = 3 := by simp [List.filter, hj1, hj2, hj3, hj4]
    omega
  · change v1.1 ≠ v2.1 at hj2; change v2.1 ≠ v3.1 at hj3
    have hret := cc5Dilution_consecutive_junction_returns x y t hx ht v1 v2 v3 h12 h23 hj2 hj3
    exact hne13 hret
  · change v1.1 ≠ v2.1 at hj2
    change v3.1 ≠ v.1 at hj4
    change ¬ (v.1 ≠ v1.1) at hj1
    change ¬ (v2.1 ≠ v3.1) at hj3
    push Not at hj1 hj3
    rcases v1 with ⟨i1, a0⟩
    rcases v with ⟨i0, a3⟩
    rcases v2 with ⟨j2, a1⟩
    rcases v3 with ⟨j3, a2⟩
    dsimp at hj1 hj2 hj3 hj4 hne10 hne23 ⊢
    subst hj1; subst hj3
    have hne10_local : a0 ≠ a3 := by intro heq; apply hne10; rw [heq]
    have hne23_local : a1 ≠ a2 := by intro heq; apply hne23; rw [heq]
    exact cc5Dilution_no_opposite_junctions x y t hx ht i0 j2 a0 a3 a1 a2 hj2 h12 h23 h30 h01 hne10_local hne23_local
  · have hlen1 : (([s(v, v1), s(v1, v2), s(v2, v3), s(v3, v)].filter D.IsJunction)).length = 1 := by simp [List.filter, hj1, hj2, hj3, hj4]
    omega
  · change v2.1 ≠ v3.1 at hj3; change v3.1 ≠ v.1 at hj4
    have hret := cc5Dilution_consecutive_junction_returns x y t hx ht v2 v3 v h23 h30 hj3 hj4
    exact hne20 hret
  · have hlen1 : (([s(v, v1), s(v1, v2), s(v2, v3), s(v3, v)].filter D.IsJunction)).length = 1 := by simp [List.filter, hj1, hj2, hj3, hj4]
    omega
  · have hlen1 : (([s(v, v1), s(v1, v2), s(v2, v3), s(v3, v)].filter D.IsJunction)).length = 1 := by simp [List.filter, hj1, hj2, hj3, hj4]
    omega
  · have hlen0 : (([s(v, v1), s(v1, v2), s(v2, v3), s(v3, v)].filter D.IsJunction)).length = 0 := by simp [List.filter, hj1, hj2, hj3, hj4]
    omega

/-- Multi-column short-cycle obligation for the mixed CC5 word.  The common
ordered block projection reduces this to terminal distances and junction
counts, uniformly for active and neutral columns. -/
theorem cc5DilutionCycle_length_junction
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (v : CC5DilutionVertex x y t)
    (p : (cc5DilutionGraph x y t).Walk v v) (hp : p.IsCycle)
    (hjunction : 2 <= (walkVisitedBlocks
      (fun z : CC5DilutionVertex x y t => z.1) p).card) :
    5 <= p.length := by
  by_contra hlt
  push Not at hlt
  have h3 := hp.three_le_length
  have hcases := short_cycle_junction_count_cases (cc5DilutionBlockJunctionData x y t hx ht) p hp (by omega)
  rcases hcases with h0 | h2
  · have hcard := cc5Dilution_visitedBlocks_card_eq_one_of_junctionCount_zero x y t hx ht v p h0
    omega
  · interval_cases hlen : p.length
    · exact (cc5Dilution_no_cycle_len_3_two_junctions x y t hx ht v p hp hlen h2).elim
    · exact (cc5Dilution_no_cycle_len_4_two_junctions x y t hx ht v p hp hlen h2).elim

theorem cc5DilutionGraph_girth_lower
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    5 <= (cc5DilutionGraph x y t).girth := by
  apply girth_lower_of_cycle_lengths 5
  · intro hacyclic
    exact hacyclic (cc5DilutionFirstPoleCycle5 x y t hx ht)
      (cc5DilutionFirstPoleCycle5_isCycle x y t hx ht)
  · intro v p hp
    apply cycle_length_lower_of_visitedBlocks
      (fun z : CC5DilutionVertex x y t => z.1) p 5
    · exact cc5DilutionCycle_length_local x y t hx ht v p hp
    · exact cc5DilutionCycle_length_junction x y t hx ht v p hp

theorem cc5DilutionGraph_girth_upper
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (cc5DilutionGraph x y t).girth <= 5 := by
  exact (girth_le_cycle_length (cc5DilutionFirstPoleCycle5 x y t hx ht)
    (cc5DilutionFirstPoleCycle5_isCycle x y t hx ht)).trans_eq
      (cc5DilutionFirstPoleCycle5_length x y t hx ht)

theorem cc5DilutionGraph_girth (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (cc5DilutionGraph x y t).girth = 5 :=
  Nat.le_antisymm (cc5DilutionGraph_girth_upper x y t hx ht)
    (cc5DilutionGraph_girth_lower x y t hx ht)

lemma cc5DilutionActiveCast_surjective {k : CC5DilutionKind}
    (hk : k = .active) : Function.Surjective (cc5DilutionActiveCast hk) := by
  subst k
  intro u
  exact ⟨u, rfl⟩

end SnarkBounds
