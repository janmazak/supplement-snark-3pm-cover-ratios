module

public import Cubic.GraphData
public import SnarkBounds.GraphProperties
public import SnarkBounds.GraphIsoCoverage
public import SnarkBounds.CyclicConnectivity
public import SnarkBounds.BoundaryMembership
public import SnarkBounds.FourPoleClosure
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Cubic.Basic
public import SnarkBounds.CC5Construction.DPole
public import SnarkBounds.CC5Construction.ColGraph
public import Mathlib.Tactic.Abel

@[expose] public section


/-!
# The four-periodic cyclic-connectivity-5 lift

This module corresponds to the definition and parameter-count paragraph of
`sec:cc5certifiedproof` in `an earlier extended-results draft`. It contains the concrete
five-pole and the seven edge classes of `cc5Lift`. Girth, matching reflection,
and cut reflection belong in separate proof modules.
-/

namespace SnarkBounds

open SimpleGraph Finset

abbrev CC5Vertex (n : Nat) := Fin (4 * n) × CC5Side × DVertexCC5

def cc5Next (n : Nat) [NeZero (4 * n)] (i : Fin (4 * n)) : Fin (4 * n) :=
  ⟨(i.val + 1) % (4 * n), Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne (4 * n)))⟩

/-- Under the paper hypothesis, `cc5Next` is ordinary addition by one in the
cyclic group `Fin (4*n)`. -/
lemma cc5Next_eq_add (n : Nat) [NeZero (4 * n)] (i : Fin (4 * n))
    (hlarge : 1 < 4 * n) :
    cc5Next n i = i + 1 := by
  apply Fin.ext
  simp [cc5Next, Fin.val_add, Nat.mod_eq_of_lt hlarge]

lemma cc5Next_injective (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) :
    Function.Injective (cc5Next n) := by
  intro i j hij
  rw [cc5Next_eq_add n i (by omega), cc5Next_eq_add n j (by omega)] at hij
  exact add_right_cancel hij

/-- The preceding column, used to normalize all incoming seam cases. -/
def cc5Prev (n : Nat) [NeZero (4 * n)] (i : Fin (4 * n)) : Fin (4 * n) :=
  i - 1

lemma cc5Next_prev (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (i : Fin (4 * n)) : cc5Next n (cc5Prev n i) = i := by
  rw [cc5Next_eq_add n _ (by omega)]
  simp [cc5Prev]

lemma cc5Prev_next (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (i : Fin (4 * n)) : cc5Prev n (cc5Next n i) = i := by
  rw [cc5Next_eq_add n _ (by omega)]
  simp [cc5Prev]

lemma cc5Next_existsUnique_preimage (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (j : Fin (4 * n)) : ∃! i, cc5Next n i = j := by
  refine ⟨cc5Prev n j, cc5Next_prev n hn j, ?_⟩
  intro i hi
  exact cc5Next_injective n hn (hi.trans (cc5Next_prev n hn j).symm)

/-- The seven-class incidence relation: two internal classes, the `w` rung,
and the four directed seam classes from the TeX construction. -/
def cc5LiftRel (n : Nat) [NeZero (4 * n)]
    (a b : CC5Vertex n) : Prop :=
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ dGraph.Adj a.2.2 b.2.2) ∨
  (∃ i, (a = ⟨i, .A, dTerminalVertex .w⟩ ∧
          b = ⟨i, .B, dTerminalVertex .w⟩) ∨
        (b = ⟨i, .A, dTerminalVertex .w⟩ ∧
          a = ⟨i, .B, dTerminalVertex .w⟩)) ∨
  (∃ i,
    (a = ⟨i, .A, dTerminalVertex .u⟩ ∧
      b = ⟨cc5Next n i, .B, dTerminalVertex .v⟩) ∨
    (b = ⟨i, .A, dTerminalVertex .u⟩ ∧
      a = ⟨cc5Next n i, .B, dTerminalVertex .v⟩) ∨
    (a = ⟨i, .A, dTerminalVertex .v⟩ ∧
      b = ⟨cc5Next n i, .B, dTerminalVertex .x⟩) ∨
    (b = ⟨i, .A, dTerminalVertex .v⟩ ∧
      a = ⟨cc5Next n i, .B, dTerminalVertex .x⟩) ∨
    (a = ⟨i, .B, dTerminalVertex .y⟩ ∧
      b = ⟨cc5Next n i, .A, dTerminalVertex .x⟩) ∨
    (b = ⟨i, .B, dTerminalVertex .y⟩ ∧
      a = ⟨cc5Next n i, .A, dTerminalVertex .x⟩) ∨
    (a = ⟨i, .B, dTerminalVertex .u⟩ ∧
      b = ⟨cc5Next n i, .A, dTerminalVertex .y⟩) ∨
    (b = ⟨i, .B, dTerminalVertex .u⟩ ∧
      a = ⟨cc5Next n i, .A, dTerminalVertex .y⟩))

/-- The explicit graph `F_n`. The zero-modulus branch makes the definition
total; every paper theorem assumes `2 <= n`. -/
noncomputable def cc5Lift (n : Nat) : SimpleGraph (CC5Vertex n) :=
  if h : 0 < 4 * n then
    letI : NeZero (4 * n) := ⟨Nat.ne_of_gt h⟩
    SimpleGraph.fromRel (cc5LiftRel n)
  else ⊥

noncomputable instance cc5Lift_decidableRel (n : Nat) :
    DecidableRel (cc5Lift n).Adj := Classical.decRel _

/-- Embed one internal copy of the five-pole into the global lift. -/
def cc5PoleEmbedding (n : Nat) (i : Fin (4 * n)) (side : CC5Side) :
    DVertexCC5 ↪ CC5Vertex n where
  toFun := fun z => ⟨i, side, z⟩
  inj' := by intro u v h; simpa using congrArg (fun z => z.2.2) h

/-- Every internal five-pole edge remains an edge of the global lift. -/
def cc5PoleHom (n : Nat) (hn : 2 ≤ n) (i : Fin (4 * n)) (side : CC5Side) :
    dGraph →g cc5Lift n where
  toFun := cc5PoleEmbedding n i side
  map_rel' := by
    intro u v huv
    have hpos : 0 < 4 * n := by omega
    have : NeZero (4 * n) := ⟨Nat.ne_of_gt hpos⟩
    dsimp [cc5Lift]
    rw [dite_eq_left hpos, SimpleGraph.fromRel_adj]
    refine ⟨fun heq => huv.ne ((cc5PoleEmbedding n i side).injective heq), ?_⟩
    exact Or.inl (Or.inl ⟨rfl, rfl, huv⟩)

/-- The explicit internal 5-cycle, transported into any pole of the lift. -/
noncomputable def cc5PoleCycle5 (n : Nat) (hn : 2 ≤ n)
    (i : Fin (4 * n)) (side : CC5Side) :
    (cc5Lift n).Walk (cc5PoleEmbedding n i side 0)
      (cc5PoleEmbedding n i side 0) :=
  dCycle5.map (cc5PoleHom n hn i side)

lemma cc5PoleCycle5_isCycle (n : Nat) (hn : 2 ≤ n)
    (i : Fin (4 * n)) (side : CC5Side) :
    (cc5PoleCycle5 n hn i side).IsCycle := by
  exact dCycle5_isCycle.map (cc5PoleEmbedding n i side).injective

lemma cc5PoleCycle5_length (n : Nat) (hn : 2 ≤ n)
    (i : Fin (4 * n)) (side : CC5Side) :
    (cc5PoleCycle5 n hn i side).length = 5 := by
  simp [cc5PoleCycle5, dCycle5, SimpleGraph.Walk.map, SimpleGraph.Walk.length]

/-- The complete vertex fiber of one internal five-pole. -/
def cc5PoleShore (n : Nat) (i : Fin (4 * n)) (side : CC5Side) :
    Finset (CC5Vertex n) :=
  Finset.univ.map (cc5PoleEmbedding n i side)

@[simp] lemma cc5PoleEmbedding_mem_shore (n : Nat) (i : Fin (4 * n))
    (side : CC5Side) (u : DVertexCC5) :
    cc5PoleEmbedding n i side u ∈ cc5PoleShore n i side := by
  simp [cc5PoleShore]

/-- The internal pole embeds into the graph induced by its full vertex
fiber. -/
def cc5PoleInducedHom (n : Nat) (hn : 2 ≤ n)
    (i : Fin (4 * n)) (side : CC5Side) :
    dGraph →g (cc5Lift n).induce (cc5PoleShore n i side : Set (CC5Vertex n)) where
  toFun := fun u => ⟨cc5PoleEmbedding n i side u,
    cc5PoleEmbedding_mem_shore n i side u⟩
  map_rel' := by
    intro u v huv
    exact (cc5PoleHom n hn i side).map_rel huv

/-- The induced 5-cycle on a pole fiber. -/
noncomputable def cc5PoleInducedCycle5 (n : Nat) (hn : 2 ≤ n)
    (i : Fin (4 * n)) (side : CC5Side) :
    ((cc5Lift n).induce (cc5PoleShore n i side : Set (CC5Vertex n))).Walk
      ((cc5PoleInducedHom n hn i side) 0)
      ((cc5PoleInducedHom n hn i side) 0) :=
  dCycle5.map (cc5PoleInducedHom n hn i side)

lemma cc5PoleInducedCycle5_isCycle (n : Nat) (hn : 2 ≤ n)
    (i : Fin (4 * n)) (side : CC5Side) :
    (cc5PoleInducedCycle5 n hn i side).IsCycle := by
  apply dCycle5_isCycle.map
  intro u v huv
  exact (cc5PoleEmbedding n i side).injective (congrArg Subtype.val huv)

/-- A pole on the opposite side of the same column lies in the complement of
the selected `A` pole fiber. -/
def cc5PoleComplementHomA (n : Nat) (hn : 2 ≤ n) (i : Fin (4 * n)) :
    dGraph →g (cc5Lift n).induce
      ((Finset.univ \ cc5PoleShore n i .A : Finset (CC5Vertex n)) : Set (CC5Vertex n)) where
  toFun := fun u => ⟨cc5PoleEmbedding n i .B u, by
    simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
      Finset.mem_coe]
    simp only [cc5PoleShore, Finset.mem_map, Finset.mem_univ, true_and]
    rintro ⟨v, heq⟩
    have hs : CC5Side.A = CC5Side.B :=
      congrArg (fun z : CC5Vertex n => z.2.1) heq
    exact absurd hs (by decide)⟩
  map_rel' := by
    intro u v huv
    exact (cc5PoleHom n hn i .B).map_rel huv

/-- An explicit induced 5-cycle in the complementary shore of an `A` pole
fiber. -/
noncomputable def cc5PoleComplementCycle5A (n : Nat) (hn : 2 ≤ n)
    (i : Fin (4 * n)) :
    ((cc5Lift n).induce
      ((Finset.univ \ cc5PoleShore n i .A : Finset (CC5Vertex n)) : Set (CC5Vertex n))).Walk
      ((cc5PoleComplementHomA n hn i) 0)
      ((cc5PoleComplementHomA n hn i) 0) :=
  dCycle5.map (cc5PoleComplementHomA n hn i)

lemma cc5PoleComplementCycle5A_isCycle (n : Nat) (hn : 2 ≤ n)
    (i : Fin (4 * n)) :
    (cc5PoleComplementCycle5A n hn i).IsCycle := by
  apply dCycle5_isCycle.map
  intro u v huv
  exact (cc5PoleEmbedding n i .B).injective (congrArg Subtype.val huv)

/-- The witness half of the girth calculation is complete: every lift contains
an internal 5-cycle. -/
theorem cc5Lift_girth_le_five (n : Nat) (hn : 2 ≤ n) :
    (cc5Lift n).girth ≤ 5 := by
  have hpos : 0 < 4 * n := by omega
  let i : Fin (4 * n) := ⟨0, hpos⟩
  exact (girth_le_cycle_length (cc5PoleCycle5 n hn i .A)
    (cc5PoleCycle5_isCycle n hn i .A)).trans_eq
      (cc5PoleCycle5_length n hn i .A)

theorem CC5Side_card : Fintype.card CC5Side = 2 := by decide

theorem cc5Vertex_card (n : Nat) : Fintype.card (CC5Vertex n) = 200 * n := by
  unfold CC5Vertex DVertexCC5
  simp [Fintype.card_prod, Fintype.card_fin, CC5Side_card]
  ring

/-! ### Local incidence classification of the lift

Every vertex has exactly two internal five-pole neighbours plus one external
edge: the `w` rung for the `w` terminal and one directed seam lane for each of
`u`, `v`, `x`, `y`. The lemmas below make this classification explicit. -/

lemma cc5Col_eq_of_eq {n : Nat} {a b : CC5Vertex n} (h : a = b) : a.1 = b.1 :=
  congrArg (fun w : CC5Vertex n => w.1) h

lemma cc5Side_eq_of_eq {n : Nat} {a b : CC5Vertex n} (h : a = b) : a.2.1 = b.2.1 :=
  congrArg (fun w : CC5Vertex n => w.2.1) h

lemma cc5Vertex_eq_of_eq {n : Nat} {a b : CC5Vertex n} (h : a = b) : a.2.2 = b.2.2 :=
  congrArg (fun w : CC5Vertex n => w.2.2) h

/-- The external neighbour of a terminal vertex `dTerminalVertex t` placed in
the `A` copy of column `i`. -/
def cc5ExtA (n : Nat) [NeZero (4 * n)] (i : Fin (4 * n)) : DTerminal → CC5Vertex n
  | .u => ⟨cc5Next n i, .B, dTerminalVertex .v⟩
  | .v => ⟨cc5Next n i, .B, dTerminalVertex .x⟩
  | .w => ⟨i, .B, dTerminalVertex .w⟩
  | .x => ⟨cc5Prev n i, .B, dTerminalVertex .y⟩
  | .y => ⟨cc5Prev n i, .B, dTerminalVertex .u⟩

/-- The external neighbour of a terminal vertex `dTerminalVertex t` placed in
the `B` copy of column `i`. -/
def cc5ExtB (n : Nat) [NeZero (4 * n)] (i : Fin (4 * n)) : DTerminal → CC5Vertex n
  | .u => ⟨cc5Next n i, .A, dTerminalVertex .y⟩
  | .v => ⟨cc5Prev n i, .A, dTerminalVertex .u⟩
  | .w => ⟨i, .A, dTerminalVertex .w⟩
  | .x => ⟨cc5Prev n i, .A, dTerminalVertex .v⟩
  | .y => ⟨cc5Next n i, .A, dTerminalVertex .x⟩

/-- The external edge leaving terminal `t` of an `A` pole fiber. -/
def cc5PoleBoundaryEdgeA (n : Nat) [NeZero (4 * n)]
    (i : Fin (4 * n)) (t : DTerminal) : Sym2 (CC5Vertex n) :=
  s(cc5PoleEmbedding n i .A (dTerminalVertex t), cc5ExtA n i t)

/-- The five candidate boundary edges of an `A` pole fiber. -/
def cc5PoleBoundaryEdgesA (n : Nat) [NeZero (4 * n)]
    (i : Fin (4 * n)) : Finset (Sym2 (CC5Vertex n)) :=
  Finset.univ.image (cc5PoleBoundaryEdgeA n i)

lemma cc5PoleBoundaryEdgeA_injective (n : Nat) [NeZero (4 * n)]
    (i : Fin (4 * n)) : Function.Injective (cc5PoleBoundaryEdgeA n i) := by
  intro a b hab
  change s(cc5PoleEmbedding n i .A (dTerminalVertex a), cc5ExtA n i a) =
    s(cc5PoleEmbedding n i .A (dTerminalVertex b), cc5ExtA n i b) at hab
  rw [Sym2.eq_iff] at hab
  rcases hab with hab | hab
  · exact dTerminalVertex_injective (cc5Vertex_eq_of_eq hab.1)
  · have hs0 := cc5Side_eq_of_eq hab.1
    have hext : (cc5ExtA n i b).2.1 = CC5Side.B := by cases b <;> rfl
    have hs : CC5Side.A = CC5Side.B := hs0.trans hext
    exact absurd hs (by decide)

lemma cc5PoleBoundaryEdgesA_card (n : Nat) [NeZero (4 * n)]
    (i : Fin (4 * n)) : (cc5PoleBoundaryEdgesA n i).card = 5 := by
  rw [cc5PoleBoundaryEdgesA, Finset.card_image_of_injective _
    (cc5PoleBoundaryEdgeA_injective n i), Finset.card_univ]
  decide

lemma cc5Emb_injective (n : Nat) (i : Fin (4 * n)) (s : CC5Side) :
    Function.Injective (fun u' : DVertexCC5 => (⟨i, s, u'⟩ : CC5Vertex n)) := by
  intro u1 u2 h
  simpa using cc5Vertex_eq_of_eq h

/-- Two vertices in the same copy are related exactly by an internal
five-pole edge. -/
lemma cc5LiftRel_sameSide (n : Nat) [NeZero (4 * n)] (i j : Fin (4 * n)) (s : CC5Side)
    (u v : DVertexCC5) :
    cc5LiftRel n ⟨i, s, u⟩ ⟨j, s, v⟩ ↔ (i = j ∧ dGraph.Adj u v) := by
  constructor
  · intro h
    simp only [cc5LiftRel] at h
    rcases h with ⟨h1, _, h3⟩ | ⟨k, h⟩ | ⟨k, h⟩
    · exact ⟨h1, h3⟩
    · rcases h with h | h
      · have e1 : s = CC5Side.A := cc5Side_eq_of_eq h.1
        have e2 : s = CC5Side.B := cc5Side_eq_of_eq h.2
        exact absurd (e1.symm.trans e2) (by decide)
      · have e1 : s = CC5Side.A := cc5Side_eq_of_eq h.1
        have e2 : s = CC5Side.B := cc5Side_eq_of_eq h.2
        exact absurd (e1.symm.trans e2) (by decide)
    · rcases h with h | h | h | h | h | h | h | h
      · have e1 : s = CC5Side.A := cc5Side_eq_of_eq h.1
        have e2 : s = CC5Side.B := cc5Side_eq_of_eq h.2
        exact absurd (e1.symm.trans e2) (by decide)
      · have e1 : s = CC5Side.A := cc5Side_eq_of_eq h.1
        have e2 : s = CC5Side.B := cc5Side_eq_of_eq h.2
        exact absurd (e1.symm.trans e2) (by decide)
      · have e1 : s = CC5Side.A := cc5Side_eq_of_eq h.1
        have e2 : s = CC5Side.B := cc5Side_eq_of_eq h.2
        exact absurd (e1.symm.trans e2) (by decide)
      · have e1 : s = CC5Side.A := cc5Side_eq_of_eq h.1
        have e2 : s = CC5Side.B := cc5Side_eq_of_eq h.2
        exact absurd (e1.symm.trans e2) (by decide)
      · have e1 : s = CC5Side.B := cc5Side_eq_of_eq h.1
        have e2 : s = CC5Side.A := cc5Side_eq_of_eq h.2
        exact absurd (e1.symm.trans e2) (by decide)
      · have e1 : s = CC5Side.B := cc5Side_eq_of_eq h.1
        have e2 : s = CC5Side.A := cc5Side_eq_of_eq h.2
        exact absurd (e1.symm.trans e2) (by decide)
      · have e1 : s = CC5Side.B := cc5Side_eq_of_eq h.1
        have e2 : s = CC5Side.A := cc5Side_eq_of_eq h.2
        exact absurd (e1.symm.trans e2) (by decide)
      · have e1 : s = CC5Side.B := cc5Side_eq_of_eq h.1
        have e2 : s = CC5Side.A := cc5Side_eq_of_eq h.2
        exact absurd (e1.symm.trans e2) (by decide)
  · rintro ⟨hij, hadj⟩
    exact Or.inl ⟨hij, rfl, hadj⟩

/-- The `A`-to-`B` seam and rung table, with every column condition normalized
to `cc5Next n i` or `cc5Prev n i`. -/
lemma cc5LiftRel_crossAB (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (i j : Fin (4 * n)) (u v : DVertexCC5) :
    cc5LiftRel n ⟨i, .A, u⟩ ⟨j, .B, v⟩ ↔
      (u = dTerminalVertex .w ∧ v = dTerminalVertex .w ∧ i = j) ∨
      (u = dTerminalVertex .u ∧ v = dTerminalVertex .v ∧ j = cc5Next n i) ∨
      (u = dTerminalVertex .v ∧ v = dTerminalVertex .x ∧ j = cc5Next n i) ∨
      (u = dTerminalVertex .x ∧ v = dTerminalVertex .y ∧ j = cc5Prev n i) ∨
      (u = dTerminalVertex .y ∧ v = dTerminalVertex .u ∧ j = cc5Prev n i) := by
  constructor
  · intro h
    simp only [cc5LiftRel] at h
    rcases h with ⟨_, h2, _⟩ | ⟨k, h⟩ | ⟨k, h⟩
    · exact absurd h2 (by decide)
    · rcases h with h | h
      · exact Or.inl ⟨cc5Vertex_eq_of_eq h.1, cc5Vertex_eq_of_eq h.2,
          (cc5Col_eq_of_eq h.1).trans (cc5Col_eq_of_eq h.2).symm⟩
      · exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq h.1) (by decide)
    · rcases h with h | h | h | h | h | h | h | h
      · refine Or.inr (Or.inl ⟨cc5Vertex_eq_of_eq h.1, cc5Vertex_eq_of_eq h.2, ?_⟩)
        have hik : i = k := cc5Col_eq_of_eq h.1
        have hjk : j = cc5Next n k := cc5Col_eq_of_eq h.2
        rw [hik, ← hjk]
      · exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq h.1) (by decide)
      · refine Or.inr (Or.inr (Or.inl ⟨cc5Vertex_eq_of_eq h.1, cc5Vertex_eq_of_eq h.2, ?_⟩))
        have hik : i = k := cc5Col_eq_of_eq h.1
        have hjk : j = cc5Next n k := cc5Col_eq_of_eq h.2
        rw [hik, ← hjk]
      · exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq h.1) (by decide)
      · exact absurd (show CC5Side.A = CC5Side.B from cc5Side_eq_of_eq h.1) (by decide)
      · refine Or.inr (Or.inr (Or.inr (Or.inl
          ⟨cc5Vertex_eq_of_eq h.2, cc5Vertex_eq_of_eq h.1, ?_⟩)))
        have hik : i = cc5Next n k := cc5Col_eq_of_eq h.2
        have hjk : j = k := cc5Col_eq_of_eq h.1
        rw [hik, cc5Prev_next n hn k]
        exact hjk
      · exact absurd (show CC5Side.A = CC5Side.B from cc5Side_eq_of_eq h.1) (by decide)
      · refine Or.inr (Or.inr (Or.inr (Or.inr
          ⟨cc5Vertex_eq_of_eq h.2, cc5Vertex_eq_of_eq h.1, ?_⟩)))
        have hik : i = cc5Next n k := cc5Col_eq_of_eq h.2
        have hjk : j = k := cc5Col_eq_of_eq h.1
        rw [hik, cc5Prev_next n hn k]
        exact hjk
  · rintro (⟨hu, hv, hij⟩ | ⟨hu, hv, hj⟩ | ⟨hu, hv, hj⟩ | ⟨hu, hv, hj⟩ | ⟨hu, hv, hj⟩)
    · have ha : (⟨i, .A, u⟩ : CC5Vertex n) = ⟨i, .A, dTerminalVertex .w⟩ := by rw [hu]
      have hb : (⟨j, .B, v⟩ : CC5Vertex n) = ⟨i, .B, dTerminalVertex .w⟩ := by rw [hv, ← hij]
      exact Or.inr (Or.inl ⟨i, Or.inl ⟨ha, hb⟩⟩)
    · have ha : (⟨i, .A, u⟩ : CC5Vertex n) = ⟨i, .A, dTerminalVertex .u⟩ := by rw [hu]
      have hb : (⟨j, .B, v⟩ : CC5Vertex n) = ⟨cc5Next n i, .B, dTerminalVertex .v⟩ := by
        rw [hv, hj]
      exact Or.inr (Or.inr ⟨i, Or.inl ⟨ha, hb⟩⟩)
    · have ha : (⟨i, .A, u⟩ : CC5Vertex n) = ⟨i, .A, dTerminalVertex .v⟩ := by rw [hu]
      have hb : (⟨j, .B, v⟩ : CC5Vertex n) = ⟨cc5Next n i, .B, dTerminalVertex .x⟩ := by
        rw [hv, hj]
      exact Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))⟩)
    · have hic : cc5Next n (cc5Prev n i) = i := cc5Next_prev n hn i
      have ha : (⟨i, .A, u⟩ : CC5Vertex n) = ⟨cc5Next n (cc5Prev n i), .A,
          dTerminalVertex .x⟩ := by rw [hic, hu]
      have hb : (⟨j, .B, v⟩ : CC5Vertex n) = ⟨cc5Prev n i, .B, dTerminalVertex .y⟩ := by
        rw [hv, hj]
      refine Or.inr (Or.inr ⟨cc5Prev n i, ?_⟩)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, ha⟩)))))
    · have hic : cc5Next n (cc5Prev n i) = i := cc5Next_prev n hn i
      have ha : (⟨i, .A, u⟩ : CC5Vertex n) = ⟨cc5Next n (cc5Prev n i), .A,
          dTerminalVertex .y⟩ := by rw [hic, hu]
      have hb : (⟨j, .B, v⟩ : CC5Vertex n) = ⟨cc5Prev n i, .B, dTerminalVertex .u⟩ := by
        rw [hv, hj]
      refine Or.inr (Or.inr ⟨cc5Prev n i, ?_⟩)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, ha⟩))))))

/-- The `B`-to-`A` seam and rung table. -/
lemma cc5LiftRel_crossBA (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (i j : Fin (4 * n)) (u v : DVertexCC5) :
    cc5LiftRel n ⟨i, .B, u⟩ ⟨j, .A, v⟩ ↔
      (u = dTerminalVertex .w ∧ v = dTerminalVertex .w ∧ i = j) ∨
      (u = dTerminalVertex .v ∧ v = dTerminalVertex .u ∧ j = cc5Prev n i) ∨
      (u = dTerminalVertex .x ∧ v = dTerminalVertex .v ∧ j = cc5Prev n i) ∨
      (u = dTerminalVertex .y ∧ v = dTerminalVertex .x ∧ j = cc5Next n i) ∨
      (u = dTerminalVertex .u ∧ v = dTerminalVertex .y ∧ j = cc5Next n i) := by
  constructor
  · intro h
    simp only [cc5LiftRel] at h
    rcases h with ⟨_, h2, _⟩ | ⟨k, h⟩ | ⟨k, h⟩
    · exact absurd h2 (by decide)
    · rcases h with h | h
      · exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq h.1) (by decide)
      · exact Or.inl ⟨cc5Vertex_eq_of_eq h.2, cc5Vertex_eq_of_eq h.1,
          (cc5Col_eq_of_eq h.2).trans (cc5Col_eq_of_eq h.1).symm⟩
    · rcases h with h | h | h | h | h | h | h | h
      · exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq h.1) (by decide)
      · refine Or.inr (Or.inl ⟨cc5Vertex_eq_of_eq h.2, cc5Vertex_eq_of_eq h.1, ?_⟩)
        have hik : i = cc5Next n k := cc5Col_eq_of_eq h.2
        have hjk : j = k := cc5Col_eq_of_eq h.1
        rw [hik, cc5Prev_next n hn k]
        exact hjk
      · exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq h.1) (by decide)
      · refine Or.inr (Or.inr (Or.inl ⟨cc5Vertex_eq_of_eq h.2, cc5Vertex_eq_of_eq h.1, ?_⟩))
        have hik : i = cc5Next n k := cc5Col_eq_of_eq h.2
        have hjk : j = k := cc5Col_eq_of_eq h.1
        rw [hik, cc5Prev_next n hn k]
        exact hjk
      · have hik : i = k := cc5Col_eq_of_eq h.1
        have hjk : j = cc5Next n k := cc5Col_eq_of_eq h.2
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cc5Vertex_eq_of_eq h.1,
          cc5Vertex_eq_of_eq h.2, by rw [hik, ← hjk]⟩)))
      · exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq h.2) (by decide)
      · have hik : i = k := cc5Col_eq_of_eq h.1
        have hjk : j = cc5Next n k := cc5Col_eq_of_eq h.2
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨cc5Vertex_eq_of_eq h.1,
          cc5Vertex_eq_of_eq h.2, by rw [hik, ← hjk]⟩)))
      · exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq h.2) (by decide)
  · rintro (⟨hu, hv, hij⟩ | ⟨hu, hv, hj⟩ | ⟨hu, hv, hj⟩ | ⟨hu, hv, hj⟩ | ⟨hu, hv, hj⟩)
    · have ha : (⟨i, .B, u⟩ : CC5Vertex n) = ⟨i, .B, dTerminalVertex .w⟩ := by rw [hu]
      have hb : (⟨j, .A, v⟩ : CC5Vertex n) = ⟨i, .A, dTerminalVertex .w⟩ := by rw [hv, ← hij]
      exact Or.inr (Or.inl ⟨i, Or.inr ⟨hb, ha⟩⟩)
    · have hic : cc5Next n (cc5Prev n i) = i := cc5Next_prev n hn i
      have ha : (⟨i, .B, u⟩ : CC5Vertex n) = ⟨cc5Next n (cc5Prev n i), .B,
          dTerminalVertex .v⟩ := by rw [hic, hu]
      have hb : (⟨j, .A, v⟩ : CC5Vertex n) = ⟨cc5Prev n i, .A, dTerminalVertex .u⟩ := by
        rw [hv, hj]
      refine Or.inr (Or.inr ⟨cc5Prev n i, ?_⟩)
      refine Or.inr (Or.inl ⟨hb, ha⟩)
    · have hic : cc5Next n (cc5Prev n i) = i := cc5Next_prev n hn i
      have ha : (⟨i, .B, u⟩ : CC5Vertex n) = ⟨cc5Next n (cc5Prev n i), .B,
          dTerminalVertex .x⟩ := by rw [hic, hu]
      have hb : (⟨j, .A, v⟩ : CC5Vertex n) = ⟨cc5Prev n i, .A, dTerminalVertex .v⟩ := by
        rw [hv, hj]
      refine Or.inr (Or.inr ⟨cc5Prev n i, ?_⟩)
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, ha⟩)))
    · have ha : (⟨i, .B, u⟩ : CC5Vertex n) = ⟨i, .B, dTerminalVertex .y⟩ := by rw [hu]
      have hb : (⟨j, .A, v⟩ : CC5Vertex n) = ⟨cc5Next n i, .A, dTerminalVertex .x⟩ := by
        rw [hv, hj]
      refine Or.inr (Or.inr ⟨i, ?_⟩)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))))
    · have ha : (⟨i, .B, u⟩ : CC5Vertex n) = ⟨i, .B, dTerminalVertex .u⟩ := by rw [hu]
      have hb : (⟨j, .A, v⟩ : CC5Vertex n) = ⟨cc5Next n i, .A, dTerminalVertex .y⟩ := by
        rw [hv, hj]
      refine Or.inr (Or.inr ⟨i, ?_⟩)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))))))

/-- A cross-side neighbour of an `A`-terminal is the recorded external
neighbour `cc5ExtA n i t`. -/
lemma cc5LiftRel_symm (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) {a b : CC5Vertex n}
    (h : cc5LiftRel n a b) : cc5LiftRel n b a := by
  obtain ⟨i, sa, u⟩ := a
  obtain ⟨j, sb, v⟩ := b
  revert h
  cases sa <;> cases sb <;> intro h
  · obtain ⟨hij, hadj⟩ := (cc5LiftRel_sameSide n i j .A u v).mp h
    exact (cc5LiftRel_sameSide n j i .A v u).mpr ⟨hij.symm, hadj.symm⟩
  · rcases (cc5LiftRel_crossAB n hn i j u v).mp h with h1 | h2 | h3 | h4 | h5
    · obtain ⟨hu, hv, hij⟩ := h1
      refine (cc5LiftRel_crossBA n hn j i v u).mpr (Or.inl ⟨hv, hu, hij.symm⟩)
    · obtain ⟨hu, hv, hj⟩ := h2
      refine (cc5LiftRel_crossBA n hn j i v u).mpr (Or.inr (Or.inl ⟨hv, hu, ?_⟩))
      rw [hj, cc5Prev_next n hn i]
    · obtain ⟨hu, hv, hj⟩ := h3
      refine (cc5LiftRel_crossBA n hn j i v u).mpr (Or.inr (Or.inr (Or.inl ⟨hv, hu, ?_⟩)))
      rw [hj, cc5Prev_next n hn i]
    · obtain ⟨hu, hv, hj⟩ := h4
      refine (cc5LiftRel_crossBA n hn j i v u).mpr ?_
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hu, by rw [hj, cc5Next_prev n hn i]⟩)))
    · obtain ⟨hu, hv, hj⟩ := h5
      refine (cc5LiftRel_crossBA n hn j i v u).mpr ?_
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, hu, by rw [hj, cc5Next_prev n hn i]⟩)))
  · rcases (cc5LiftRel_crossBA n hn i j u v).mp h with h1 | h2 | h3 | h4 | h5
    · obtain ⟨hu, hv, hij⟩ := h1
      refine (cc5LiftRel_crossAB n hn j i v u).mpr (Or.inl ⟨hv, hu, hij.symm⟩)
    · obtain ⟨hu, hv, hj⟩ := h2
      refine (cc5LiftRel_crossAB n hn j i v u).mpr (Or.inr (Or.inl ⟨hv, hu, ?_⟩))
      rw [hj, cc5Next_prev n hn i]
    · obtain ⟨hu, hv, hj⟩ := h3
      refine (cc5LiftRel_crossAB n hn j i v u).mpr (Or.inr (Or.inr (Or.inl ⟨hv, hu, ?_⟩)))
      rw [hj, cc5Next_prev n hn i]
    · obtain ⟨hu, hv, hj⟩ := h4
      refine (cc5LiftRel_crossAB n hn j i v u).mpr ?_
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hu, by rw [hj, cc5Prev_next n hn i]⟩)))
    · obtain ⟨hu, hv, hj⟩ := h5
      refine (cc5LiftRel_crossAB n hn j i v u).mpr ?_
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, hu, by rw [hj, cc5Prev_next n hn i]⟩)))
  · obtain ⟨hij, hadj⟩ := (cc5LiftRel_sameSide n i j .B u v).mp h
    exact (cc5LiftRel_sameSide n j i .B v u).mpr ⟨hij.symm, hadj.symm⟩

lemma cc5Lift_ext_eq_A (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (i j : Fin (4 * n))
    (t : DTerminal) (v : DVertexCC5)
    (hrel : cc5LiftRel n ⟨i, .A, dTerminalVertex t⟩ ⟨j, .B, v⟩) :
    (⟨j, .B, v⟩ : CC5Vertex n) = cc5ExtA n i t := by
  fin_cases t
  · rcases (cc5LiftRel_crossAB n hn i j (dTerminalVertex .u) v).mp hrel with
      h | h | h | h | h
    · exact absurd h.1 (by decide)
    · show (⟨j, .B, v⟩ : CC5Vertex n) = ⟨cc5Next n i, .B, dTerminalVertex .v⟩
      rw [h.2.2, h.2.1]
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · rcases (cc5LiftRel_crossAB n hn i j (dTerminalVertex .v) v).mp hrel with
      h | h | h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · show (⟨j, .B, v⟩ : CC5Vertex n) = ⟨cc5Next n i, .B, dTerminalVertex .x⟩
      rw [h.2.2, h.2.1]
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · rcases (cc5LiftRel_crossAB n hn i j (dTerminalVertex .w) v).mp hrel with
      h | h | h | h | h
    · show (⟨j, .B, v⟩ : CC5Vertex n) = ⟨i, .B, dTerminalVertex .w⟩
      rw [h.2.1, ← h.2.2]
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · rcases (cc5LiftRel_crossAB n hn i j (dTerminalVertex .x) v).mp hrel with
      h | h | h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · show (⟨j, .B, v⟩ : CC5Vertex n) = ⟨cc5Prev n i, .B, dTerminalVertex .y⟩
      rw [h.2.2, h.2.1]
    · exact absurd h.1 (by decide)
  · rcases (cc5LiftRel_crossAB n hn i j (dTerminalVertex .y) v).mp hrel with
      h | h | h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · show (⟨j, .B, v⟩ : CC5Vertex n) = ⟨cc5Prev n i, .B, dTerminalVertex .u⟩
      rw [h.2.2, h.2.1]

/-- The recorded external neighbour `cc5ExtA n i t` relates to the
`A`-terminal `dTerminalVertex t`. -/
lemma cc5Lift_rel_of_ext_A (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (i j : Fin (4 * n))
    (t : DTerminal) (v : DVertexCC5)
    (hext : (⟨j, .B, v⟩ : CC5Vertex n) = cc5ExtA n i t) :
    cc5LiftRel n ⟨i, .A, dTerminalVertex t⟩ ⟨j, .B, v⟩ := by
  fin_cases t
  all_goals simp only [cc5ExtA, Prod.mk.injEq] at hext
  · have hrow : dTerminalVertex DTerminal.u = dTerminalVertex DTerminal.u ∧
        v = dTerminalVertex DTerminal.v ∧ j = cc5Next n i :=
      ⟨rfl, hext.2.2, hext.1⟩
    exact (cc5LiftRel_crossAB n hn i j (dTerminalVertex .u) v).mpr
      (Or.inr (Or.inl hrow))
  · have hrow : dTerminalVertex DTerminal.v = dTerminalVertex DTerminal.v ∧
        v = dTerminalVertex DTerminal.x ∧ j = cc5Next n i :=
      ⟨rfl, hext.2.2, hext.1⟩
    exact (cc5LiftRel_crossAB n hn i j (dTerminalVertex .v) v).mpr
      (Or.inr (Or.inr (Or.inl hrow)))
  · have hrow : dTerminalVertex DTerminal.w = dTerminalVertex DTerminal.w ∧
        v = dTerminalVertex DTerminal.w ∧ i = j :=
      ⟨rfl, hext.2.2, hext.1.symm⟩
    exact (cc5LiftRel_crossAB n hn i j (dTerminalVertex .w) v).mpr (Or.inl hrow)
  · have hrow : dTerminalVertex DTerminal.x = dTerminalVertex DTerminal.x ∧
        v = dTerminalVertex DTerminal.y ∧ j = cc5Prev n i :=
      ⟨rfl, hext.2.2, hext.1⟩
    exact (cc5LiftRel_crossAB n hn i j (dTerminalVertex .x) v).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl hrow))))
  · have hrow : dTerminalVertex DTerminal.y = dTerminalVertex DTerminal.y ∧
        v = dTerminalVertex DTerminal.u ∧ j = cc5Prev n i :=
      ⟨rfl, hext.2.2, hext.1⟩
    exact (cc5LiftRel_crossAB n hn i j (dTerminalVertex .y) v).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr hrow))))
/-- The recorded external neighbour `cc5ExtA n i t` is adjacent to the
`A`-terminal `dTerminalVertex t`. -/
lemma cc5Lift_adj_of_ext_A (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (i j : Fin (4 * n))
  (t : DTerminal) (v : DVertexCC5)
  (hext : (⟨j, .B, v⟩ : CC5Vertex n) = cc5ExtA n i t) :
  (SimpleGraph.fromRel (cc5LiftRel n)).Adj ⟨i, .A, dTerminalVertex t⟩ ⟨j, .B, v⟩ := by
  rw [SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ?_⟩
  · intro hcon
    exact absurd (show CC5Side.A = CC5Side.B from cc5Side_eq_of_eq hcon) (by decide)
  · exact cc5Lift_rel_of_ext_A n hn i j t v hext

lemma cc5Lift_adj_extA (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (i : Fin (4 * n)) (t : DTerminal) :
    (cc5Lift n).Adj (cc5PoleEmbedding n i .A (dTerminalVertex t)) (cc5ExtA n i t) := by
  have hpos : 0 < 4 * n := by omega
  dsimp only [cc5Lift]
  rw [dite_eq_left hpos]
  fin_cases t
  all_goals exact cc5Lift_adj_of_ext_A n hn i _ _ _ rfl

lemma cc5ExtA_not_mem_shore (n : Nat) [NeZero (4 * n)]
    (i : Fin (4 * n)) (t : DTerminal) :
    cc5ExtA n i t ∉ cc5PoleShore n i .A := by
  simp only [cc5PoleShore, Finset.mem_map, Finset.mem_univ, true_and]
  rintro ⟨u, heq⟩
  have hs0 := cc5Side_eq_of_eq heq
  change CC5Side.A = (cc5ExtA n i t).2.1 at hs0
  have hext : (cc5ExtA n i t).2.1 = CC5Side.B := by cases t <;> rfl
  exact absurd (hs0.trans hext) (by decide)

/-- A cross-side neighbour of a `B`-terminal is the recorded external
neighbour `cc5ExtB n i t`. -/
lemma cc5Lift_ext_eq_B (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (i j : Fin (4 * n))
    (t : DTerminal) (v : DVertexCC5)
    (hrel : cc5LiftRel n ⟨i, .B, dTerminalVertex t⟩ ⟨j, .A, v⟩) :
    (⟨j, .A, v⟩ : CC5Vertex n) = cc5ExtB n i t := by
  fin_cases t
  · rcases (cc5LiftRel_crossBA n hn i j (dTerminalVertex .u) v).mp hrel with
      h | h | h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · show (⟨j, .A, v⟩ : CC5Vertex n) = ⟨cc5Next n i, .A, dTerminalVertex .y⟩
      rw [h.2.2, h.2.1]
  · rcases (cc5LiftRel_crossBA n hn i j (dTerminalVertex .v) v).mp hrel with
      h | h | h | h | h
    · exact absurd h.1 (by decide)
    · show (⟨j, .A, v⟩ : CC5Vertex n) = ⟨cc5Prev n i, .A, dTerminalVertex .u⟩
      rw [h.2.2, h.2.1]
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · rcases (cc5LiftRel_crossBA n hn i j (dTerminalVertex .w) v).mp hrel with
      h | h | h | h | h
    · show (⟨j, .A, v⟩ : CC5Vertex n) = ⟨i, .A, dTerminalVertex .w⟩
      rw [h.2.1, ← h.2.2]
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · rcases (cc5LiftRel_crossBA n hn i j (dTerminalVertex .x) v).mp hrel with
      h | h | h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · show (⟨j, .A, v⟩ : CC5Vertex n) = ⟨cc5Prev n i, .A, dTerminalVertex .v⟩
      rw [h.2.2, h.2.1]
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · rcases (cc5LiftRel_crossBA n hn i j (dTerminalVertex .y) v).mp hrel with
      h | h | h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · show (⟨j, .A, v⟩ : CC5Vertex n) = ⟨cc5Next n i, .A, dTerminalVertex .x⟩
      rw [h.2.2, h.2.1]
    · exact absurd h.1 (by decide)

/-- The recorded external neighbour `cc5ExtB n i t` relates to the
`B`-terminal `dTerminalVertex t`. -/
lemma cc5Lift_rel_of_ext_B (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (i j : Fin (4 * n))
    (t : DTerminal) (v : DVertexCC5)
    (hext : (⟨j, .A, v⟩ : CC5Vertex n) = cc5ExtB n i t) :
    cc5LiftRel n ⟨i, .B, dTerminalVertex t⟩ ⟨j, .A, v⟩ := by
  fin_cases t
  all_goals simp only [cc5ExtB, Prod.mk.injEq] at hext
  · have hrow : dTerminalVertex DTerminal.u = dTerminalVertex DTerminal.u ∧
        v = dTerminalVertex DTerminal.y ∧ j = cc5Next n i :=
      ⟨rfl, hext.2.2, hext.1⟩
    exact (cc5LiftRel_crossBA n hn i j (dTerminalVertex .u) v).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr hrow))))
  · have hrow : dTerminalVertex DTerminal.v = dTerminalVertex DTerminal.v ∧
        v = dTerminalVertex DTerminal.u ∧ j = cc5Prev n i :=
      ⟨rfl, hext.2.2, hext.1⟩
    exact (cc5LiftRel_crossBA n hn i j (dTerminalVertex .v) v).mpr
      (Or.inr (Or.inl hrow))
  · have hrow : dTerminalVertex DTerminal.w = dTerminalVertex DTerminal.w ∧
        v = dTerminalVertex DTerminal.w ∧ i = j :=
      ⟨rfl, hext.2.2, hext.1.symm⟩
    exact (cc5LiftRel_crossBA n hn i j (dTerminalVertex .w) v).mpr (Or.inl hrow)
  · have hrow : dTerminalVertex DTerminal.x = dTerminalVertex DTerminal.x ∧
        v = dTerminalVertex DTerminal.v ∧ j = cc5Prev n i :=
      ⟨rfl, hext.2.2, hext.1⟩
    exact (cc5LiftRel_crossBA n hn i j (dTerminalVertex .x) v).mpr
      (Or.inr (Or.inr (Or.inl hrow)))
  · have hrow : dTerminalVertex DTerminal.y = dTerminalVertex DTerminal.y ∧
        v = dTerminalVertex DTerminal.x ∧ j = cc5Next n i :=
      ⟨rfl, hext.2.2, hext.1⟩
    exact (cc5LiftRel_crossBA n hn i j (dTerminalVertex .y) v).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl hrow))))
/-- The recorded external neighbour `cc5ExtB n i t` is adjacent to the
`B`-terminal `dTerminalVertex t`. -/
lemma cc5Lift_adj_of_ext_B (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (i j : Fin (4 * n))
  (t : DTerminal) (v : DVertexCC5)
  (hext : (⟨j, .A, v⟩ : CC5Vertex n) = cc5ExtB n i t) :
  (SimpleGraph.fromRel (cc5LiftRel n)).Adj ⟨i, .B, dTerminalVertex t⟩ ⟨j, .A, v⟩ := by
  rw [SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ?_⟩
  · intro hcon
    exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq hcon) (by decide)
  · exact cc5Lift_rel_of_ext_B n hn i j t v hext

lemma cc5Lift_extA_notMem (n : Nat) [NeZero (4 * n)] (i : Fin (4 * n)) (t : DTerminal) :
    cc5ExtA n i t ∉ (dGraph.neighborFinset (dTerminalVertex t)).image
      (fun u' : DVertexCC5 => (⟨i, .A, u'⟩ : CC5Vertex n)) := by
  rw [Finset.mem_image]
  rintro ⟨u', -, heq⟩
  fin_cases t
  all_goals
    exact absurd (show CC5Side.A = CC5Side.B from cc5Side_eq_of_eq heq) (by decide)

lemma cc5Lift_extB_notMem (n : Nat) [NeZero (4 * n)] (i : Fin (4 * n)) (t : DTerminal) :
    cc5ExtB n i t ∉ (dGraph.neighborFinset (dTerminalVertex t)).image
      (fun u' : DVertexCC5 => (⟨i, .B, u'⟩ : CC5Vertex n)) := by
  rw [Finset.mem_image]
  rintro ⟨u', -, heq⟩
  fin_cases t
  all_goals
    exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq heq) (by decide)

/-- Neighbour finset of a terminal vertex in an `A` copy: the two internal
five-pole neighbours plus the one external edge. -/
lemma cc5Lift_neighborFinset_terminal_A (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (i : Fin (4 * n)) (t : DTerminal)
    [DecidableRel (SimpleGraph.fromRel (cc5LiftRel n)).Adj] :
    (SimpleGraph.fromRel (cc5LiftRel n)).neighborFinset ⟨i, .A, dTerminalVertex t⟩ =
      (dGraph.neighborFinset (dTerminalVertex t)).image
        (fun u' : DVertexCC5 => (⟨i, .A, u'⟩ : CC5Vertex n)) ∪ {cc5ExtA n i t} := by
  ext w
  obtain ⟨j, s', v⟩ := w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.fromRel_adj, Finset.mem_image,
    Finset.mem_union, Finset.mem_singleton]
  cases s' with
  | A =>
    constructor
    · rintro ⟨-, hrel | hrel⟩
      · obtain ⟨hij, hadj⟩ := (cc5LiftRel_sameSide n i j .A (dTerminalVertex t) v).mp hrel
        exact Or.inl ⟨v, hadj, by rw [hij]⟩
      · obtain ⟨hji, hadj⟩ := (cc5LiftRel_sameSide n j i .A v (dTerminalVertex t)).mp hrel
        exact Or.inl ⟨v, hadj.symm, by rw [← hji]⟩
    · rintro (⟨u', hu', heq⟩ | hext)
      · have huv : u' = v := cc5Vertex_eq_of_eq heq
        rw [huv] at heq hu'
        have hij : i = j := by simpa using cc5Col_eq_of_eq heq
        have hne : (⟨i, .A, dTerminalVertex t⟩ : CC5Vertex n) ≠ ⟨j, .A, v⟩ := by
          intro hcon
          have htv : dTerminalVertex t = v := by
            simpa using cc5Vertex_eq_of_eq (hcon.trans heq.symm)
          exact hu'.ne htv
        exact ⟨hne, Or.inl ((cc5LiftRel_sameSide n i j .A (dTerminalVertex t) v).mpr
          ⟨hij, hu'⟩)⟩
      · exfalso
        fin_cases t
        all_goals
          exact absurd (show CC5Side.A = CC5Side.B from cc5Side_eq_of_eq hext) (by decide)
  | B =>
    constructor
    · rintro ⟨-, hrel | hrel⟩
      · exact Or.inr (cc5Lift_ext_eq_A n hn i j t v hrel)
      · exact Or.inr (cc5Lift_ext_eq_A n hn i j t v (cc5LiftRel_symm n hn hrel))
    · rintro (⟨u', -, heq⟩ | hext)
      · exact absurd (show CC5Side.A = CC5Side.B from cc5Side_eq_of_eq heq) (by decide)
      · refine ⟨?_, ?_⟩
        · intro hcon
          exact absurd (show CC5Side.A = CC5Side.B from cc5Side_eq_of_eq hcon) (by decide)
        · exact Or.inl (cc5Lift_rel_of_ext_A n hn i j t v hext)

/-- Neighbour finset of a terminal vertex in a `B` copy. -/
lemma cc5Lift_neighborFinset_terminal_B (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (i : Fin (4 * n)) (t : DTerminal)
    [DecidableRel (SimpleGraph.fromRel (cc5LiftRel n)).Adj] :
    (SimpleGraph.fromRel (cc5LiftRel n)).neighborFinset ⟨i, .B, dTerminalVertex t⟩ =
      (dGraph.neighborFinset (dTerminalVertex t)).image
        (fun u' : DVertexCC5 => (⟨i, .B, u'⟩ : CC5Vertex n)) ∪ {cc5ExtB n i t} := by
  ext w
  obtain ⟨j, s', v⟩ := w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.fromRel_adj, Finset.mem_image,
    Finset.mem_union, Finset.mem_singleton]
  cases s' with
  | B =>
    constructor
    · rintro ⟨-, hrel | hrel⟩
      · obtain ⟨hij, hadj⟩ := (cc5LiftRel_sameSide n i j .B (dTerminalVertex t) v).mp hrel
        exact Or.inl ⟨v, hadj, by rw [hij]⟩
      · obtain ⟨hji, hadj⟩ := (cc5LiftRel_sameSide n j i .B v (dTerminalVertex t)).mp hrel
        exact Or.inl ⟨v, hadj.symm, by rw [← hji]⟩
    · rintro (⟨u', hu', heq⟩ | hext)
      · have huv : u' = v := cc5Vertex_eq_of_eq heq
        rw [huv] at heq hu'
        have hij : i = j := by simpa using cc5Col_eq_of_eq heq
        have hne : (⟨i, .B, dTerminalVertex t⟩ : CC5Vertex n) ≠ ⟨j, .B, v⟩ := by
          intro hcon
          have htv : dTerminalVertex t = v := by
            simpa using cc5Vertex_eq_of_eq (hcon.trans heq.symm)
          exact hu'.ne htv
        exact ⟨hne, Or.inl ((cc5LiftRel_sameSide n i j .B (dTerminalVertex t) v).mpr
          ⟨hij, hu'⟩)⟩
      · exfalso
        fin_cases t
        all_goals
          exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq hext) (by decide)
  | A =>
    constructor
    · rintro ⟨-, hrel | hrel⟩
      · exact Or.inr (cc5Lift_ext_eq_B n hn i j t v hrel)
      · exact Or.inr (cc5Lift_ext_eq_B n hn i j t v (cc5LiftRel_symm n hn hrel))
    · rintro (⟨u', -, heq⟩ | hext)
      · exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq heq) (by decide)
      · refine ⟨?_, ?_⟩
        · intro hcon
          exact absurd (show CC5Side.B = CC5Side.A from cc5Side_eq_of_eq hcon) (by decide)
        · exact Or.inl (cc5Lift_rel_of_ext_B n hn i j t v hext)

/-- A nonterminal vertex has only its internal five-pole neighbours. -/
lemma cc5Lift_neighborFinset_nonterminal (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (i : Fin (4 * n)) (s : CC5Side) (u : DVertexCC5) (hu : ∀ t, u ≠ dTerminalVertex t)
    [DecidableRel (SimpleGraph.fromRel (cc5LiftRel n)).Adj] :
    (SimpleGraph.fromRel (cc5LiftRel n)).neighborFinset ⟨i, s, u⟩ =
      (dGraph.neighborFinset u).image (fun u' : DVertexCC5 => (⟨i, s, u'⟩ : CC5Vertex n)) := by
  ext w
  obtain ⟨j, s', v⟩ := w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.fromRel_adj, Finset.mem_image]
  have go : ∀ hrel : cc5LiftRel n ⟨i, s, u⟩ ⟨j, s', v⟩,
      ∃ u' : DVertexCC5, dGraph.Adj u u' ∧ (⟨i, s, u'⟩ : CC5Vertex n) = ⟨j, s', v⟩ := by
    intro hrel
    cases s' with
    | A =>
      cases s with
      | A =>
        obtain ⟨hij, hadj⟩ := (cc5LiftRel_sameSide n i j .A u v).mp hrel
        exact ⟨v, hadj, by rw [hij]⟩
      | B =>
        rcases (cc5LiftRel_crossBA n hn i j u v).mp hrel with h | h | h | h | h
        · exact absurd h.1 (hu .w)
        · exact absurd h.1 (hu .v)
        · exact absurd h.1 (hu .x)
        · exact absurd h.1 (hu .y)
        · exact absurd h.1 (hu .u)
    | B =>
      cases s with
      | A =>
        rcases (cc5LiftRel_crossAB n hn i j u v).mp hrel with h | h | h | h | h
        · exact absurd h.1 (hu .w)
        · exact absurd h.1 (hu .u)
        · exact absurd h.1 (hu .v)
        · exact absurd h.1 (hu .x)
        · exact absurd h.1 (hu .y)
      | B =>
        obtain ⟨hij, hadj⟩ := (cc5LiftRel_sameSide n i j .B u v).mp hrel
        exact ⟨v, hadj, by rw [hij]⟩
  constructor
  · rintro ⟨-, hrel | hrel⟩
    · exact go hrel
    · exact go (cc5LiftRel_symm n hn hrel)
  · rintro ⟨u', hu', heq⟩
    have hss : s = s' := cc5Side_eq_of_eq heq
    subst hss
    have huv : u' = v := cc5Vertex_eq_of_eq heq
    rw [huv] at heq hu'
    have hij : i = j := by simpa using cc5Col_eq_of_eq heq
    have hne : (⟨i, s, u⟩ : CC5Vertex n) ≠ ⟨j, s, v⟩ := by
      intro hcon
      have huu : u = v := by simpa using cc5Vertex_eq_of_eq (hcon.trans heq.symm)
      exact hu'.ne huu
    exact ⟨hne, Or.inl ((cc5LiftRel_sameSide n i j s u v).mpr ⟨hij, hu'⟩)⟩

theorem cc5Lift_incident_edges (n : Nat) (hn : 2 <= n) (z : CC5Vertex n) :
    (SimpleGraph.incident (cc5Lift n) z).card = 3 := by
  have hpos : 0 < 4 * n := by omega
  have : NeZero (4 * n) := ⟨Nat.ne_of_gt hpos⟩
  have heq : cc5Lift n = SimpleGraph.fromRel (cc5LiftRel n) := by
    dsimp [cc5Lift]
    rw [dite_eq_left hpos]
  let : DecidableRel (SimpleGraph.fromRel (cc5LiftRel n)).Adj := Classical.decRel _
  have hedgeSet : (cc5Lift n).edgeSet = (SimpleGraph.fromRel (cc5LiftRel n)).edgeSet :=
    congrArg SimpleGraph.edgeSet heq
  have hinc : SimpleGraph.incident (cc5Lift n) z = SimpleGraph.incident (SimpleGraph.fromRel (cc5LiftRel n)) z := by
    ext e
    simp only [SimpleGraph.incident, mem_filter, mem_edgeFinset, hedgeSet]
  obtain ⟨i, side, u⟩ := z
  rw [hinc, incident_card_eq_neighborFinset]
  by_cases hterm : ∃ t, u = dTerminalVertex t
  · obtain ⟨t, rfl⟩ := hterm
    cases side with
    | A =>
      have hdisj : Disjoint
          ((dGraph.neighborFinset (dTerminalVertex t)).image
            (fun u' : DVertexCC5 => (⟨i, .A, u'⟩ : CC5Vertex n)))
          {cc5ExtA n i t} :=
        Finset.disjoint_singleton_right.mpr (cc5Lift_extA_notMem n i t)
      rw [cc5Lift_neighborFinset_terminal_A n hn i t, Finset.card_union_of_disjoint hdisj,
        Finset.card_singleton, Finset.card_image_of_injective _ (cc5Emb_injective n i .A),
        ← incident_card_eq_neighborFinset, dGraph_terminal_degree t]
    | B =>
      have hdisj : Disjoint
          ((dGraph.neighborFinset (dTerminalVertex t)).image
            (fun u' : DVertexCC5 => (⟨i, .B, u'⟩ : CC5Vertex n)))
          {cc5ExtB n i t} :=
        Finset.disjoint_singleton_right.mpr (cc5Lift_extB_notMem n i t)
      rw [cc5Lift_neighborFinset_terminal_B n hn i t, Finset.card_union_of_disjoint hdisj,
        Finset.card_singleton, Finset.card_image_of_injective _ (cc5Emb_injective n i .B),
        ← incident_card_eq_neighborFinset, dGraph_terminal_degree t]
  · rw [cc5Lift_neighborFinset_nonterminal n hn i side u
      (fun t heq => hterm ⟨t, heq⟩),
    Finset.card_image_of_injective _ (cc5Emb_injective n i side),
    ← incident_card_eq_neighborFinset]
    exact dGraph_nonterminal_degree u (fun t heq => hterm ⟨t, heq⟩)

theorem cc5Lift_cubic (n : Nat) (hn : 2 <= n) : IsCubic (cc5Lift n) := by
  intro z
  exact cc5Lift_incident_edges n hn z

theorem cc5Lift_edgeFinset_eq_partition (n : Nat) (hn : 2 <= n) :
    (cc5Lift n).edgeFinset.card = 2 * (4 * n) * 35 + (4 * n) + 4 * (4 * n) := by
  have hc := cc5Lift_cubic n hn
  have h_count := cubic_edge_count (cc5Lift n) hc
  have h_vcard := cc5Vertex_card n
  have h2 : 2 * (cc5Lift n).edgeFinset.card = 2 * (2 * (4 * n) * 35 + (4 * n) + 4 * (4 * n)) := by
    calc
      2 * (cc5Lift n).edgeFinset.card = 3 * Fintype.card (CC5Vertex n) := h_count
      _ = 3 * (200 * n) := by rw [h_vcard]
      _ = 2 * (2 * (4 * n) * 35 + (4 * n) + 4 * (4 * n)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide) h2

theorem cc5Lift_edge_card (n : Nat) (hn : 2 <= n) :
    (cc5Lift n).edgeFinset.card = 300 * n := by
  rw [cc5Lift_edgeFinset_eq_partition n hn]
  ring

lemma cc5Lift_adj_same_col (n : Nat) (hn : 2 ≤ n) (a b : CC5Vertex n)
    (hadj : (cc5Lift n).Adj a b) (hcol : a.1 = b.1) :
    cc5ColGraph.Adj a.2 b.2 := by
  have hpos : 0 < 4 * n := by omega
  have : NeZero (4 * n) := ⟨by omega⟩
  dsimp [cc5Lift] at hadj
  rw [dite_eq_left hpos] at hadj
  have hne := hadj.1
  have hrel := hadj.2
  have hnext : ∀ i : Fin (4 * n), cc5Next n i ≠ i := by
    intro i hi
    have hv := congrArg Fin.val hi
    dsimp [cc5Next] at hv
    by_cases hlast : i.val + 1 = 4 * n
    · rw [hlast, Nat.mod_self] at hv
      omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < 4 * n)] at hv
      omega
  have hprev : ∀ i : Fin (4 * n), cc5Prev n i ≠ i := by
    intro i hi
    have h := cc5Next_prev n hn i
    rw [hi] at h
    exact hnext i h
  refine ⟨(by
    intro heq
    have h' : a = b := by
      ext
      · exact congrArg Fin.val hcol
      · exact congrArg Prod.fst heq
      · exact congrArg Fin.val (congrArg Prod.snd heq)
    exact hne h'), ?_⟩
  · have hdirect : ∀ {a b : CC5Vertex n}, a.1 = b.1 → cc5LiftRel n a b →
        cc5ColGraphRel a.2 b.2 := by
      intro a b habcol hrel
      rcases a with ⟨ai, as, au⟩
      rcases b with ⟨bi, bs, bu⟩
      dsimp at habcol ⊢
      cases as <;> cases bs
      · have hh := (cc5LiftRel_sameSide n ai bi .A au bu).mp hrel
        exact Or.inl ⟨rfl, hh.2⟩
      · have hh := (cc5LiftRel_crossAB n hn ai bi au bu).mp hrel
        rcases hh with h | h | h | h | h
        · exact Or.inr (Or.inl ⟨rfl, rfl, h.1, h.2.1⟩)
        · exact (hnext ai (h.2.2.symm.trans habcol.symm)).elim
        · exact (hnext ai (h.2.2.symm.trans habcol.symm)).elim
        · exact (hprev ai (h.2.2.symm.trans habcol.symm)).elim
        · exact (hprev ai (h.2.2.symm.trans habcol.symm)).elim
      · have hh := (cc5LiftRel_crossBA n hn ai bi au bu).mp hrel
        rcases hh with h | h | h | h | h
        · exact Or.inr (Or.inr ⟨rfl, rfl, h.1, h.2.1⟩)
        · exact (hprev ai (h.2.2.symm.trans habcol.symm)).elim
        · exact (hprev ai (h.2.2.symm.trans habcol.symm)).elim
        · exact (hnext ai (h.2.2.symm.trans habcol.symm)).elim
        · exact (hnext ai (h.2.2.symm.trans habcol.symm)).elim
      · have hh := (cc5LiftRel_sameSide n ai bi .B au bu).mp hrel
        exact Or.inl ⟨rfl, hh.2⟩
    rcases hrel with hrel | hrel
    · exact Or.inl (hdirect hcol hrel)
    · exact Or.inr (hdirect hcol.symm hrel)

/-- A cycle supported in one CC5 column is controlled by the two local
`D`-pole girth bounds and the five joining edges between its A and B sides. -/
theorem cc5LiftCycle_length_local
    (n : Nat) (hn : 2 <= n) (v : CC5Vertex n)
    (p : (cc5Lift n).Walk v v) (hp : p.IsCycle)
    (hlocal : (walkVisitedBlocks (fun z : CC5Vertex n => z.1) p).card <= 1) :
    5 <= p.length := by
  have : NeZero (4 * n) := ⟨by omega⟩
  by_contra! hlt
  have hBpos : 0 < (walkVisitedBlocks (fun z : CC5Vertex n => z.1) p).card := by
    apply Finset.card_pos.mpr
    refine ⟨v.1, ?_⟩
    simp only [walkVisitedBlocks, Finset.mem_image]
    exact ⟨v, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p), rfl⟩
  have hBcard : (walkVisitedBlocks (fun z : CC5Vertex n => z.1) p).card = 1 := by
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hBcard
  have hBsub : walkVisitedBlocks (fun z : CC5Vertex n => z.1) p = {v.1} := by
    have hv : v.1 ∈ walkVisitedBlocks (fun z : CC5Vertex n => z.1) p := by
      simp only [walkVisitedBlocks, Finset.mem_image]
      exact ⟨v, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p), rfl⟩
    rw [hc] at hv ⊢
    simp only [Finset.mem_singleton] at hv
    subst hv
    rfl
  have hcol : ∀ w ∈ p.support, (w : CC5Vertex n).1 = v.1 := by
    intro w hw
    have hw' : w.1 ∈ walkVisitedBlocks (fun z : CC5Vertex n => z.1) p := by
      simp only [walkVisitedBlocks, Finset.mem_image]
      exact ⟨w, List.mem_toFinset.mpr hw, rfl⟩
    simpa [hBsub] using hw'
  have hint : ∀ ⦃a b : CC5Vertex n⦄,
      (cc5Lift n).Adj a b → a ∈ p.support → b ∈ p.support →
      cc5ColGraph.Adj a.2 b.2 := by
    intro a b hab hasp hbsp
    exact cc5Lift_adj_same_col n hn a b hab
      ((hcol a hasp).trans (hcol b hbsp).symm)
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ x _ h1 p1 =>
    cases p1 with
    | nil =>
        exact (cc5Lift n).loopless.irrefl _ h1
    | @cons _ y _ h2 p2 =>
      cases p2 with
      | nil =>
          have hnod := hp.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
            List.nodup_cons, List.mem_cons, List.not_mem_nil,
            Sym2.eq_swap] at hnod
          exact hnod.1 (Or.inl trivial)
      | @cons _ z _ h3 p3 =>
        cases p3 with
        | nil =>
            have hsup : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).support = [v, x, y, v] := by
              simp [SimpleGraph.Walk.support_cons]
            have hnod : (x :: y :: [v]).Nodup := hp.support_nodup
            have hxs : x ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).support := by
              rw [hsup]; simp
            have hys : y ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).support := by
              rw [hsup]; simp
            have hvs : v ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).support := by
              rw [hsup]; simp
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
              not_or] at hnod
            have hadj1 : cc5ColGraph.Adj v.2 x.2 := hint h1 hvs hxs
            have hadj2 : cc5ColGraph.Adj x.2 y.2 := hint h2 hxs hys
            have hadj3 : cc5ColGraph.Adj y.2 v.2 := hint h3 hys hvs
            exact cc5ColGraph_no_triangle v.2 x.2 y.2 ⟨hadj1, hadj2, hadj3⟩
        | @cons _ w _ h4 p4 =>
          cases p4 with
          | nil =>
              have hsup : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                  (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                    SimpleGraph.Walk.nil)))).support = [v, x, y, z, v] := by
                simp [SimpleGraph.Walk.support_cons]
              have hnod : (x :: y :: z :: [v]).Nodup := hp.support_nodup
              have hxs : x ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                  (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                    SimpleGraph.Walk.nil)))).support := by
                rw [hsup]; simp
              have hys : y ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                  (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                    SimpleGraph.Walk.nil)))).support := by
                rw [hsup]; simp
              have hzs : z ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                  (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                    SimpleGraph.Walk.nil)))).support := by
                rw [hsup]; simp
              have hvs : v ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                  (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                    SimpleGraph.Walk.nil)))).support := by
                rw [hsup]; simp
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
                not_or] at hnod
              have hxz : x.2 ≠ z.2 := by
                intro heq
                have : x = z := by
                  ext
                  · rw [hcol x hxs, hcol z hzs]
                  · exact congrArg Prod.fst heq
                  · exact congrArg Fin.val (congrArg Prod.snd heq)
                exact hnod.1.2.1 this
              have hyv : y.2 ≠ v.2 := by
                intro heq
                have : y = v := by
                  ext
                  · rw [hcol y hys, hcol v hvs]
                  · exact congrArg Prod.fst heq
                  · exact congrArg Fin.val (congrArg Prod.snd heq)
                exact hnod.2.1.2.1 this
              have hadj1 : cc5ColGraph.Adj v.2 x.2 := hint h1 hvs hxs
              have hadj2 : cc5ColGraph.Adj x.2 y.2 := hint h2 hxs hys
              have hadj3 : cc5ColGraph.Adj y.2 z.2 := hint h3 hys hzs
              have hadj4 : cc5ColGraph.Adj z.2 v.2 := hint h4 hzs hvs
              exact cc5ColGraph_no_four_cycle v.2 x.2 y.2 z.2 hyv.symm hxz
                ⟨hadj1, hadj2, hadj3, hadj4⟩
          | cons _ _ =>
              simp only [SimpleGraph.Walk.length_cons] at hlt
              omega


/-- Offset vertex in local patch: column index in Fin 5, side in CC5Side, vertex in DVertexCC5. -/
abbrev CC5PatchVertex := Fin 5 × CC5Side × DVertexCC5

def dAdjB (u v : DVertexCC5) : Bool :=
  s(u, v) ∈ dInternalEdges

def cc5PatchAdjB (a b : CC5PatchVertex) : Bool :=
  (a.1 == b.1 && a.2.1 == b.2.1 && dAdjB a.2.2 b.2.2) ||
  (a.1 == b.1 && a.2.1 != b.2.1 && a.2.2 == dTerminalVertex .w && b.2.2 == dTerminalVertex .w) ||
  (a.1.val + 1 == b.1.val &&
    ((a.2.1 == .A && b.2.1 == .B && a.2.2 == dTerminalVertex .u && b.2.2 == dTerminalVertex .v) ||
     (a.2.1 == .A && b.2.1 == .B && a.2.2 == dTerminalVertex .v && b.2.2 == dTerminalVertex .x) ||
     (a.2.1 == .B && b.2.1 == .A && a.2.2 == dTerminalVertex .y && b.2.2 == dTerminalVertex .x) ||
     (a.2.1 == .B && b.2.1 == .A && a.2.2 == dTerminalVertex .u && b.2.2 == dTerminalVertex .y))) ||
  (b.1.val + 1 == a.1.val &&
    ((b.2.1 == .A && a.2.1 == .B && b.2.2 == dTerminalVertex .u && a.2.2 == dTerminalVertex .v) ||
     (b.2.1 == .A && a.2.1 == .B && b.2.2 == dTerminalVertex .v && a.2.2 == dTerminalVertex .x) ||
     (b.2.1 == .B && a.2.1 == .A && b.2.2 == dTerminalVertex .y && a.2.2 == dTerminalVertex .x) ||
     (b.2.1 == .B && a.2.1 == .A && b.2.2 == dTerminalVertex .u && a.2.2 == dTerminalVertex .y)))

def allPatchVertices : List CC5PatchVertex :=
  (List.finRange 5).flatMap fun c =>
    [CC5Side.A, CC5Side.B].flatMap fun s =>
      (List.finRange 25).map fun v => (c, s, v)

lemma mem_allPatchVertices (v : CC5PatchVertex) : v ∈ allPatchVertices := by
  rcases v with ⟨c, s, u⟩
  simp [allPatchVertices, List.mem_flatMap, List.mem_map, List.mem_finRange]
  cases s <;> simp

def cc5PatchNeighbors (u : CC5PatchVertex) : List CC5PatchVertex :=
  allPatchVertices.filter fun v => cc5PatchAdjB u v

def cc5Patch_no_walk3_check : Bool :=
  allPatchVertices.all fun a =>
    (cc5PatchNeighbors a).all fun b =>
      (cc5PatchNeighbors b).all fun c =>
        !(cc5PatchAdjB c a)

def cc5Patch_no_walk4_check : Bool :=
  allPatchVertices.all fun a =>
    (cc5PatchNeighbors a).all fun b =>
      ((cc5PatchNeighbors b).filter fun x => x != a).all fun c =>
        ((cc5PatchNeighbors c).filter fun x => x != b).all fun d =>
          !(d != a && cc5PatchAdjB d a)

def cc5ColOfRel (n : Nat) [NeZero (4 * n)] (c0 : Fin (4 * n)) : Fin 5 → Fin (4 * n)
  | 0 => cc5Prev n (cc5Prev n c0)
  | 1 => cc5Prev n c0
  | 2 => c0
  | 3 => cc5Next n c0
  | 4 => cc5Next n (cc5Next n c0)

lemma cc5ColOfRel_next (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c0 : Fin (4 * n)) (k : Fin 4) :
    cc5Next n (cc5ColOfRel n c0 ⟨k.val, by omega⟩) =
      cc5ColOfRel n c0 ⟨k.val + 1, by omega⟩ := by
  fin_cases k
  · dsimp [cc5ColOfRel]
    exact cc5Next_prev n hn (cc5Prev n c0)
  · dsimp [cc5ColOfRel]
    exact cc5Next_prev n hn c0
  · rfl
  · rfl

lemma cc5ColOfRel_prev (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c0 : Fin (4 * n)) (k : Fin 4) :
    cc5Prev n (cc5ColOfRel n c0 ⟨k.val + 1, by omega⟩) =
      cc5ColOfRel n c0 ⟨k.val, by omega⟩ := by
  fin_cases k
  · rfl
  · rfl
  · dsimp [cc5ColOfRel]
    exact cc5Prev_next n hn c0
  · dsimp [cc5ColOfRel]
    exact cc5Prev_next n hn (cc5Next n c0)

lemma cc5ColOfRel_injective (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c0 : Fin (4 * n)) :
    Function.Injective (cc5ColOfRel n c0) := by
  intro i j hij
  have hnext_eq : ∀ x, cc5Next n x = x + 1 := fun x => cc5Next_eq_add n x (by omega)
  have htwo : (2 : Fin (4 * n)) = 1 + 1 := Lean.Grind.Fin.ofNat_succ 1
  have hstep : (cc5ColOfRel n c0 i) - c0 + 2 = (cc5ColOfRel n c0 j) - c0 + 2 := by rw [hij]
  have hval : ((cc5ColOfRel n c0 i) - c0 + 2).val = ((cc5ColOfRel n c0 j) - c0 + 2).val :=
    congrArg Fin.val hstep
  have hsimp0 : (((cc5Prev n (cc5Prev n c0)) - c0 + 2 : Fin (4 * n)).val) = 0 := by
    have : (cc5Prev n (cc5Prev n c0) - c0 + 2 : Fin (4 * n)) = 0 := by
      simp only [cc5Prev]
      rw [htwo]
      abel
    rw [this]; rfl
  have hsimp1 : (((cc5Prev n c0) - c0 + 2 : Fin (4 * n)).val) = 1 := by
    have : (cc5Prev n c0 - c0 + 2 : Fin (4 * n)) = 1 := by
      simp only [cc5Prev]
      rw [htwo]
      abel
    rw [this]
    simp [Nat.mod_eq_of_lt (by omega : 1 < 4 * n)]
  have hsimp2 : (((c0) - c0 + 2 : Fin (4 * n)).val) = 2 := by
    have : (c0 - c0 + 2 : Fin (4 * n)) = 1 + 1 := by
      rw [htwo]
      abel
    rw [this]
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < 4 * n)]
  have hsimp3 : (((cc5Next n c0) - c0 + 2 : Fin (4 * n)).val) = 3 := by
    have : (cc5Next n c0 - c0 + 2 : Fin (4 * n)) = 1 + 1 + 1 := by
      rw [hnext_eq]
      rw [htwo]
      abel
    rw [this]
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < 4 * n)]
  have hsimp4 : (((cc5Next n (cc5Next n c0)) - c0 + 2 : Fin (4 * n)).val) = 4 := by
    have : (cc5Next n (cc5Next n c0) - c0 + 2 : Fin (4 * n)) = 1 + 1 + 1 + 1 := by
      rw [hnext_eq, hnext_eq]
      rw [htwo]
      abel
    rw [this]
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 4 < 4 * n)]
  fin_cases i <;> fin_cases j <;> (try rfl) <;> (
    dsimp [cc5ColOfRel] at hval
    simp only [hsimp0, hsimp1, hsimp2, hsimp3, hsimp4] at hval
    omega
  )

lemma cc5ColOfRel_next_iff (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c0 : Fin (4 * n)) (i j : Fin 5) :
    cc5ColOfRel n c0 j = cc5Next n (cc5ColOfRel n c0 i) ↔ j.val = i.val + 1 := by
  constructor
  · intro h
    by_cases hi : i.val < 4
    · have hnext := cc5ColOfRel_next n hn c0 ⟨i.val, hi⟩
      have heq : cc5ColOfRel n c0 j = cc5ColOfRel n c0 ⟨i.val + 1, by omega⟩ := by
        rw [h]
        exact hnext
      have hinj := cc5ColOfRel_injective n hn c0 heq
      have : j.val = (⟨i.val + 1, by omega⟩ : Fin 5).val := congrArg Fin.val hinj
      exact this
    · have hi4 : i = 4 := by
        have := i.isLt
        ext; omega
      subst hi4
      have hnext_eq : ∀ x, cc5Next n x = x + 1 := fun x => cc5Next_eq_add n x (by omega)
      have htwo : (2 : Fin (4 * n)) = 1 + 1 := Lean.Grind.Fin.ofNat_succ 1
      have hsimp : (((cc5Next n (cc5ColOfRel n c0 4)) - c0 + 2 : Fin (4 * n)).val) = 5 := by
        dsimp [cc5ColOfRel]
        have : (cc5Next n (cc5Next n (cc5Next n c0)) - c0 + 2 : Fin (4 * n)) = 1 + 1 + 1 + 1 + 1 := by
          rw [hnext_eq, hnext_eq, hnext_eq]
          rw [htwo]
          abel
        rw [this]
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 5 < 4 * n)]
      have hstep := congrArg (fun (x : Fin (4 * n)) => (x - c0 + 2).val) h
      rw [hsimp] at hstep
      have hsimp0 : (((cc5Prev n (cc5Prev n c0)) - c0 + 2 : Fin (4 * n)).val) = 0 := by
        have : (cc5Prev n (cc5Prev n c0) - c0 + 2 : Fin (4 * n)) = 0 := by
          simp only [cc5Prev]
          rw [htwo]
          abel
        rw [this]; rfl
      have hsimp1 : (((cc5Prev n c0) - c0 + 2 : Fin (4 * n)).val) = 1 := by
        have : (cc5Prev n c0 - c0 + 2 : Fin (4 * n)) = 1 := by
          simp only [cc5Prev]
          rw [htwo]
          abel
        rw [this]
        simp [Nat.mod_eq_of_lt (by omega : 1 < 4 * n)]
      have hsimp2 : (((c0) - c0 + 2 : Fin (4 * n)).val) = 2 := by
        have : (c0 - c0 + 2 : Fin (4 * n)) = 1 + 1 := by
          rw [htwo]
          abel
        rw [this]
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < 4 * n)]
      have hsimp3 : (((cc5Next n c0) - c0 + 2 : Fin (4 * n)).val) = 3 := by
        have : (cc5Next n c0 - c0 + 2 : Fin (4 * n)) = 1 + 1 + 1 := by
          rw [hnext_eq]
          rw [htwo]
          abel
        rw [this]
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < 4 * n)]
      have hsimp4 : (((cc5Next n (cc5Next n c0)) - c0 + 2 : Fin (4 * n)).val) = 4 := by
        have : (cc5Next n (cc5Next n c0) - c0 + 2 : Fin (4 * n)) = 1 + 1 + 1 + 1 := by
          rw [hnext_eq, hnext_eq]
          rw [htwo]
          abel
        rw [this]
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 4 < 4 * n)]
      fin_cases j <;> (
        dsimp [cc5ColOfRel] at hstep
        simp only [hsimp0, hsimp1, hsimp2, hsimp3, hsimp4] at hstep
        omega
      )
  · intro hj
    have hi : i.val < 4 := by
      have hjlt := j.isLt
      omega
    have hnext := cc5ColOfRel_next n hn c0 ⟨i.val, hi⟩
    have heq : j = ⟨i.val + 1, by omega⟩ := by
      ext; exact hj
    rw [heq]
    exact hnext.symm

lemma cc5ColOfRel_prev_iff (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c0 : Fin (4 * n)) (i j : Fin 5) :
    cc5ColOfRel n c0 j = cc5Prev n (cc5ColOfRel n c0 i) ↔ i.val = j.val + 1 := by
  constructor
  · intro h
    have h' : cc5ColOfRel n c0 i = cc5Next n (cc5ColOfRel n c0 j) := by
      rw [h, cc5Next_prev n hn]
    rw [cc5ColOfRel_next_iff n hn c0 j i] at h'
    exact h'
  · intro h
    have h' : cc5ColOfRel n c0 i = cc5Next n (cc5ColOfRel n c0 j) := by
      rw [cc5ColOfRel_next_iff n hn c0 j i]
      exact h
    rw [h', cc5Prev_next n hn]

def cc5PatchEmb (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c0 : Fin (4 * n)) : CC5PatchVertex ↪ CC5Vertex n where
  toFun := fun ⟨k, s, u⟩ => ⟨cc5ColOfRel n c0 k, s, u⟩
  inj' := by
    rintro ⟨k1, s1, u1⟩ ⟨k2, s2, u2⟩ heq
    have h1 : cc5ColOfRel n c0 k1 = cc5ColOfRel n c0 k2 := congrArg Prod.fst heq
    have h2 : s1 = s2 := congrArg (Prod.fst ∘ Prod.snd) heq
    have h3 : u1 = u2 := congrArg (Prod.snd ∘ Prod.snd) heq
    have hk := cc5ColOfRel_injective n hn c0 h1
    subst hk h2 h3
    rfl

lemma dAdjB_of_dGraph_adj {u v : DVertexCC5} (h : dGraph.Adj u v) : dAdjB u v = true := by
  dsimp [dAdjB]
  rw [dGraph_adj_iff] at h
  exact decide_eq_true h

lemma cc5PatchAdjB_of_liftRel {n : Nat} [NeZero (4 * n)] (hn : 2 ≤ n) (c0 : Fin (4 * n)) {a b : CC5PatchVertex}
    (hrel : cc5LiftRel n (cc5PatchEmb n hn c0 a) (cc5PatchEmb n hn c0 b)) :
    cc5PatchAdjB a b = true := by
  rcases a with ⟨ak, as, au⟩
  rcases b with ⟨bk, bs, bu⟩
  change cc5LiftRel n ⟨cc5ColOfRel n c0 ak, as, au⟩ ⟨cc5ColOfRel n c0 bk, bs, bu⟩ at hrel
  rcases hrel with ⟨hcol, hside, hadjD⟩ | (⟨i, h1 | h2⟩ | ⟨i, h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8⟩)
  · have hak : ak = bk := cc5ColOfRel_injective n hn c0 hcol
    subst hak hside
    dsimp [cc5PatchAdjB]
    simp [dAdjB_of_dGraph_adj hadjD]
  · have ha1 : cc5ColOfRel n c0 ak = i := by simpa using congrArg Prod.fst h1.1
    have hb1 : cc5ColOfRel n c0 bk = i := by simpa using congrArg Prod.fst h1.2
    have hak : cc5ColOfRel n c0 ak = cc5ColOfRel n c0 bk := by rw [ha1, hb1]
    have hak_eq := cc5ColOfRel_injective n hn c0 hak
    subst hak_eq
    have ha_side : as = .A := by simpa using congrArg (Prod.fst ∘ Prod.snd) h1.1
    have hb_side : bs = .B := by simpa using congrArg (Prod.fst ∘ Prod.snd) h1.2
    have ha_vert : au = dTerminalVertex .w := by simpa using congrArg (Prod.snd ∘ Prod.snd) h1.1
    have hb_vert : bu = dTerminalVertex .w := by simpa using congrArg (Prod.snd ∘ Prod.snd) h1.2
    subst ha_side hb_side ha_vert hb_vert
    dsimp [cc5PatchAdjB]
    simp
  · have ha1 : cc5ColOfRel n c0 ak = i := by simpa using congrArg Prod.fst h2.2
    have hb1 : cc5ColOfRel n c0 bk = i := by simpa using congrArg Prod.fst h2.1
    have hak : cc5ColOfRel n c0 ak = cc5ColOfRel n c0 bk := by rw [ha1, hb1]
    have hak_eq := cc5ColOfRel_injective n hn c0 hak
    subst hak_eq
    have ha_side : as = .B := by simpa using congrArg (Prod.fst ∘ Prod.snd) h2.2
    have hb_side : bs = .A := by simpa using congrArg (Prod.fst ∘ Prod.snd) h2.1
    have ha_vert : au = dTerminalVertex .w := by simpa using congrArg (Prod.snd ∘ Prod.snd) h2.2
    have hb_vert : bu = dTerminalVertex .w := by simpa using congrArg (Prod.snd ∘ Prod.snd) h2.1
    subst ha_side hb_side ha_vert hb_vert
    dsimp [cc5PatchAdjB]
    simp
  · have ha_col : cc5ColOfRel n c0 ak = i := by simpa using congrArg Prod.fst h1.1
    have hb_col : cc5ColOfRel n c0 bk = cc5Next n i := by simpa using congrArg Prod.fst h1.2
    have hbk_next : cc5ColOfRel n c0 bk = cc5Next n (cc5ColOfRel n c0 ak) := by rw [ha_col, hb_col]
    have ha_side : as = .A := by simpa using congrArg (Prod.fst ∘ Prod.snd) h1.1
    have hb_side : bs = .B := by simpa using congrArg (Prod.fst ∘ Prod.snd) h1.2
    have ha_vert : au = dTerminalVertex .u := by simpa using congrArg (Prod.snd ∘ Prod.snd) h1.1
    have hb_vert : bu = dTerminalVertex .v := by simpa using congrArg (Prod.snd ∘ Prod.snd) h1.2
    subst ha_side hb_side ha_vert hb_vert
    rw [cc5ColOfRel_next_iff n hn c0 ak bk] at hbk_next
    dsimp [cc5PatchAdjB]
    simp [hbk_next]
  · have ha_col : cc5ColOfRel n c0 ak = cc5Next n i := by simpa using congrArg Prod.fst h2.2
    have hb_col : cc5ColOfRel n c0 bk = i := by simpa using congrArg Prod.fst h2.1
    have hak_next : cc5ColOfRel n c0 ak = cc5Next n (cc5ColOfRel n c0 bk) := by rw [ha_col, hb_col]
    have ha_side : as = .B := by simpa using congrArg (Prod.fst ∘ Prod.snd) h2.2
    have hb_side : bs = .A := by simpa using congrArg (Prod.fst ∘ Prod.snd) h2.1
    have ha_vert : au = dTerminalVertex .v := by simpa using congrArg (Prod.snd ∘ Prod.snd) h2.2
    have hb_vert : bu = dTerminalVertex .u := by simpa using congrArg (Prod.snd ∘ Prod.snd) h2.1
    subst ha_side hb_side ha_vert hb_vert
    rw [cc5ColOfRel_next_iff n hn c0 bk ak] at hak_next
    dsimp [cc5PatchAdjB]
    simp [hak_next]
  · have ha_col : cc5ColOfRel n c0 ak = i := by simpa using congrArg Prod.fst h3.1
    have hb_col : cc5ColOfRel n c0 bk = cc5Next n i := by simpa using congrArg Prod.fst h3.2
    have hbk_next : cc5ColOfRel n c0 bk = cc5Next n (cc5ColOfRel n c0 ak) := by rw [ha_col, hb_col]
    have ha_side : as = .A := by simpa using congrArg (Prod.fst ∘ Prod.snd) h3.1
    have hb_side : bs = .B := by simpa using congrArg (Prod.fst ∘ Prod.snd) h3.2
    have ha_vert : au = dTerminalVertex .v := by simpa using congrArg (Prod.snd ∘ Prod.snd) h3.1
    have hb_vert : bu = dTerminalVertex .x := by simpa using congrArg (Prod.snd ∘ Prod.snd) h3.2
    subst ha_side hb_side ha_vert hb_vert
    rw [cc5ColOfRel_next_iff n hn c0 ak bk] at hbk_next
    dsimp [cc5PatchAdjB]
    simp [hbk_next]
  · have ha_col : cc5ColOfRel n c0 ak = cc5Next n i := by simpa using congrArg Prod.fst h4.2
    have hb_col : cc5ColOfRel n c0 bk = i := by simpa using congrArg Prod.fst h4.1
    have hak_next : cc5ColOfRel n c0 ak = cc5Next n (cc5ColOfRel n c0 bk) := by rw [ha_col, hb_col]
    have ha_side : as = .B := by simpa using congrArg (Prod.fst ∘ Prod.snd) h4.2
    have hb_side : bs = .A := by simpa using congrArg (Prod.fst ∘ Prod.snd) h4.1
    have ha_vert : au = dTerminalVertex .x := by simpa using congrArg (Prod.snd ∘ Prod.snd) h4.2
    have hb_vert : bu = dTerminalVertex .v := by simpa using congrArg (Prod.snd ∘ Prod.snd) h4.1
    subst ha_side hb_side ha_vert hb_vert
    rw [cc5ColOfRel_next_iff n hn c0 bk ak] at hak_next
    dsimp [cc5PatchAdjB]
    simp [hak_next]
  · have ha_col : cc5ColOfRel n c0 ak = i := by simpa using congrArg Prod.fst h5.1
    have hb_col : cc5ColOfRel n c0 bk = cc5Next n i := by simpa using congrArg Prod.fst h5.2
    have hbk_next : cc5ColOfRel n c0 bk = cc5Next n (cc5ColOfRel n c0 ak) := by rw [ha_col, hb_col]
    have ha_side : as = .B := by simpa using congrArg (Prod.fst ∘ Prod.snd) h5.1
    have hb_side : bs = .A := by simpa using congrArg (Prod.fst ∘ Prod.snd) h5.2
    have ha_vert : au = dTerminalVertex .y := by simpa using congrArg (Prod.snd ∘ Prod.snd) h5.1
    have hb_vert : bu = dTerminalVertex .x := by simpa using congrArg (Prod.snd ∘ Prod.snd) h5.2
    subst ha_side hb_side ha_vert hb_vert
    rw [cc5ColOfRel_next_iff n hn c0 ak bk] at hbk_next
    dsimp [cc5PatchAdjB]
    simp [hbk_next]
  · have ha_col : cc5ColOfRel n c0 ak = cc5Next n i := by simpa using congrArg Prod.fst h6.2
    have hb_col : cc5ColOfRel n c0 bk = i := by simpa using congrArg Prod.fst h6.1
    have hak_next : cc5ColOfRel n c0 ak = cc5Next n (cc5ColOfRel n c0 bk) := by rw [ha_col, hb_col]
    have ha_side : as = .A := by simpa using congrArg (Prod.fst ∘ Prod.snd) h6.2
    have hb_side : bs = .B := by simpa using congrArg (Prod.fst ∘ Prod.snd) h6.1
    have ha_vert : au = dTerminalVertex .x := by simpa using congrArg (Prod.snd ∘ Prod.snd) h6.2
    have hb_vert : bu = dTerminalVertex .y := by simpa using congrArg (Prod.snd ∘ Prod.snd) h6.1
    subst ha_side hb_side ha_vert hb_vert
    rw [cc5ColOfRel_next_iff n hn c0 bk ak] at hak_next
    dsimp [cc5PatchAdjB]
    simp [hak_next]
  · have ha_col : cc5ColOfRel n c0 ak = i := by simpa using congrArg Prod.fst h7.1
    have hb_col : cc5ColOfRel n c0 bk = cc5Next n i := by simpa using congrArg Prod.fst h7.2
    have hbk_next : cc5ColOfRel n c0 bk = cc5Next n (cc5ColOfRel n c0 ak) := by rw [ha_col, hb_col]
    have ha_side : as = .B := by simpa using congrArg (Prod.fst ∘ Prod.snd) h7.1
    have hb_side : bs = .A := by simpa using congrArg (Prod.fst ∘ Prod.snd) h7.2
    have ha_vert : au = dTerminalVertex .u := by simpa using congrArg (Prod.snd ∘ Prod.snd) h7.1
    have hb_vert : bu = dTerminalVertex .y := by simpa using congrArg (Prod.snd ∘ Prod.snd) h7.2
    subst ha_side hb_side ha_vert hb_vert
    rw [cc5ColOfRel_next_iff n hn c0 ak bk] at hbk_next
    dsimp [cc5PatchAdjB]
    simp [hbk_next]
  · have ha_col : cc5ColOfRel n c0 ak = cc5Next n i := by simpa using congrArg Prod.fst h8.2
    have hb_col : cc5ColOfRel n c0 bk = i := by simpa using congrArg Prod.fst h8.1
    have hak_next : cc5ColOfRel n c0 ak = cc5Next n (cc5ColOfRel n c0 bk) := by rw [ha_col, hb_col]
    have ha_side : as = .A := by simpa using congrArg (Prod.fst ∘ Prod.snd) h8.2
    have hb_side : bs = .B := by simpa using congrArg (Prod.fst ∘ Prod.snd) h8.1
    have ha_vert : au = dTerminalVertex .y := by simpa using congrArg (Prod.snd ∘ Prod.snd) h8.2
    have hb_vert : bu = dTerminalVertex .u := by simpa using congrArg (Prod.snd ∘ Prod.snd) h8.1
    subst ha_side hb_side ha_vert hb_vert
    rw [cc5ColOfRel_next_iff n hn c0 bk ak] at hak_next
    dsimp [cc5PatchAdjB]
    simp [hak_next]

lemma cc5LiftRel_col_step {n : Nat} [NeZero (4 * n)] (hn : 2 ≤ n) {x y : CC5Vertex n} (hrel : cc5LiftRel n x y) :
    y.1 = x.1 ∨ y.1 = cc5Next n x.1 ∨ y.1 = cc5Prev n x.1 := by
  rcases hrel with ⟨hcol, -⟩ | (⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
  · exact Or.inl hcol.symm
  · have hx : x.1 = i := congrArg Prod.fst h1
    have hy : y.1 = i := congrArg Prod.fst h2
    exact Or.inl (hy.trans hx.symm)
  · have hx : x.1 = i := congrArg Prod.fst h2
    have hy : y.1 = i := congrArg Prod.fst h1
    exact Or.inl (hy.trans hx.symm)
  · have hx : x.1 = i := congrArg Prod.fst h1
    have hy : y.1 = cc5Next n i := congrArg Prod.fst h2
    exact Or.inr (Or.inl (by rw [hy, hx]))
  · have hx : x.1 = cc5Next n i := congrArg Prod.fst h2
    have hy : y.1 = i := congrArg Prod.fst h1
    exact Or.inr (Or.inr (by rw [hx, hy, cc5Prev_next n hn]))
  · have hx : x.1 = i := congrArg Prod.fst h1
    have hy : y.1 = cc5Next n i := congrArg Prod.fst h2
    exact Or.inr (Or.inl (by rw [hy, hx]))
  · have hx : x.1 = cc5Next n i := congrArg Prod.fst h2
    have hy : y.1 = i := congrArg Prod.fst h1
    exact Or.inr (Or.inr (by rw [hx, hy, cc5Prev_next n hn]))
  · have hx : x.1 = i := congrArg Prod.fst h1
    have hy : y.1 = cc5Next n i := congrArg Prod.fst h2
    exact Or.inr (Or.inl (by rw [hy, hx]))
  · have hx : x.1 = cc5Next n i := congrArg Prod.fst h2
    have hy : y.1 = i := congrArg Prod.fst h1
    exact Or.inr (Or.inr (by rw [hx, hy, cc5Prev_next n hn]))
  · have hx : x.1 = i := congrArg Prod.fst h1
    have hy : y.1 = cc5Next n i := congrArg Prod.fst h2
    exact Or.inr (Or.inl (by rw [hy, hx]))
  · have hx : x.1 = cc5Next n i := congrArg Prod.fst h2
    have hy : y.1 = i := congrArg Prod.fst h1
    exact Or.inr (Or.inr (by rw [hx, hy, cc5Prev_next n hn]))

lemma cc5Lift_adj_col_step {n : Nat} [NeZero (4 * n)] (hn : 2 ≤ n) {x y : CC5Vertex n}
    (hadj : (cc5Lift n).Adj x y) : y.1 = x.1 ∨ y.1 = cc5Next n x.1 ∨ y.1 = cc5Prev n x.1 := by
  dsimp [cc5Lift] at hadj
  rw [dite_eq_left (by omega : 0 < 4 * n)] at hadj
  rcases hadj.2 with hrel | hrel
  · exact cc5LiftRel_col_step hn hrel
  · rcases cc5LiftRel_col_step hn hrel with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (by rw [h, cc5Prev_next n hn]))
    · exact Or.inr (Or.inl (by rw [h, cc5Next_prev n hn]))

/-- Distinct terminals of `D` are not adjacent. -/
theorem dTerminalVertex_not_adj (a b : DTerminal) (h : a ≠ b) :
    ¬ dGraph.Adj (dTerminalVertex a) (dTerminalVertex b) := by
  rw [dGraph_adj_iff]
  revert a b h
  decide

/-- Distinct terminals of `D` have no common neighbour. -/
theorem dTerminalVertex_no_common_neighbor
    (a b : DTerminal) (h : a ≠ b) (z : DVertexCC5) :
    ¬ (dGraph.Adj (dTerminalVertex a) z ∧
        dGraph.Adj z (dTerminalVertex b)) := by
  rw [dGraph_adj_iff, dGraph_adj_iff]
  revert a b h z
  decide

/-- Every walk in `D` joining distinct terminals has length at least three.
This is the local terminal-distance assertion used in the Jin--Steffen
construction and in the girth argument for the four-periodic lift. -/
theorem dTerminal_walk_length_ge_three
    (a b : DTerminal) (h : a ≠ b)
    (p : dGraph.Walk (dTerminalVertex a) (dTerminalVertex b)) :
    3 ≤ p.length := by
  by_contra hlt
  push Not at hlt
  interval_cases hlen : p.length
  · exact (dTerminalVertex_injective.ne h)
      (SimpleGraph.Walk.eq_of_length_eq_zero hlen)
  · exact dTerminalVertex_not_adj a b h
      (SimpleGraph.Walk.adj_of_length_eq_one hlen)
  · obtain ⟨z, hz1, hz2⟩ := no_walk_two p hlen
    exact dTerminalVertex_no_common_neighbor a b h z ⟨hz1, hz2⟩

theorem cc5Vertex_card_eq_q_mul_50 (n q : Nat) (hq : q = 4 * n) :
    Fintype.card (CC5Vertex n) = 50 * q := by
  rw [hq, cc5Vertex_card]
  ring

end SnarkBounds
