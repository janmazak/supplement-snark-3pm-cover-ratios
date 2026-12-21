module

public import SnarkBounds.CC5AttainingTables
public import Cubic.Basic

@[expose] public section


/-! CC5 dilution cyclic boundary and reflected cut-state foundations.

This module contains the charged-column boundary decomposition and finite
shore-state reflection package. The global cyclic-connectivity theorem is
intentionally not stated here.
-/

namespace SnarkBounds

open Finset SimpleGraph


open Finset SimpleGraph

/-!
# D5C-01: mixed column boundary decomposition for the CC5 dilution

For the dilution graph `cc5DilutionGraph x y t`, every edge is anchored at a
unique column `c`:

- an internal edge has both endpoints on one side of `c`;
- the rung is the single `w`--`w` edge inside `c`;
- the four outgoing lanes join terminals of `c` to terminals of the next
  column.

All definitions are uniform over active and neutral column kinds: no proof
below inspects `cc5DilutionWord`. The rung and lane edges use the
kind-polymorphic terminal map `cc5DilutionTerminal`, and internal edges are
characterized through graph adjacency.

Main results (names ending in `_proved`):

- `d5cColSet_biUnion_proved`: the per-column sets partition the edge set;
- `d5cColSet_pairwise_proved`: distinct columns give disjoint edge sets;
- `d5cBoundary_union_proved`: the global boundary is the union of the
  per-column internal, rung, and outgoing-lane boundary pieces;
- `d5cBnd_card_sum_proved`: the boundary cardinality is the sum of the
  per-column piece cardinalities.
-/

-- Column arithmetic: the cyclic successor is fixed-point free.

/-- Under the paper hypotheses there are at least four columns. -/
lemma d5cN_ge_four_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    4 ≤ cc5DilutionColumnCount x y t := by
  have h1 : 4 * 1 * 1 ≤ 4 * t * x :=
    Nat.mul_le_mul (Nat.mul_le_mul le_rfl ht) hx
  dsimp [cc5DilutionColumnCount]
  omega

/-- The cyclic successor never fixes a column. -/
lemma d5cNext_ne_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionNext x y t c ≠ c := by
  intro hcon
  have hN := d5cN_ge_four_proved x y t hx ht
  have hlt : c.val < cc5DilutionColumnCount x y t := c.2
  have hval : (c.val + 1) % cc5DilutionColumnCount x y t = c.val := by
    have h := congrArg Fin.val hcon
    rwa [show (cc5DilutionNext x y t c).val =
      (c.val + 1) % cc5DilutionColumnCount x y t from rfl] at h
  by_cases h : c.val + 1 < cc5DilutionColumnCount x y t
  · rw [Nat.mod_eq_of_lt h] at hval; omega
  · have hmN : c.val + 1 = cc5DilutionColumnCount x y t := by omega
    have h0 : (c.val + 1) % cc5DilutionColumnCount x y t = 0 := by
      rw [hmN]; exact Nat.mod_self _
    omega

/-- The cyclic successor is injective. -/
lemma d5cNext_injective_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)] :
    Function.Injective (cc5DilutionNext x y t) := by
  intro a b hab
  have h := congrArg (cc5DilutionPrev x y t) hab
  rwa [cc5DilutionPrev_next, cc5DilutionPrev_next] at h

-- Per-column edge sets, uniform over column kinds.

/-- Internal edges anchored at column `c`: graph edges with both endpoints on
the same side of `c`. The definition never inspects the column kind. -/
noncomputable def d5cInternalSet (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) := by
  classical
  exact (cc5DilutionGraph x y t).edgeFinset.filter (fun e =>
    ∃ side : CC5Side, ∃ u v : cc5DilutionLocalVertex (cc5DilutionWord x y t c),
      e = s((⟨c, side, u⟩ : CC5DilutionVertex x y t),
        (⟨c, side, v⟩ : CC5DilutionVertex x y t)))

/-- The rung edge of column `c`, as a singleton set. -/
noncomputable def d5cRungSet (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  {cc5DilutionRungEdge x y t c}

/-- The four outgoing lane edges of column `c`. -/
noncomputable def d5cOutLaneSet (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  Finset.univ.image (cc5DilutionLaneEdge x y t c)

/-- All edges anchored at column `c`. -/
noncomputable def d5cColSet (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  d5cInternalSet x y t c ∪ d5cRungSet x y t c ∪ d5cOutLaneSet x y t c

lemma d5cInternalSet_mem_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (e : Sym2 (CC5DilutionVertex x y t)) :
    e ∈ d5cInternalSet x y t c ↔ e ∈ (cc5DilutionGraph x y t).edgeFinset ∧
      (∃ side : CC5Side, ∃ u v : cc5DilutionLocalVertex
        (cc5DilutionWord x y t c),
        e = s((⟨c, side, u⟩ : CC5DilutionVertex x y t),
          (⟨c, side, v⟩ : CC5DilutionVertex x y t))) := by
  simp only [d5cInternalSet, Finset.mem_filter]

lemma d5cRungSet_mem_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (e : Sym2 (CC5DilutionVertex x y t)) :
    e ∈ d5cRungSet x y t c ↔ e = cc5DilutionRungEdge x y t c := by
  simp only [d5cRungSet, Finset.mem_singleton]

lemma d5cOutLaneSet_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (e : Sym2 (CC5DilutionVertex x y t)) :
    e ∈ d5cOutLaneSet x y t c ↔
      ∃ l : Fin 4, l ∈ Finset.univ ∧
        cc5DilutionLaneEdge x y t c l = e := by
  simp only [d5cOutLaneSet, Finset.mem_image]

lemma d5cColSet_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (e : Sym2 (CC5DilutionVertex x y t)) :
    e ∈ d5cColSet x y t c ↔ e ∈ d5cInternalSet x y t c ∨
      e ∈ d5cRungSet x y t c ∨ e ∈ d5cOutLaneSet x y t c := by
  have hdef : d5cColSet x y t c =
      d5cInternalSet x y t c ∪ d5cRungSet x y t c ∪
        d5cOutLaneSet x y t c := rfl
  rw [hdef, Finset.mem_union, Finset.mem_union]
  tauto

-- The rung and lane edges are graph edges, for either column kind.

/-- The rung edge is a graph edge. -/
lemma d5cRung_mem_edge_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionRungEdge x y t c ∈ (cc5DilutionGraph x y t).edgeFinset := by
  dsimp only [cc5DilutionRungEdge]
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr ⟨c, Or.inl ⟨rfl, rfl⟩⟩)⟩
  intro hcon
  have hside : CC5Side.A = CC5Side.B := cc5DilutionSide_eq_of_eq hcon
  exact absurd hside (by decide)

/-- Every outgoing lane edge is a graph edge. -/
lemma d5cLane_mem_edge_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    cc5DilutionLaneEdge x y t c l ∈ (cc5DilutionGraph x y t).edgeFinset := by
  fin_cases l <;> dsimp [cc5DilutionLaneEdge] <;>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
  · refine ⟨?_, Or.inl (Or.inr ⟨c, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)⟩
    intro hcon
    have hside : CC5Side.A = CC5Side.B := cc5DilutionSide_eq_of_eq hcon
    exact absurd hside (by decide)
  · refine ⟨?_, Or.inl (Or.inr ⟨c,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩)⟩
    intro hcon
    have hside : CC5Side.A = CC5Side.B := cc5DilutionSide_eq_of_eq hcon
    exact absurd hside (by decide)
  · refine ⟨?_, Or.inl (Or.inr ⟨c,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩)⟩
    intro hcon
    have hside : CC5Side.B = CC5Side.A := cc5DilutionSide_eq_of_eq hcon
    exact absurd hside (by decide)
  · refine ⟨?_, Or.inl (Or.inr ⟨c,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))⟩)⟩
    intro hcon
    have hside : CC5Side.B = CC5Side.A := cc5DilutionSide_eq_of_eq hcon
    exact absurd hside (by decide)

lemma d5cInternal_subset_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5cInternalSet x y t c ⊆ (cc5DilutionGraph x y t).edgeFinset := by
  intro e he
  exact ((d5cInternalSet_mem_proved x y t c e).mp he).1

lemma d5cRung_subset_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5cRungSet x y t c ⊆ (cc5DilutionGraph x y t).edgeFinset := by
  intro e he
  rw [d5cRungSet_mem_proved] at he
  rw [he]
  exact d5cRung_mem_edge_proved x y t c

lemma d5cOutLane_subset_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5cOutLaneSet x y t c ⊆ (cc5DilutionGraph x y t).edgeFinset := by
  intro e he
  rw [d5cOutLaneSet_mem_proved] at he
  obtain ⟨l, -, rfl⟩ := he
  exact d5cLane_mem_edge_proved x y t c l

lemma d5cColSet_subset_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5cColSet x y t c ⊆ (cc5DilutionGraph x y t).edgeFinset := by
  intro e he
  rw [d5cColSet_mem_proved] at he
  rcases he with he | he | he
  · exact d5cInternal_subset_proved x y t c he
  · exact d5cRung_subset_proved x y t c he
  · exact d5cOutLane_subset_proved x y t c he

-- Endpoint column characterization.

/-- Every endpoint of an internal edge of `c` lies in column `c`. -/
lemma d5cInternal_col_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (e : Sym2 (CC5DilutionVertex x y t)) (he : e ∈ d5cInternalSet x y t c)
    (v : CC5DilutionVertex x y t) (hv : v ∈ e) : v.1 = c := by
  rw [d5cInternalSet_mem_proved] at he
  obtain ⟨side, u, w, rfl⟩ := he.2
  rw [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl <;> rfl

/-- Both endpoints of an internal edge of `c` share one side. -/
lemma d5cInternal_side_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (e : Sym2 (CC5DilutionVertex x y t)) (he : e ∈ d5cInternalSet x y t c) :
    ∃ side : CC5Side, ∀ v : CC5DilutionVertex x y t, v ∈ e → v.2.1 = side := by
  rw [d5cInternalSet_mem_proved] at he
  obtain ⟨side, u, w, rfl⟩ := he.2
  exact ⟨side, fun v hv => by
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> rfl⟩

/-- Every endpoint of the rung of `c` lies in column `c`. -/
lemma d5cRung_col_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (v : CC5DilutionVertex x y t)
    (hv : v ∈ cc5DilutionRungEdge x y t c) : v.1 = c := by
  have hde : cc5DilutionRungEdge x y t c =
      s((⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
        CC5DilutionVertex x y t),
        (⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
        CC5DilutionVertex x y t)) := rfl
  rw [hde, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl <;> rfl

/-- Every endpoint of a lane of `c` lies in column `c` or the next column. -/
lemma d5cLane_col_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4)
    (v : CC5DilutionVertex x y t)
    (hv : v ∈ cc5DilutionLaneEdge x y t c l) :
    v.1 = c ∨ v.1 = cc5DilutionNext x y t c := by
  fin_cases l <;> dsimp [cc5DilutionLaneEdge] at hv ⊢ <;>
    rw [Sym2.mem_iff] at hv <;>
    rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every unordered edge has an endpoint. -/
lemma d5cSym2_has_mem_proved (x y t : Nat)
    (e : Sym2 (CC5DilutionVertex x y t)) : ∃ v, v ∈ e := by
  induction e using Sym2.ind with
  | h a b => exact ⟨a, Sym2.mem_iff.mpr (Or.inl rfl)⟩

/-- Each lane has an endpoint in its own column (the tail). -/
lemma d5cLane_own_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    ∃ v : CC5DilutionVertex x y t,
      v.1 = c ∧ v ∈ cc5DilutionLaneEdge x y t c l := by
  fin_cases l <;> dsimp [cc5DilutionLaneEdge]
  · exact ⟨⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .u⟩, rfl,
      Sym2.mem_iff.mpr (Or.inl rfl)⟩
  · exact ⟨⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .v⟩, rfl,
      Sym2.mem_iff.mpr (Or.inl rfl)⟩
  · exact ⟨⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .y⟩, rfl,
      Sym2.mem_iff.mpr (Or.inl rfl)⟩
  · exact ⟨⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .u⟩, rfl,
      Sym2.mem_iff.mpr (Or.inl rfl)⟩

/-- Each lane has an endpoint in the next column (the head). -/
lemma d5cLane_next_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    ∃ v : CC5DilutionVertex x y t,
      v.1 = cc5DilutionNext x y t c ∧
        v ∈ cc5DilutionLaneEdge x y t c l := by
  fin_cases l <;> dsimp [cc5DilutionLaneEdge]
  · exact ⟨⟨cc5DilutionNext x y t c, .B, cc5DilutionTerminal
        (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .v⟩, rfl,
      Sym2.mem_iff.mpr (Or.inr rfl)⟩
  · exact ⟨⟨cc5DilutionNext x y t c, .B, cc5DilutionTerminal
        (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x⟩, rfl,
      Sym2.mem_iff.mpr (Or.inr rfl)⟩
  · exact ⟨⟨cc5DilutionNext x y t c, .A, cc5DilutionTerminal
        (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x⟩, rfl,
      Sym2.mem_iff.mpr (Or.inr rfl)⟩
  · exact ⟨⟨cc5DilutionNext x y t c, .A, cc5DilutionTerminal
        (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .y⟩, rfl,
      Sym2.mem_iff.mpr (Or.inr rfl)⟩

-- Disjointness within one column.

/-- Internal and rung edges of one column are disjoint: the rung joins two
sides while internal edges stay on one side. -/
lemma d5cDisjoint_internal_rung_same_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Disjoint (d5cInternalSet x y t c) (d5cRungSet x y t c) := by
  rw [Finset.disjoint_left]
  intro e hi hr
  rw [d5cRungSet_mem_proved] at hr
  subst hr
  obtain ⟨side, hside⟩ := d5cInternal_side_proved x y t c _ hi
  have hde : cc5DilutionRungEdge x y t c =
      s((⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
        CC5DilutionVertex x y t),
        (⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
        CC5DilutionVertex x y t)) := rfl
  have hmA : (⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
      CC5DilutionVertex x y t) ∈ cc5DilutionRungEdge x y t c := by
    rw [hde]
    exact Sym2.mem_iff.mpr (Or.inl rfl)
  have hmB : (⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
      CC5DilutionVertex x y t) ∈ cc5DilutionRungEdge x y t c := by
    rw [hde]
    exact Sym2.mem_iff.mpr (Or.inr rfl)
  have hA : side = .A := (hside _ hmA).symm
  have hB : side = .B := (hside _ hmB).symm
  rw [hA] at hB
  exact absurd hB (by decide)

/-- Internal and outgoing-lane edges of one column are disjoint: lanes reach
the next column. -/
lemma d5cDisjoint_internal_lane_same_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Disjoint (d5cInternalSet x y t c) (d5cOutLaneSet x y t c) := by
  have hne := d5cNext_ne_proved x y t hx ht c
  rw [Finset.disjoint_left]
  intro e hi hl
  rw [d5cOutLaneSet_mem_proved] at hl
  obtain ⟨l, -, rfl⟩ := hl
  obtain ⟨v, hvcol, hvmem⟩ := d5cLane_next_mem_proved x y t c l
  have hc := d5cInternal_col_proved x y t c _ hi _ hvmem
  exact hne (hvcol.symm.trans hc)

/-- Rung and outgoing-lane edges of one column are disjoint. -/
lemma d5cDisjoint_rung_lane_same_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Disjoint (d5cRungSet x y t c) (d5cOutLaneSet x y t c) := by
  have hne := d5cNext_ne_proved x y t hx ht c
  rw [Finset.disjoint_left]
  intro e hr hl
  rw [d5cOutLaneSet_mem_proved] at hl
  obtain ⟨l, -, rfl⟩ := hl
  rw [d5cRungSet_mem_proved] at hr
  obtain ⟨v, hvcol, hvmem⟩ := d5cLane_next_mem_proved x y t c l
  have hvm : v ∈ cc5DilutionRungEdge x y t c := hr ▸ hvmem
  have hc := d5cRung_col_proved x y t c v hvm
  exact hne (hvcol.symm.trans hc)

-- Disjointness across distinct columns.

/-- Internal edges of distinct columns are disjoint. -/
lemma d5cDisjoint_ii_proved (x y t : Nat)
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hne : c1 ≠ c2) :
    Disjoint (d5cInternalSet x y t c1) (d5cInternalSet x y t c2) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨v, hv⟩ := d5cSym2_has_mem_proved x y t e
  have hc1 := d5cInternal_col_proved x y t c1 e h1 v hv
  have hc2 := d5cInternal_col_proved x y t c2 e h2 v hv
  exact hne (hc1.symm.trans hc2)

/-- Internal edges of `c1` are disjoint from the rung of `c2 ≠ c1`. -/
lemma d5cDisjoint_ir_proved (x y t : Nat)
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hne : c1 ≠ c2) :
    Disjoint (d5cInternalSet x y t c1) (d5cRungSet x y t c2) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [d5cRungSet_mem_proved] at h2
  obtain ⟨v, hv⟩ := d5cSym2_has_mem_proved x y t e
  have hc1 := d5cInternal_col_proved x y t c1 e h1 v hv
  have hvm : v ∈ cc5DilutionRungEdge x y t c2 := h2 ▸ hv
  have hc2 := d5cRung_col_proved x y t c2 v hvm
  exact hne (hc1.symm.trans hc2)

/-- The rung of `c1` is disjoint from internal edges of `c2 ≠ c1`. -/
lemma d5cDisjoint_ri_proved (x y t : Nat)
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hne : c1 ≠ c2) :
    Disjoint (d5cRungSet x y t c1) (d5cInternalSet x y t c2) :=
  (d5cDisjoint_ir_proved x y t c2 c1 (Ne.symm hne)).symm

/-- Rungs of distinct columns are disjoint. -/
lemma d5cDisjoint_rr_proved (x y t : Nat)
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hne : c1 ≠ c2) :
    Disjoint (d5cRungSet x y t c1) (d5cRungSet x y t c2) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [d5cRungSet_mem_proved] at h1 h2
  obtain ⟨v, hv⟩ := d5cSym2_has_mem_proved x y t e
  have hm1 : v ∈ cc5DilutionRungEdge x y t c1 := h1 ▸ hv
  have hm2 : v ∈ cc5DilutionRungEdge x y t c2 := h2 ▸ hv
  have hc1 := d5cRung_col_proved x y t c1 v hm1
  have hc2 := d5cRung_col_proved x y t c2 v hm2
  exact hne (hc1.symm.trans hc2)

/-- Internal edges of `c1` are disjoint from outgoing lanes of `c2 ≠ c1`:
a lane meets both `c2` and its successor. -/
lemma d5cDisjoint_il_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hne : c1 ≠ c2) :
    Disjoint (d5cInternalSet x y t c1) (d5cOutLaneSet x y t c2) := by
  have hne2 := d5cNext_ne_proved x y t hx ht c2
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [d5cOutLaneSet_mem_proved] at h2
  obtain ⟨l, -, rfl⟩ := h2
  obtain ⟨v1, hv1col, hv1mem⟩ := d5cLane_own_mem_proved x y t c2 l
  obtain ⟨v2, hv2col, hv2mem⟩ := d5cLane_next_mem_proved x y t c2 l
  have hc1 := d5cInternal_col_proved x y t c1 _ h1 _ hv1mem
  have hc1' := d5cInternal_col_proved x y t c1 _ h1 _ hv2mem
  have hcc : c2 = c1 := hv1col.symm.trans hc1
  subst hcc
  exact hne2 (hv2col.symm.trans hc1')

/-- Outgoing lanes of `c1` are disjoint from internal edges of `c2 ≠ c1`. -/
lemma d5cDisjoint_li_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hne : c1 ≠ c2) :
    Disjoint (d5cOutLaneSet x y t c1) (d5cInternalSet x y t c2) :=
  (d5cDisjoint_il_proved x y t hx ht c2 c1 (Ne.symm hne)).symm

/-- The rung of `c1` is disjoint from outgoing lanes of `c2 ≠ c1`. -/
lemma d5cDisjoint_rl_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hne : c1 ≠ c2) :
    Disjoint (d5cRungSet x y t c1) (d5cOutLaneSet x y t c2) := by
  have hne2 := d5cNext_ne_proved x y t hx ht c2
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [d5cRungSet_mem_proved] at h1
  rw [d5cOutLaneSet_mem_proved] at h2
  obtain ⟨l, -, rfl⟩ := h2
  obtain ⟨v1, hv1col, hv1mem⟩ := d5cLane_own_mem_proved x y t c2 l
  obtain ⟨v2, hv2col, hv2mem⟩ := d5cLane_next_mem_proved x y t c2 l
  have hm1 : v1 ∈ cc5DilutionRungEdge x y t c1 := h1 ▸ hv1mem
  have hm2 : v2 ∈ cc5DilutionRungEdge x y t c1 := h1 ▸ hv2mem
  have hc1 := d5cRung_col_proved x y t c1 v1 hm1
  have hc1' := d5cRung_col_proved x y t c1 v2 hm2
  have hcc : c2 = c1 := hv1col.symm.trans hc1
  subst hcc
  exact hne2 (hv2col.symm.trans hc1')

/-- Outgoing lanes of `c1` are disjoint from the rung of `c2 ≠ c1`. -/
lemma d5cDisjoint_lr_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hne : c1 ≠ c2) :
    Disjoint (d5cOutLaneSet x y t c1) (d5cRungSet x y t c2) :=
  (d5cDisjoint_rl_proved x y t hx ht c2 c1 (Ne.symm hne)).symm

/-- Outgoing lanes of distinct columns are disjoint: a lane determines its
tail column, since a two-cycle of the successor is impossible. -/
lemma d5cDisjoint_ll_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hne : c1 ≠ c2) :
    Disjoint (d5cOutLaneSet x y t c1) (d5cOutLaneSet x y t c2) := by
  have hinj := d5cNext_injective_proved x y t
  have hN := d5cN_ge_four_proved x y t hx ht
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [d5cOutLaneSet_mem_proved] at h1 h2
  obtain ⟨l1, -, rfl⟩ := h1
  obtain ⟨l2, -, heq⟩ := h2
  obtain ⟨v1, hv1col, hv1mem⟩ := d5cLane_own_mem_proved x y t c1 l1
  obtain ⟨w1, hw1col, hw1mem⟩ := d5cLane_next_mem_proved x y t c1 l1
  have hm1 : v1 ∈ cc5DilutionLaneEdge x y t c2 l2 := by
    rw [heq]; exact hv1mem
  have hmw : w1 ∈ cc5DilutionLaneEdge x y t c2 l2 := by
    rw [heq]; exact hw1mem
  have hA := d5cLane_col_proved x y t c2 l2 v1 hm1
  have hB := d5cLane_col_proved x y t c2 l2 w1 hmw
  rw [hv1col] at hA
  rw [hw1col] at hB
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact hne hA
  · exact hne hA
  · have h2c : cc5DilutionNext x y t (cc5DilutionNext x y t c2) = c2 := by
      rw [← hA]; exact hB
    have hlt : c2.val < cc5DilutionColumnCount x y t := c2.2
    have hmod1 : ((c2.val + 1) % cc5DilutionColumnCount x y t + 1) %
        cc5DilutionColumnCount x y t = c2.val := by
      have h := congrArg Fin.val h2c
      rwa [show (cc5DilutionNext x y t (cc5DilutionNext x y t c2)).val =
        ((c2.val + 1) % cc5DilutionColumnCount x y t + 1) %
          cc5DilutionColumnCount x y t from rfl] at h
    by_cases h1 : c2.val + 1 < cc5DilutionColumnCount x y t
    · rw [Nat.mod_eq_of_lt h1] at hmod1
      by_cases h2' : c2.val + 1 + 1 < cc5DilutionColumnCount x y t
      · rw [Nat.mod_eq_of_lt h2'] at hmod1; omega
      · have hmN : c2.val + 1 + 1 = cc5DilutionColumnCount x y t := by omega
        have h0 : (c2.val + 1 + 1) % cc5DilutionColumnCount x y t = 0 := by
          rw [hmN]; exact Nat.mod_self _
        omega
    · have hmN : c2.val + 1 = cc5DilutionColumnCount x y t := by omega
      have h0 : (c2.val + 1) % cc5DilutionColumnCount x y t = 0 := by
        rw [hmN]; exact Nat.mod_self _
      rw [h0] at hmod1
      have h1N : (0 + 1) % cc5DilutionColumnCount x y t = 1 :=
        Nat.mod_eq_of_lt (by omega)
      omega
  · exact hne (hinj hB)

/-- Column edge sets of distinct columns are disjoint. -/
lemma d5cColSet_disjoint_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hne : c1 ≠ c2) :
    Disjoint (d5cColSet x y t c1) (d5cColSet x y t c2) := by
  have hII := d5cDisjoint_ii_proved x y t c1 c2 hne
  have hIR := d5cDisjoint_ir_proved x y t c1 c2 hne
  have hIL := d5cDisjoint_il_proved x y t hx ht c1 c2 hne
  have hRI := d5cDisjoint_ri_proved x y t c1 c2 hne
  have hRR := d5cDisjoint_rr_proved x y t c1 c2 hne
  have hRL := d5cDisjoint_rl_proved x y t hx ht c1 c2 hne
  have hLI := d5cDisjoint_li_proved x y t hx ht c1 c2 hne
  have hLR := d5cDisjoint_lr_proved x y t hx ht c1 c2 hne
  have hLL := d5cDisjoint_ll_proved x y t hx ht c1 c2 hne
  show Disjoint (_ ∪ _ ∪ _) (_ ∪ _ ∪ _)
  refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
  · refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hII, hIR⟩, hIL⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hRI, hRR⟩, hRL⟩
  · exact Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hLI, hLR⟩, hLL⟩

-- Coverage: every graph edge is anchored at a unique column.

/-- Every graph edge belongs to some column set. Joining edges are identified
with the rung or the outgoing lane of their anchor column; the identification
is uniform over kinds. -/
lemma d5cEdge_cover_proved (x y t : Nat) (_hx : 0 < x) (_ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ (cc5DilutionGraph x y t).edgeFinset) :
    ∃ c, e ∈ d5cColSet x y t c := by
  induction e using Sym2.ind with
  | h a b =>
    have heE : s(a, b) ∈ (cc5DilutionGraph x y t).edgeFinset := he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj] at he
    obtain ⟨-, hrel⟩ := he
    have hrel' : (cc5DilutionInternalRel x y t a b ∨
        cc5DilutionJoiningRel x y t a b) ∨
        (cc5DilutionInternalRel x y t b a ∨
        cc5DilutionJoiningRel x y t b a) := hrel
    rcases hrel' with (hint | hjoin) | (hint | hjoin)
    · obtain ⟨i, side, u, v, rfl, rfl, -⟩ := hint
      exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
        (Or.inl ((d5cInternalSet_mem_proved x y t i _).mpr
          ⟨heE, side, u, v, rfl⟩))⟩
    · obtain ⟨i, hcase⟩ := hjoin
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inl (Finset.mem_singleton.mpr rfl)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inl (Finset.mem_singleton.mpr (by rw [Sym2.eq_swap]; rfl))))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr
            (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by rw [Sym2.eq_swap]; rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr
            (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by rw [Sym2.eq_swap]; rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr (Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr
            (Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, by rw [Sym2.eq_swap]; rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr (Finset.mem_image.mpr ⟨3, Finset.mem_univ 3, rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr
            (Finset.mem_image.mpr ⟨3, Finset.mem_univ 3, by rw [Sym2.eq_swap]; rfl⟩)))⟩
    · obtain ⟨i, side, u, v, rfl, rfl, -⟩ := hint
      exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
        (Or.inl ((d5cInternalSet_mem_proved x y t i _).mpr
          ⟨heE, side, v, u, rfl⟩))⟩
    · obtain ⟨i, hcase⟩ := hjoin
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inl (Finset.mem_singleton.mpr (by rw [Sym2.eq_swap]; rfl))))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inl (Finset.mem_singleton.mpr rfl)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr
            (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by rw [Sym2.eq_swap]; rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr
            (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by rw [Sym2.eq_swap]; rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr
            (Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, by rw [Sym2.eq_swap]; rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr (Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr
            (Finset.mem_image.mpr ⟨3, Finset.mem_univ 3, by rw [Sym2.eq_swap]; rfl⟩)))⟩
      · subst h1; subst h2
        exact ⟨i, (d5cColSet_mem_proved x y t i _).mpr
          (Or.inr (Or.inr (Finset.mem_image.mpr ⟨3, Finset.mem_univ 3, rfl⟩)))⟩

/-- The per-column edge sets partition the graph edge set. -/
theorem d5cColSet_biUnion_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)] :
    Finset.univ.biUnion (d5cColSet x y t ·) =
      (cc5DilutionGraph x y t).edgeFinset := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    exact d5cColSet_subset_proved x y t c hc
  · intro he
    obtain ⟨c, hc⟩ := d5cEdge_cover_proved x y t hx ht e he
    exact ⟨c, hc⟩

/-- The per-column edge sets are pairwise disjoint. -/
theorem d5cColSet_pairwise_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)] :
    Set.PairwiseDisjoint ((Finset.univ :
      Finset (Fin (cc5DilutionColumnCount x y t))) : Set _)
      (d5cColSet x y t ·) := by
  intro c1 _ c2 _ hne
  exact d5cColSet_disjoint_proved x y t hx ht c1 c2 hne

-- Kind-uniformity facts: the rung is a singleton and there are at most four
-- outgoing lanes, regardless of the kind of the column.

/-- The rung set always has exactly one edge, for either column kind. -/
lemma d5cRung_card_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    (d5cRungSet x y t c).card = 1 :=
  Finset.card_singleton _

/-- There are at most four outgoing lanes, for either column kind. -/
lemma d5cOutLane_card_le_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    (d5cOutLaneSet x y t c).card ≤ 4 := by
  show (Finset.univ.image (cc5DilutionLaneEdge x y t c)).card ≤ 4
  calc (Finset.univ.image (cc5DilutionLaneEdge x y t c)).card
      ≤ Finset.univ.card := Finset.card_image_le
    _ = 4 := by simp

-- Boundary pieces and the global decomposition.

/-- Internal boundary contribution of column `c`. -/
noncomputable def d5cBndInternal (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ∩ d5cInternalSet x y t c

/-- Rung boundary contribution of column `c`. -/
noncomputable def d5cBndRung (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ∩ d5cRungSet x y t c

/-- Outgoing-lane boundary contribution of column `c`. -/
noncomputable def d5cBndOutLane (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ∩ d5cOutLaneSet x y t c

lemma d5cBndInternal_mem_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t))
    (e : Sym2 (CC5DilutionVertex x y t)) :
    e ∈ d5cBndInternal x y t c X ↔ e ∈ SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ∧
      e ∈ d5cInternalSet x y t c := by
  simp only [d5cBndInternal, Finset.mem_inter]

lemma d5cBndRung_mem_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t))
    (e : Sym2 (CC5DilutionVertex x y t)) :
    e ∈ d5cBndRung x y t c X ↔ e ∈ SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ∧
      e ∈ d5cRungSet x y t c := by
  simp only [d5cBndRung, Finset.mem_inter]

lemma d5cBndOutLane_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t))
    (e : Sym2 (CC5DilutionVertex x y t)) :
    e ∈ d5cBndOutLane x y t c X ↔ e ∈ SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ∧
      e ∈ d5cOutLaneSet x y t c := by
  simp only [d5cBndOutLane, Finset.mem_inter]

lemma d5cBndInternal_subset_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    d5cBndInternal x y t c X ⊆ d5cInternalSet x y t c := by
  intro e he
  exact (d5cBndInternal_mem_proved x y t c X e).mp he |>.2

lemma d5cBndRung_subset_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    d5cBndRung x y t c X ⊆ d5cRungSet x y t c := by
  intro e he
  exact (d5cBndRung_mem_proved x y t c X e).mp he |>.2

lemma d5cBndOutLane_subset_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    d5cBndOutLane x y t c X ⊆ d5cOutLaneSet x y t c := by
  intro e he
  exact (d5cBndOutLane_mem_proved x y t c X e).mp he |>.2

/-- The three boundary pieces of one column sit inside its column set. -/
lemma d5cBndPiece_subset_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    (d5cBndInternal x y t c X ∪ d5cBndRung x y t c X ∪
      d5cBndOutLane x y t c X) ⊆ d5cColSet x y t c := by
  intro e he
  simp only [d5cBndInternal, d5cBndRung, d5cBndOutLane, Finset.mem_union,
    Finset.mem_inter, d5cColSet, Finset.mem_union] at he ⊢
  tauto

/-- Exact partition of the global boundary into per-column contributions. -/
theorem d5cBoundary_union_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (X : Finset (CC5DilutionVertex x y t)) :
    SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X =
      Finset.univ.biUnion (fun c => d5cBndInternal x y t c X ∪
        d5cBndRung x y t c X ∪ d5cBndOutLane x y t c X) := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro he
    have heE : e ∈ (cc5DilutionGraph x y t).edgeFinset := by
      have he' : e ∈ (cc5DilutionGraph x y t).edgeFinset.filter
          (fun e0 => ∃ u ∈ X, ∃ w ∉ X, e0 = s(u, w)) := he
      exact (Finset.mem_filter.mp he').1
    obtain ⟨c, hc⟩ := d5cEdge_cover_proved x y t hx ht e heE
    refine ⟨c, ?_⟩
    rw [d5cColSet_mem_proved] at hc
    rcases hc with hc | hc | hc
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        ((d5cBndInternal_mem_proved x y t c X e).mpr ⟨he, hc⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        ((d5cBndRung_mem_proved x y t c X e).mpr ⟨he, hc⟩))))
    · exact Finset.mem_union.mpr (Or.inr
        ((d5cBndOutLane_mem_proved x y t c X e).mpr ⟨he, hc⟩))
  · rintro ⟨c, hc⟩
    have hc' : e ∈ d5cBndInternal x y t c X ∪ d5cBndRung x y t c X ∨
        e ∈ d5cBndOutLane x y t c X :=
      Finset.mem_union.mp hc
    rcases hc' with hc' | hc'
    · have hc'' : e ∈ d5cBndInternal x y t c X ∨
          e ∈ d5cBndRung x y t c X :=
        Finset.mem_union.mp hc'
      rcases hc'' with hc'' | hc''
      · exact ((d5cBndInternal_mem_proved x y t c X e).mp hc'').1
      · exact ((d5cBndRung_mem_proved x y t c X e).mp hc'').1
    · exact ((d5cBndOutLane_mem_proved x y t c X e).mp hc').1

/-- Boundary pieces of distinct columns are disjoint. -/
theorem d5cBnd_pairwise_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (X : Finset (CC5DilutionVertex x y t)) :
    Set.PairwiseDisjoint ((Finset.univ :
      Finset (Fin (cc5DilutionColumnCount x y t))) : Set _)
      (fun c => d5cBndInternal x y t c X ∪ d5cBndRung x y t c X ∪
        d5cBndOutLane x y t c X) := by
  intro c1 _ c2 _ hne
  exact (d5cColSet_disjoint_proved x y t hx ht c1 c2 hne).mono
    (d5cBndPiece_subset_proved x y t c1 X)
    (d5cBndPiece_subset_proved x y t c2 X)

/-- The three boundary pieces within one column are pairwise disjoint. -/
theorem d5cBnd_within_disjoint_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    Disjoint (d5cBndInternal x y t c X) (d5cBndRung x y t c X) ∧
    Disjoint (d5cBndInternal x y t c X) (d5cBndOutLane x y t c X) ∧
    Disjoint (d5cBndRung x y t c X) (d5cBndOutLane x y t c X) := by
  have hIR := d5cDisjoint_internal_rung_same_proved x y t c
  have hIL := d5cDisjoint_internal_lane_same_proved x y t hx ht c
  have hRL := d5cDisjoint_rung_lane_same_proved x y t hx ht c
  have sI := d5cBndInternal_subset_proved x y t c X
  have sR := d5cBndRung_subset_proved x y t c X
  have sO := d5cBndOutLane_subset_proved x y t c X
  show Disjoint (_ ∩ _) (_ ∩ _) ∧ Disjoint (_ ∩ _) (_ ∩ _) ∧
    Disjoint (_ ∩ _) (_ ∩ _)
  exact ⟨hIR.mono sI sR, hIL.mono sI sO, hRL.mono sR sO⟩

/-- The boundary cardinality is the sum of per-column contributions. -/
theorem d5cBnd_card_sum_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (X : Finset (CC5DilutionVertex x y t)) :
    (SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X).card =
      ∑ c : Fin (cc5DilutionColumnCount x y t),
        ((d5cBndInternal x y t c X).card + (d5cBndRung x y t c X).card +
          (d5cBndOutLane x y t c X).card) := by
  rw [d5cBoundary_union_proved x y t hx ht X,
    Finset.card_biUnion (d5cBnd_pairwise_proved x y t hx ht X)]
  apply Finset.sum_congr rfl
  intro c _
  have hw := d5cBnd_within_disjoint_proved x y t hx ht c X
  rw [Finset.card_union_of_disjoint
    (Finset.disjoint_union_left.mpr ⟨hw.2.1, hw.2.2⟩),
    Finset.card_union_of_disjoint hw.1]










open Finset SimpleGraph

/-!
# D5C-02: mixed shore states and reflection for the CC5 dilution

For the dilution graph `cc5DilutionGraph x y t`, a global shore `X` is
reflected to finite local data at every column `c`:

- a shore state `d5cSReflect x y t c X` recording the per-side shore
  counts `nA`/`nB` and the per-side terminal signatures `sigA`/`sigB`;
- a certified transition `d5cSReflectTrans x y t c X` recording the
  rung-cut bit and the four lane-cut bits toward the next column.

Everything is uniform over active and neutral column kinds: side sizes
are `25` (active) and `7` (neutral), and all terminal maps go through
the kind-polymorphic `cc5DilutionTerminal`.

Main results (names ending in `_proved`):

- `d5cSReflect_admissible_proved`: every global shore induces an
  admissible local state;
- `d5cSReflect_mem_proved`: the reflected state lies in the explicit
  finite enumeration `d5cSStateSpace k`;
- `d5cSSize_eq_proved`: exact local-size identity
  `size = nA + nB`;
- `d5cSGlobalSize_proved`: the global shore size is the sum of local
  sizes;
- `d5cSTrans_certified_proved`: every column induces a certified
  transition;
- `d5cSLaneCut_sig_proved` / `d5cSRungCut_sig_proved`: the cut bits of
  an adjacent pair `(c, next c)` agree with the reflected signatures;
- `d5cSBndRung_card_proved` / `d5cSBndOutLane_card_proved`:
  boundary-piece cardinalities equal the cut-bit counts;
- `d5cSTransCost_eq_proved`: exact transition-cost identity;
- `d5cSCost_telescope_proved`: the global boundary telescopes into
  internal parts plus transition costs (the internal part is an
  abstract summand here, so this stays independent of D5C-01).
-/

-- Section 1: column geometry, uniform over column kinds.

/-- Vertices on one side of a dilution column: 25 for active, 7 for
neutral columns. -/
def d5cSideCard_proved : CC5DilutionKind → Nat
  | .active => 25
  | .neutral => 7

lemma d5cSLocalCard_proved (k : CC5DilutionKind) :
    Fintype.card (cc5DilutionLocalVertex k) = d5cSideCard_proved k := by
  cases k <;> simp [d5cSideCard_proved, cc5DilutionLocalVertex]

/-- Global vertices on side `side` of column `c`. -/
def d5cSColSideVerts (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) :
    Finset (CC5DilutionVertex x y t) :=
  Finset.univ.image (cc5DilutionLocalEmbedding x y t c side)

/-- All global vertices of column `c` (both sides). -/
def d5cSColVerts (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Finset (CC5DilutionVertex x y t) :=
  d5cSColSideVerts x y t c .A ∪ d5cSColSideVerts x y t c .B

lemma d5cSSideVerts_mem_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (v : CC5DilutionVertex x y t) :
    v ∈ d5cSColSideVerts x y t c side ↔
      ∃ u, cc5DilutionLocalEmbedding x y t c side u = v := by
  simp [d5cSColSideVerts]

lemma d5cSSideVerts_card_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) :
    (d5cSColSideVerts x y t c side).card =
      d5cSideCard_proved (cc5DilutionWord x y t c) := by
  rw [show d5cSColSideVerts x y t c side =
      Finset.univ.image (cc5DilutionLocalEmbedding x y t c side) from rfl,
    Finset.card_image_of_injective _
      (cc5DilutionLocalEmbedding x y t c side).injective,
    Finset.card_univ, d5cSLocalCard_proved]

lemma d5cSSideVerts_col_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (v : CC5DilutionVertex x y t)
    (hv : v ∈ d5cSColSideVerts x y t c side) : v.1 = c := by
  rw [d5cSSideVerts_mem_proved] at hv
  obtain ⟨u, rfl⟩ := hv
  rfl

/-- The two sides of one column are disjoint. -/
lemma d5cSSides_disjoint_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Disjoint (d5cSColSideVerts x y t c .A)
      (d5cSColSideVerts x y t c .B) := by
  rw [Finset.disjoint_left]
  intro v hA hB
  rw [d5cSSideVerts_mem_proved] at hA hB
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨w, hw⟩ := hB
  have hside := congrArg (fun z : CC5DilutionVertex x y t => z.2.1) hw
  have hBA : CC5Side.B = CC5Side.A := hside
  exact absurd hBA (by decide)

/-- A paired column has twice the side size. -/
lemma d5cSColVerts_card_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    (d5cSColVerts x y t c).card =
      2 * d5cSideCard_proved (cc5DilutionWord x y t c) := by
  rw [d5cSColVerts,
    Finset.card_union_of_disjoint (d5cSSides_disjoint_proved x y t c),
    d5cSSideVerts_card_proved, d5cSSideVerts_card_proved, two_mul]

/-- Every global vertex lies in its own column set. -/
lemma d5cSColVerts_cover_proved (x y t : Nat)
    (v : CC5DilutionVertex x y t) :
    v ∈ d5cSColVerts x y t v.1 := by
  obtain ⟨c, side, u⟩ := v
  show (⟨c, side, u⟩ : CC5DilutionVertex x y t) ∈
    d5cSColVerts x y t (⟨c, side, u⟩ : CC5DilutionVertex x y t).1
  rw [show (⟨c, side, u⟩ : CC5DilutionVertex x y t).1 = c from rfl]
  cases side with
  | A =>
      rw [d5cSColVerts, Finset.mem_union]
      exact Or.inl ((d5cSSideVerts_mem_proved x y t c .A _).mpr ⟨u, rfl⟩)
  | B =>
      rw [d5cSColVerts, Finset.mem_union]
      exact Or.inr ((d5cSSideVerts_mem_proved x y t c .B _).mpr ⟨u, rfl⟩)

/-- Column vertex sets of distinct columns are disjoint. -/
lemma d5cSColVerts_disjoint_proved (x y t : Nat)
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hne : c1 ≠ c2) :
    Disjoint (d5cSColVerts x y t c1) (d5cSColVerts x y t c2) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [d5cSColVerts, Finset.mem_union] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    exact hne ((d5cSSideVerts_col_proved x y t _ _ _ h1).symm.trans
      (d5cSSideVerts_col_proved x y t _ _ _ h2))

-- Section 2: finite local shore states and reflection.

/-- Finite local shore state of one paired dilution column: per-side
shore counts plus per-side terminal signatures. The counts are bounded
by the side size through `d5cSAdmissible`, so each kind admits only
finitely many states (see `d5cSStateSpace`). -/
structure D5CShoreState where
  nA : Nat
  nB : Nat
  sigA : Finset DTerminal
  sigB : Finset DTerminal
deriving DecidableEq

/-- Reflection of a global shore to the local state at column `c`. -/
def d5cSReflect (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) : D5CShoreState where
  nA := (d5cSColSideVerts x y t c .A ∩ X).card
  nB := (d5cSColSideVerts x y t c .B ∩ X).card
  sigA := Finset.univ.filter (fun s =>
    (⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) s⟩ :
      CC5DilutionVertex x y t) ∈ X)
  sigB := Finset.univ.filter (fun s =>
    (⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) s⟩ :
      CC5DilutionVertex x y t) ∈ X)

lemma d5cSSigA_mem_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) (s : DTerminal) :
    s ∈ (d5cSReflect x y t c X).sigA ↔
      (⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) s⟩ :
        CC5DilutionVertex x y t) ∈ X := by
  simp [d5cSReflect]

lemma d5cSSigB_mem_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) (s : DTerminal) :
    s ∈ (d5cSReflect x y t c X).sigB ↔
      (⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) s⟩ :
        CC5DilutionVertex x y t) ∈ X := by
  simp [d5cSReflect]

/-- Admissibility: both side counts fit in the side size of kind `k`. -/
def d5cSAdmissible (k : CC5DilutionKind) (st : D5CShoreState) : Prop :=
  st.nA ≤ d5cSideCard_proved k ∧ st.nB ≤ d5cSideCard_proved k

/-- Every global shore induces an admissible local state. -/
theorem d5cSReflect_admissible_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) (k : CC5DilutionKind)
    (hk : cc5DilutionWord x y t c = k) :
    d5cSAdmissible k (d5cSReflect x y t c X) := by
  subst hk
  constructor
  · show (d5cSColSideVerts x y t c .A ∩ X).card ≤ _
    calc (d5cSColSideVerts x y t c .A ∩ X).card
        ≤ (d5cSColSideVerts x y t c .A).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ = d5cSideCard_proved (cc5DilutionWord x y t c) :=
          d5cSSideVerts_card_proved x y t c .A
  · show (d5cSColSideVerts x y t c .B ∩ X).card ≤ _
    calc (d5cSColSideVerts x y t c .B ∩ X).card
        ≤ (d5cSColSideVerts x y t c .B).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ = d5cSideCard_proved (cc5DilutionWord x y t c) :=
          d5cSSideVerts_card_proved x y t c .B

/-- Explicit finite enumeration of all admissible states of kind `k`. -/
def d5cSStateSpace (k : CC5DilutionKind) : Finset D5CShoreState :=
  ((Finset.range (d5cSideCard_proved k + 1) ×ˢ
    Finset.range (d5cSideCard_proved k + 1)) ×ˢ
    (Finset.univ.powerset ×ˢ Finset.univ.powerset)).image
    (fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩)

/-- The reflected state always lies in the finite state space. -/
theorem d5cSReflect_mem_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) (k : CC5DilutionKind)
    (hk : cc5DilutionWord x y t c = k) :
    d5cSReflect x y t c X ∈ d5cSStateSpace k := by
  have hadm := d5cSReflect_admissible_proved x y t c X k hk
  subst hk
  unfold d5cSAdmissible at hadm
  rw [d5cSStateSpace, Finset.mem_image]
  refine ⟨⟨((d5cSReflect x y t c X).nA, (d5cSReflect x y t c X).nB),
    ((d5cSReflect x y t c X).sigA, (d5cSReflect x y t c X).sigB)⟩, ?_, rfl⟩
  rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.mem_range]
    show (d5cSReflect x y t c X).nA <
      d5cSideCard_proved (cc5DilutionWord x y t c) + 1
    omega
  · rw [Finset.mem_range]
    show (d5cSReflect x y t c X).nB <
      d5cSideCard_proved (cc5DilutionWord x y t c) + 1
    omega
  · rw [Finset.mem_powerset]
    exact Finset.subset_univ _
  · rw [Finset.mem_powerset]
    exact Finset.subset_univ _

/-- Read a side signature out of a state. -/
def d5cSSigGet (st : D5CShoreState) (side : CC5Side) : Finset DTerminal :=
  match side with
  | .A => st.sigA
  | .B => st.sigB

-- Section 3: exact local-size and global-size identities.

/-- Local shore size: vertices of column `c` lying in `X`. -/
def d5cSSize (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) : Nat :=
  (d5cSColVerts x y t c ∩ X).card

/-- Exact local-size identity: the column shore size splits into the
two reflected side counts. -/
theorem d5cSSize_eq_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    d5cSSize x y t c X =
      (d5cSReflect x y t c X).nA + (d5cSReflect x y t c X).nB := by
  have hdisj : Disjoint (d5cSColSideVerts x y t c .A ∩ X)
      (d5cSColSideVerts x y t c .B ∩ X) :=
    (d5cSSides_disjoint_proved x y t c).mono
      Finset.inter_subset_left Finset.inter_subset_left
  rw [d5cSSize, d5cSColVerts, Finset.union_inter_distrib_right,
    Finset.card_union_of_disjoint hdisj]
  rfl

/-- Exact global-size identity: the shore size is the sum of the local
shore sizes over all columns. -/
theorem d5cSGlobalSize_proved (x y t : Nat)
    (X : Finset (CC5DilutionVertex x y t)) :
    X.card = ∑ c : Fin (cc5DilutionColumnCount x y t), d5cSSize x y t c X := by
  have hunion : X =
      Finset.univ.biUnion (fun c => d5cSColVerts x y t c ∩ X) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hv
      exact ⟨v.1, d5cSColVerts_cover_proved x y t v, hv⟩
    · rintro ⟨c, hc, hv⟩
      exact hv
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin (cc5DilutionColumnCount x y t))) : Set _)
      (fun c => d5cSColVerts x y t c ∩ X) := by
    intro c1 _ c2 _ hne
    exact (d5cSColVerts_disjoint_proved x y t c1 c2 hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  conv_lhs => rw [hunion]
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rfl

-- Section 4: lane/rung endpoints and cut predicates.

/-- Tail (side, terminal) signature of each outgoing lane. -/
def d5cSLaneTailSig : Fin 4 → CC5Side × DTerminal
  | 0 => (.A, .u)
  | 1 => (.A, .v)
  | 2 => (.B, .y)
  | 3 => (.B, .u)

/-- Head (side, terminal) signature of each outgoing lane. -/
def d5cSLaneHeadSig : Fin 4 → CC5Side × DTerminal
  | 0 => (.B, .v)
  | 1 => (.B, .x)
  | 2 => (.A, .x)
  | 3 => (.A, .y)

lemma d5cSLaneTailSig_injective_proved :
    Function.Injective d5cSLaneTailSig := by decide

lemma d5cSLaneHeadSig_injective_proved :
    Function.Injective d5cSLaneHeadSig := by decide

/-- Tail vertex of lane `l` at column `c` (in column `c`). -/
def d5cSLaneTail (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    CC5DilutionVertex x y t :=
  ⟨c, (d5cSLaneTailSig l).1,
    cc5DilutionTerminal (cc5DilutionWord x y t c) (d5cSLaneTailSig l).2⟩

/-- Head vertex of lane `l` at column `c` (in the next column). -/
def d5cSLaneHead (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    CC5DilutionVertex x y t :=
  let nxt := cc5DilutionNext x y t c
  ⟨nxt, (d5cSLaneHeadSig l).1,
    cc5DilutionTerminal (cc5DilutionWord x y t nxt) (d5cSLaneHeadSig l).2⟩

/-- Tail and head reassemble the outgoing lane edge. -/
lemma d5cSLaneEdge_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    s(d5cSLaneTail x y t c l, d5cSLaneHead x y t c l) =
      cc5DilutionLaneEdge x y t c l := by
  fin_cases l <;>
    dsimp [d5cSLaneTail, d5cSLaneHead, d5cSLaneTailSig,
      d5cSLaneHeadSig, cc5DilutionLaneEdge]

lemma d5cSLaneTail_col_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    (d5cSLaneTail x y t c l).1 = c := rfl

lemma d5cSLaneHead_col_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    (d5cSLaneHead x y t c l).1 = cc5DilutionNext x y t c := rfl

/-- Lane tails at one column are pairwise distinct. -/
lemma d5cSLaneTail_injective_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Function.Injective (d5cSLaneTail x y t c) := by
  intro l1 l2 h
  have hp12 : ((d5cSLaneTailSig l1).1,
        cc5DilutionTerminal (cc5DilutionWord x y t c) (d5cSLaneTailSig l1).2) =
      ((d5cSLaneTailSig l2).1,
        cc5DilutionTerminal (cc5DilutionWord x y t c) (d5cSLaneTailSig l2).2) :=
    eq_of_heq (PSigma.mk.inj h).2
  have hfst := congrArg Prod.fst hp12
  have hsnd := congrArg Prod.snd hp12
  have hsnd' : cc5DilutionTerminal (cc5DilutionWord x y t c)
        (d5cSLaneTailSig l1).2 =
      cc5DilutionTerminal (cc5DilutionWord x y t c)
        (d5cSLaneTailSig l2).2 := hsnd
  rw [cc5DilutionTerminal_eq_iff] at hsnd'
  have hsig : d5cSLaneTailSig l1 = d5cSLaneTailSig l2 :=
    Prod.ext hfst hsnd'
  exact d5cSLaneTailSig_injective_proved hsig

/-- Under the paper hypotheses there are at least four columns. -/
lemma d5cSN_ge_four_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    4 ≤ cc5DilutionColumnCount x y t := by
  have h1 : 4 * 1 * 1 ≤ 4 * t * x :=
    Nat.mul_le_mul (Nat.mul_le_mul le_rfl ht) hx
  dsimp [cc5DilutionColumnCount]
  omega

/-- The cyclic successor never fixes a column. -/
lemma d5cSNext_ne_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionNext x y t c ≠ c := by
  intro hcon
  have hN := d5cSN_ge_four_proved x y t hx ht
  have hlt : c.val < cc5DilutionColumnCount x y t := c.2
  have hval : (c.val + 1) % cc5DilutionColumnCount x y t = c.val := by
    have h := congrArg Fin.val hcon
    rwa [show (cc5DilutionNext x y t c).val =
      (c.val + 1) % cc5DilutionColumnCount x y t from rfl] at h
  by_cases h : c.val + 1 < cc5DilutionColumnCount x y t
  · rw [Nat.mod_eq_of_lt h] at hval; omega
  · have hmN : c.val + 1 = cc5DilutionColumnCount x y t := by omega
    have h0 : (c.val + 1) % cc5DilutionColumnCount x y t = 0 := by
      rw [hmN]; exact Nat.mod_self _
    omega

/-- Outgoing lane edges at one column are pairwise distinct. -/
lemma d5cSLane_injective_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Function.Injective (cc5DilutionLaneEdge x y t c) := by
  have hne := d5cSNext_ne_proved x y t hx ht c
  intro l1 l2 heq
  have hmem : d5cSLaneTail x y t c l1 ∈ cc5DilutionLaneEdge x y t c l2 := by
    rw [← heq, ← d5cSLaneEdge_proved]
    exact Sym2.mem_iff.mpr (Or.inl rfl)
  rw [← d5cSLaneEdge_proved] at hmem
  rw [Sym2.mem_iff] at hmem
  rcases hmem with h | h
  · exact d5cSLaneTail_injective_proved x y t c h
  · exfalso
    have hc1 := d5cSLaneTail_col_proved x y t c l1
    have hc2 := d5cSLaneHead_col_proved x y t c l2
    rw [h] at hc1
    rw [hc2] at hc1
    exact hne hc1

/-- Rung tail vertex of column `c` (side A, terminal `w`). -/
def d5cSRungTail (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) : CC5DilutionVertex x y t :=
  ⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩

/-- Rung head vertex of column `c` (side B, terminal `w`). -/
def d5cSRungHead (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) : CC5DilutionVertex x y t :=
  ⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩

/-- Tail and head reassemble the rung edge. -/
lemma d5cSRungEdge_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    s(d5cSRungTail x y t c, d5cSRungHead x y t c) =
      cc5DilutionRungEdge x y t c := rfl

/-- The rung edge is a graph edge. -/
lemma d5cSRung_mem_edge_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionRungEdge x y t c ∈ (cc5DilutionGraph x y t).edgeFinset := by
  dsimp only [cc5DilutionRungEdge]
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr ⟨c, Or.inl ⟨rfl, rfl⟩⟩)⟩
  intro hcon
  have hside : CC5Side.A = CC5Side.B := cc5DilutionSide_eq_of_eq hcon
  exact absurd hside (by decide)

/-- Every outgoing lane edge is a graph edge. -/
lemma d5cSLane_mem_edge_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    cc5DilutionLaneEdge x y t c l ∈ (cc5DilutionGraph x y t).edgeFinset := by
  fin_cases l <;> dsimp [cc5DilutionLaneEdge] <;>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
  · refine ⟨?_, Or.inl (Or.inr ⟨c, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)⟩
    intro hcon
    have hside : CC5Side.A = CC5Side.B := cc5DilutionSide_eq_of_eq hcon
    exact absurd hside (by decide)
  · refine ⟨?_, Or.inl (Or.inr ⟨c,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩)⟩
    intro hcon
    have hside : CC5Side.A = CC5Side.B := cc5DilutionSide_eq_of_eq hcon
    exact absurd hside (by decide)
  · refine ⟨?_, Or.inl (Or.inr ⟨c,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩)⟩
    intro hcon
    have hside : CC5Side.B = CC5Side.A := cc5DilutionSide_eq_of_eq hcon
    exact absurd hside (by decide)
  · refine ⟨?_, Or.inl (Or.inr ⟨c,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))⟩)⟩
    intro hcon
    have hside : CC5Side.B = CC5Side.A := cc5DilutionSide_eq_of_eq hcon
    exact absurd hside (by decide)

/-- The rung of `c` is cut by `X`: exactly one rung endpoint lies in `X`. -/
def d5cSRungCutP (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) : Prop :=
  (d5cSRungTail x y t c ∈ X) ≠ (d5cSRungHead x y t c ∈ X)

/-- Lane `l` of `c` is cut by `X`: exactly one lane endpoint lies in `X`. -/
def d5cSLaneCutP (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) (l : Fin 4) : Prop :=
  (d5cSLaneTail x y t c l ∈ X) ≠ (d5cSLaneHead x y t c l ∈ X)

instance d5cSRungCutP_decidable (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    Decidable (d5cSRungCutP x y t c X) := by
  unfold d5cSRungCutP
  infer_instance

instance d5cSLaneCutP_decidable (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) (l : Fin 4) :
    Decidable (d5cSLaneCutP x y t c X l) := by
  unfold d5cSLaneCutP
  infer_instance

/-- A graph edge lies in the shore boundary iff exactly one endpoint
lies in the shore. -/
lemma d5cSBoundary_of_edge_proved (x y t : Nat)
    (e : Sym2 (CC5DilutionVertex x y t))
    (a b : CC5DilutionVertex x y t)
    (X : Finset (CC5DilutionVertex x y t))
    (hedge : e ∈ (cc5DilutionGraph x y t).edgeFinset)
    (hab : e = s(a, b)) :
    e ∈ SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ↔ (a ∈ X) ≠ (b ∈ X) := by
  simp only [SimpleGraph.edgeBoundary, Finset.mem_filter]
  constructor
  · rintro ⟨-, u, hu, w, hw, heq⟩
    have hsym : s(u, w) = s(a, b) := heq.symm.trans hab
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hu, hw]
    · simp [hu, hw]
  · intro hcut
    by_cases ha : a ∈ X
    · have hb : b ∉ X := fun h =>
        hcut (propext ⟨fun _ => h, fun _ => ha⟩)
      exact ⟨hedge, a, ha, b, hb, hab⟩
    · by_cases hb : b ∈ X
      · exact ⟨hedge, b, hb, a, ha, by rw [hab, Sym2.eq_swap]⟩
      · exact absurd
          (propext ⟨fun hP => absurd hP ha, fun hQ => absurd hQ hb⟩) hcut

-- Section 5: boundary pieces and exact transition-cost identities.

/-- Rung boundary contribution of column `c`. -/
noncomputable def d5cSBndRung (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ∩ {cc5DilutionRungEdge x y t c}

/-- Outgoing-lane boundary contribution of column `c`. -/
noncomputable def d5cSBndOutLane (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ∩
    Finset.univ.image (cc5DilutionLaneEdge x y t c)

/-- The rung boundary piece has size one iff the rung is cut. -/
theorem d5cSBndRung_card_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    (d5cSBndRung x y t c X).card =
      if d5cSRungCutP x y t c X then 1 else 0 := by
  have hmem : ∀ e, e ∈ d5cSBndRung x y t c X ↔
      e = cc5DilutionRungEdge x y t c ∧
        cc5DilutionRungEdge x y t c ∈ SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X := by
    intro e
    simp only [d5cSBndRung, Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, rfl⟩
      exact ⟨rfl, hb⟩
    · rintro ⟨rfl, hb⟩
      exact ⟨hb, rfl⟩
  have hedge : s(d5cSRungTail x y t c, d5cSRungHead x y t c) ∈
      (cc5DilutionGraph x y t).edgeFinset := by
    rw [d5cSRungEdge_proved]
    exact d5cSRung_mem_edge_proved x y t c
  have hcut : s(d5cSRungTail x y t c, d5cSRungHead x y t c) ∈
        SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ↔ d5cSRungCutP x y t c X :=
    d5cSBoundary_of_edge_proved x y t _ _ _ X hedge rfl
  have hcutE : cc5DilutionRungEdge x y t c ∈
        SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ↔ d5cSRungCutP x y t c X := by
    rw [← d5cSRungEdge_proved x y t c]
    exact hcut
  by_cases h : d5cSRungCutP x y t c X
  · rw [ite_eq_left h]
    have hb := hcutE.mpr h
    have hset : d5cSBndRung x y t c X = {cc5DilutionRungEdge x y t c} := by
      ext e
      simp only [hmem, Finset.mem_singleton]
      exact ⟨fun ⟨he, _⟩ => he, fun he => ⟨he, he ▸ hb⟩⟩
    rw [hset, Finset.card_singleton]
  · rw [ite_eq_right h]
    have hnb : cc5DilutionRungEdge x y t c ∉
        SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X :=
      fun hb => h (hcutE.mp hb)
    have hset : d5cSBndRung x y t c X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [hmem] at he
      obtain ⟨rfl, hb⟩ := he
      exact hnb hb
    rw [hset, Finset.card_empty]

/-- The outgoing-lane boundary piece counts exactly the cut lanes. -/
theorem d5cSBndOutLane_card_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    (d5cSBndOutLane x y t c X).card =
      (Finset.univ.filter (fun l => d5cSLaneCutP x y t c X l)).card := by
  have himg : d5cSBndOutLane x y t c X =
      (Finset.univ.filter (fun l =>
        cc5DilutionLaneEdge x y t c l ∈
          SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X)).image
        (cc5DilutionLaneEdge x y t c) := by
    ext e
    simp only [d5cSBndOutLane, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨hb, l, _, rfl⟩
      exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hb⟩, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨(Finset.mem_filter.mp hl).2, l, Finset.mem_univ l, rfl⟩
  have hiff : ∀ l : Fin 4, cc5DilutionLaneEdge x y t c l ∈
        SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ↔ d5cSLaneCutP x y t c X l := by
    intro l
    have hedge : s(d5cSLaneTail x y t c l, d5cSLaneHead x y t c l) ∈
        (cc5DilutionGraph x y t).edgeFinset := by
      rw [d5cSLaneEdge_proved]
      exact d5cSLane_mem_edge_proved x y t c l
    have hcut : s(d5cSLaneTail x y t c l, d5cSLaneHead x y t c l) ∈
          SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ↔
          d5cSLaneCutP x y t c X l :=
      d5cSBoundary_of_edge_proved x y t _ _ _ X hedge rfl
    rw [← d5cSLaneEdge_proved x y t c l]
    exact hcut
  have hfilter : Finset.univ.filter (fun l =>
        cc5DilutionLaneEdge x y t c l ∈
          SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X) =
      Finset.univ.filter (fun l => d5cSLaneCutP x y t c X l) :=
    Finset.filter_congr (fun l _ => hiff l)
  rw [himg, hfilter,
    Finset.card_image_of_injective _ (d5cSLane_injective_proved x y t hx ht c)]

/-- Local transition cost at column `c`: rung cut plus cut-lane count. -/
def d5cSTransCost (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) : Nat :=
  (if d5cSRungCutP x y t c X then 1 else 0) +
    (Finset.univ.filter (fun l => d5cSLaneCutP x y t c X l)).card

/-- Exact transition-cost identity: the local cost is the sum of the
rung and outgoing-lane boundary-piece cardinalities. -/
theorem d5cSTransCost_eq_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    d5cSTransCost x y t c X =
      (d5cSBndRung x y t c X).card + (d5cSBndOutLane x y t c X).card := by
  rw [d5cSTransCost, d5cSBndRung_card_proved,
    d5cSBndOutLane_card_proved x y t hx ht]

-- Section 6: certified transitions and adjacent-pair reflection.

/-- Certified local transition: Boolean lane-cut vector plus rung-cut bit. -/
structure D5CShoreTrans where
  laneCut : Fin 4 → Bool
  rungCut : Bool
deriving DecidableEq

/-- Reflection of a global shore to a local transition at `c`. -/
def d5cSReflectTrans (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) : D5CShoreTrans where
  laneCut := fun l => decide (d5cSLaneCutP x y t c X l)
  rungCut := decide (d5cSRungCutP x y t c X)

/-- A transition is certified at `c` for `X` when its bits agree with
the rung/lane cut predicates. -/
def d5cSTransCertified (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) (tr : D5CShoreTrans) : Prop :=
  (∀ l, tr.laneCut l = decide (d5cSLaneCutP x y t c X l)) ∧
    tr.rungCut = decide (d5cSRungCutP x y t c X)

/-- Every global shore induces a certified transition at every column. -/
theorem d5cSTrans_certified_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    d5cSTransCertified x y t c X (d5cSReflectTrans x y t c X) :=
  ⟨fun _ => rfl, rfl⟩

/-- The lane-cut bit of an adjacent pair `(c, next c)` is the xor of
the reflected tail/head signature bits. -/
theorem d5cSLaneCut_sig_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) (l : Fin 4) :
    d5cSLaneCutP x y t c X l ↔
      ((d5cSLaneTailSig l).2 ∈
        d5cSSigGet (d5cSReflect x y t c X) (d5cSLaneTailSig l).1) ≠
      ((d5cSLaneHeadSig l).2 ∈
        d5cSSigGet (d5cSReflect x y t (cc5DilutionNext x y t c) X)
          (d5cSLaneHeadSig l).1) := by
  fin_cases l <;>
    simp [d5cSLaneCutP, d5cSLaneTail, d5cSLaneHead, d5cSLaneTailSig,
      d5cSLaneHeadSig, d5cSReflect, d5cSSigGet]

/-- The rung-cut bit is the xor of the reflected `w` signature bits on
the two sides of the same column. -/
theorem d5cSRungCut_sig_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    d5cSRungCutP x y t c X ↔
      (.w ∈ d5cSSigGet (d5cSReflect x y t c X) .A) ≠
      (.w ∈ d5cSSigGet (d5cSReflect x y t c X) .B) := by
  simp [d5cSRungCutP, d5cSRungTail, d5cSRungHead, d5cSReflect, d5cSSigGet]

-- Section 7: cost telescope for the global walk assembly.

/-- The global boundary telescopes into an abstract internal summand
plus the reflected transition costs. D5C-04 supplies `F` (internal
pieces) and the boundary-sum hypothesis; the D5C-01 partition is used
only through that hypothesis, keeping this task independent. -/
theorem d5cSCost_telescope_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (X : Finset (CC5DilutionVertex x y t))
    (F : Fin (cc5DilutionColumnCount x y t) → Nat)
    (hsum : (SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X).card =
      ∑ c, (F c + (d5cSBndRung x y t c X).card +
        (d5cSBndOutLane x y t c X).card)) :
    (SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X).card =
      ∑ c, F c + ∑ c, d5cSTransCost x y t c X := by
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [d5cSTransCost_eq_proved x y t hx ht c X, Nat.add_assoc]














end SnarkBounds
