module

public import SnarkBounds.CC5AttainingTables
public import Cubic.Matching.External.Edmonds

@[expose] public section


/-! CC5 charged-column partition and restricted-state summation.

The concrete charged-column foundations and generic summation theorem are
kept here. The global CC5 lower-bound theorem is intentionally not stated.
-/

namespace SnarkBounds

open Finset SimpleGraph


open Finset SimpleGraph

/-!
# D5L-01: charged-column partition for the CC5 dilution

This file defines the full charged edge set of one dilution column and proves
that these sets partition the edge set of `cc5DilutionGraph x y t`.

For a column `c`, the charged set consists of:

- the internal `A`-side edges (image of the local edge set),
- the internal `B`-side edges,
- the `w` rung edge joining the two sides inside `c`,
- the four outgoing lanes `cc5DilutionLaneEdge x y t c l`.

The definition is uniform over the column kind: the internal parts use the
local graph `cc5DilutionLocalGraph (cc5DilutionWord x y t c)`, so no case split
is needed for coverage or disjointness.  Separate active/neutral membership
lemmas keep the local types (`DVertexCC5` with `cc5DilutionActiveCast`, and
`NVertexCC5` with `cc5DilutionNeutralCast`) explicit; they are used to show
that every phase-restricted column set `cc5DilutionColEdges x y t c j` sits
inside the full charged set.

Main results (all suffixed `_proved`):

- `cc5D5LChargedCol_endpoints_proved`: every endpoint of a charged edge of `c`
  lies in column `c` or in `cc5DilutionNext x y t c`.
- `cc5D5LOwn_mem_proved`: every charged edge of `c` has an endpoint in `c`.
- `cc5D5LChargedCol_cover_proved`: the charged sets cover the graph edge set.
- `cc5D5LChargedCol_disjoint_proved`: charged sets of distinct columns are
  disjoint.

The endpoint analysis reuses the canonical classification:
`realizeActiveEdge_endpoints`, `realizeNeutralEdge_endpoints` (same
internal/rung/lane shapes) and `cc5DilutionColEdges_endpoints` (phase correspondence).
This task never cites the canonical uncovered lower bound or its defect
wrapper.
-/

/-- Uniform embedding of a local column vertex into the global dilution graph. -/
def cc5D5LLocalEmb_proved (x y t : Nat) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (u : cc5DilutionLocalVertex (cc5DilutionWord x y t c)) :
    CC5DilutionVertex x y t :=
  ⟨c, side, u⟩

/-- Internal charged edges on one side of column `c`: the image of the local
edge set under the side embedding.  On active columns this is the image of
`dInternalEdges`; on neutral columns the image of `nInternalEdges` (see the
explicit membership lemmas below). -/
noncomputable def cc5D5LInternalSide_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  ((cc5DilutionLocalGraph (cc5DilutionWord x y t c)).edgeFinset).image
    (fun e => e.map (cc5D5LLocalEmb_proved x y t c side))

/-- The four outgoing lanes of column `c`, indexed by `Fin 4`. -/
def cc5D5LChargedLanes_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  Finset.univ.image (cc5DilutionLaneEdge x y t c)

/-- Full charged edge set of dilution column `c`: internal `A` edges,
internal `B` edges, the `w` rung, and the four outgoing lanes. -/
noncomputable def cc5D5LChargedCol_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  (cc5D5LInternalSide_proved x y t c .A) ∪ (cc5D5LInternalSide_proved x y t c .B) ∪
    {cc5DilutionRungEdge x y t c} ∪ (cc5D5LChargedLanes_proved x y t c)

/-- Uniform internal membership: a local edge maps into the side image. -/
lemma cc5D5LInternalSide_mem_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (u v : cc5DilutionLocalVertex (cc5DilutionWord x y t c))
    (huv : s(u, v) ∈ (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).edgeFinset) :
    s(cc5D5LLocalEmb_proved x y t c side u,
      cc5D5LLocalEmb_proved x y t c side v) ∈
      cc5D5LInternalSide_proved x y t c side := by
  unfold cc5D5LInternalSide_proved
  rw [Finset.mem_image]
  exact ⟨s(u, v), huv, rfl⟩

/-- Explicit active local type: `dInternalEdges` transported by
`cc5DilutionActiveCast` land in the side image. -/
lemma cc5D5LInternalSide_mem_of_active_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (side : CC5Side)
    (a b : DVertexCC5) (hab : s(a, b) ∈ dInternalEdges) :
    s((⟨c, side, cc5DilutionActiveCast hk a⟩ : CC5DilutionVertex x y t),
      (⟨c, side, cc5DilutionActiveCast hk b⟩ : CC5DilutionVertex x y t)) ∈
      cc5D5LInternalSide_proved x y t c side := by
  have hadj : dGraph.Adj a b := by
    rw [dGraph_adj_iff]
    exact hab
  have hadj' : (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).Adj
      (cc5DilutionActiveCast hk a) (cc5DilutionActiveCast hk b) :=
    cc5DilutionActiveCast_adj hk hadj
  have hmem : s(cc5DilutionActiveCast hk a, cc5DilutionActiveCast hk b) ∈
      (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet]
    exact hadj'
  exact cc5D5LInternalSide_mem_proved x y t c side _ _ hmem

/-- Explicit neutral local type: `nInternalEdges` transported by
`cc5DilutionNeutralCast` land in the side image. -/
lemma cc5D5LInternalSide_mem_of_neutral_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .neutral) (side : CC5Side)
    (a b : NVertexCC5) (hab : s(a, b) ∈ nInternalEdges) :
    s((⟨c, side, cc5DilutionNeutralCast hk a⟩ : CC5DilutionVertex x y t),
      (⟨c, side, cc5DilutionNeutralCast hk b⟩ : CC5DilutionVertex x y t)) ∈
      cc5D5LInternalSide_proved x y t c side := by
  have hadj : nGraphCC5.Adj a b := by
    have hfin : s(a, b) ∈ nGraphCC5.edgeFinset := by
      rw [nGraphCC5_edgeFinset_eq]
      exact hab
    rw [mem_edgeFinset, mem_edgeSet] at hfin
    exact hfin
  have hadj' : (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).Adj
      (cc5DilutionNeutralCast hk a) (cc5DilutionNeutralCast hk b) :=
    cc5DilutionNeutralCast_adj hk hadj
  have hmem : s(cc5DilutionNeutralCast hk a, cc5DilutionNeutralCast hk b) ∈
      (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet]
    exact hadj'
  exact cc5D5LInternalSide_mem_proved x y t c side _ _ hmem

/-- Internal side images sit inside the full charged set. -/
lemma cc5D5LInternalSide_subset_charged_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ cc5D5LInternalSide_proved x y t c side) :
    e ∈ cc5D5LChargedCol_proved x y t c := by
  unfold cc5D5LChargedCol_proved
  simp only [Finset.mem_union]
  cases side with
  | A => exact Or.inl (Or.inl (Or.inl he))
  | B => exact Or.inl (Or.inl (Or.inr he))

/-- The rung belongs to the charged set of its column. -/
lemma cc5D5LRung_mem_charged_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionRungEdge x y t c ∈ cc5D5LChargedCol_proved x y t c := by
  unfold cc5D5LChargedCol_proved
  simp

/-- Every outgoing lane belongs to the charged set of its column. -/
lemma cc5D5LLane_mem_charged_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    cc5DilutionLaneEdge x y t c l ∈ cc5D5LChargedCol_proved x y t c := by
  unfold cc5D5LChargedCol_proved
  simp only [Finset.mem_union]
  exact Or.inr (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩)

/-- Lane endpoints: the tail lies in `c`, the head in the next column. -/
lemma cc5D5LLane_endpoints_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4)
    (v : CC5DilutionVertex x y t) (hv : v ∈ cc5DilutionLaneEdge x y t c l) :
    v.1 = c ∨ v.1 = cc5DilutionNext x y t c := by
  have key : ∀ l : Fin 4, v ∈ cc5DilutionLaneEdge x y t c l →
      v.1 = c ∨ v.1 = cc5DilutionNext x y t c := by
    intro l
    fin_cases l
    · intro hv0
      change v ∈ s((⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .u⟩ :
        CC5DilutionVertex x y t),
        (⟨cc5DilutionNext x y t c, .B, cc5DilutionTerminal
          (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .v⟩ :
        CC5DilutionVertex x y t)) at hv0
      rw [Sym2.mem_iff] at hv0
      rcases hv0 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hv1
      change v ∈ s((⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .v⟩ :
        CC5DilutionVertex x y t),
        (⟨cc5DilutionNext x y t c, .B, cc5DilutionTerminal
          (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x⟩ :
        CC5DilutionVertex x y t)) at hv1
      rw [Sym2.mem_iff] at hv1
      rcases hv1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hv2
      change v ∈ s((⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .y⟩ :
        CC5DilutionVertex x y t),
        (⟨cc5DilutionNext x y t c, .A, cc5DilutionTerminal
          (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .x⟩ :
        CC5DilutionVertex x y t)) at hv2
      rw [Sym2.mem_iff] at hv2
      rcases hv2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hv3
      change v ∈ s((⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .u⟩ :
        CC5DilutionVertex x y t),
        (⟨cc5DilutionNext x y t c, .A, cc5DilutionTerminal
          (cc5DilutionWord x y t (cc5DilutionNext x y t c)) .y⟩ :
        CC5DilutionVertex x y t)) at hv3
      rw [Sym2.mem_iff] at hv3
      rcases hv3 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  exact key l hv

/-- Every lane owns its tail endpoint in column `c`. -/
lemma cc5D5LLane_own_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    ∃ v ∈ cc5DilutionLaneEdge x y t c l, v.1 = c := by
  have key : ∀ l : Fin 4,
      ∃ v ∈ cc5DilutionLaneEdge x y t c l, v.1 = c := by
    intro l
    fin_cases l
    · exact ⟨(⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .u⟩ :
        CC5DilutionVertex x y t),
        Sym2.mem_iff.mpr (Or.inl rfl), rfl⟩
    · exact ⟨(⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .v⟩ :
        CC5DilutionVertex x y t),
        Sym2.mem_iff.mpr (Or.inl rfl), rfl⟩
    · exact ⟨(⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .y⟩ :
        CC5DilutionVertex x y t),
        Sym2.mem_iff.mpr (Or.inl rfl), rfl⟩
    · exact ⟨(⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .u⟩ :
        CC5DilutionVertex x y t),
        Sym2.mem_iff.mpr (Or.inl rfl), rfl⟩
  exact key l

/-- Endpoint classification for the full charged set: every endpoint of a
charged edge of `c` lies in column `c` or in the next column.  The
internal/rung/lane shapes are the same ones classified by
`realizeActiveEdge_endpoints` and `realizeNeutralEdge_endpoints`. -/
lemma cc5D5LChargedCol_endpoints_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ cc5D5LChargedCol_proved x y t c)
    (v : CC5DilutionVertex x y t) (hv : v ∈ e) :
    v.1 = c ∨ v.1 = cc5DilutionNext x y t c := by
  unfold cc5D5LChargedCol_proved at he
  simp only [Finset.mem_union, Finset.mem_singleton] at he
  rcases he with hX | heL
  · rcases hX with (heA | heB) | rfl
    · unfold cc5D5LInternalSide_proved at heA
      rw [Finset.mem_image] at heA
      obtain ⟨e0, _, rfl⟩ := heA
      revert hv
      refine Sym2.ind (fun a b hv => ?_) e0
      change v ∈ s(cc5D5LLocalEmb_proved x y t c .A a,
        cc5D5LLocalEmb_proved x y t c .A b) at hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> exact Or.inl rfl
    · unfold cc5D5LInternalSide_proved at heB
      rw [Finset.mem_image] at heB
      obtain ⟨e0, _, rfl⟩ := heB
      revert hv
      refine Sym2.ind (fun a b hv => ?_) e0
      change v ∈ s(cc5D5LLocalEmb_proved x y t c .B a,
        cc5D5LLocalEmb_proved x y t c .B b) at hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> exact Or.inl rfl
    · change v ∈ s((⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
          CC5DilutionVertex x y t),
          (⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
          CC5DilutionVertex x y t)) at hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> exact Or.inl rfl
  · unfold cc5D5LChargedLanes_proved at heL
    rw [Finset.mem_image] at heL
    obtain ⟨l, _, rfl⟩ := heL
    exact cc5D5LLane_endpoints_proved x y t c l v hv

/-- Every charged edge of `c` owns an endpoint in column `c`. -/
lemma cc5D5LOwn_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ cc5D5LChargedCol_proved x y t c) :
    ∃ v ∈ e, v.1 = c := by
  unfold cc5D5LChargedCol_proved at he
  simp only [Finset.mem_union, Finset.mem_singleton] at he
  rcases he with hX | heL
  · rcases hX with (heA | heB) | rfl
    · unfold cc5D5LInternalSide_proved at heA
      rw [Finset.mem_image] at heA
      obtain ⟨e0, _, rfl⟩ := heA
      refine Sym2.ind (fun a b => ?_) e0
      exact ⟨cc5D5LLocalEmb_proved x y t c .A a,
        Sym2.mem_iff.mpr (Or.inl rfl), rfl⟩
    · unfold cc5D5LInternalSide_proved at heB
      rw [Finset.mem_image] at heB
      obtain ⟨e0, _, rfl⟩ := heB
      refine Sym2.ind (fun a b => ?_) e0
      exact ⟨cc5D5LLocalEmb_proved x y t c .B a,
        Sym2.mem_iff.mpr (Or.inl rfl), rfl⟩
    · exact ⟨(⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
          CC5DilutionVertex x y t),
        Sym2.mem_iff.mpr (Or.inl rfl), rfl⟩
  · unfold cc5D5LChargedLanes_proved at heL
    rw [Finset.mem_image] at heL
    obtain ⟨l, _, rfl⟩ := heL
    exact cc5D5LLane_own_proved x y t c l

/-- Column-count bound used for the cyclic `Next` facts. -/
lemma cc5D5LColumnCount_ge_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    4 ≤ cc5DilutionColumnCount x y t := by
  have hpos : 0 < t * x := Nat.mul_pos ht hx
  have htx : 1 ≤ t * x := by omega
  have h4 : 4 * 1 ≤ 4 * (t * x) := Nat.mul_le_mul (le_refl 4) htx
  have h4' : 4 ≤ 4 * (t * x) := by simpa using h4
  have e : 4 * (t * x) = 4 * t * x := by ring
  unfold cc5DilutionColumnCount
  omega

/-- The cyclic successor never fixes a column. -/
lemma cc5D5LNext_ne_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionNext x y t c ≠ c := by
  intro hcon
  have hval : (c.val + 1) % cc5DilutionColumnCount x y t = c.val :=
    congrArg Fin.val hcon
  have hm := c.isLt
  have hN : 2 ≤ cc5DilutionColumnCount x y t := by
    have := cc5D5LColumnCount_ge_proved x y t hx ht
    omega
  by_cases h : c.val + 1 < cc5DilutionColumnCount x y t
  · rw [Nat.mod_eq_of_lt h] at hval
    omega
  · have e : c.val + 1 = cc5DilutionColumnCount x y t := by omega
    rw [e, Nat.mod_self] at hval
    omega

/-- Two cyclic steps never return: no 2-cycle among columns. -/
lemma cc5D5LNextNext_ne_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionNext x y t (cc5DilutionNext x y t c) ≠ c := by
  intro hcon
  have hval : ((c.val + 1) % cc5DilutionColumnCount x y t + 1) %
      cc5DilutionColumnCount x y t = c.val :=
    congrArg Fin.val hcon
  have hm := c.isLt
  have hN : 3 ≤ cc5DilutionColumnCount x y t := by
    have := cc5D5LColumnCount_ge_proved x y t hx ht
    omega
  by_cases h1 : c.val + 1 < cc5DilutionColumnCount x y t
  · rw [Nat.mod_eq_of_lt h1] at hval
    by_cases h2 : c.val + 1 + 1 < cc5DilutionColumnCount x y t
    · rw [Nat.mod_eq_of_lt h2] at hval
      omega
    · push Not at h2
      have e : c.val + 1 + 1 = cc5DilutionColumnCount x y t ∨
          c.val + 1 + 1 = cc5DilutionColumnCount x y t + 1 := by omega
      rcases e with e | e
      · rw [e, Nat.mod_self] at hval
        omega
      · have e2 : c.val + 1 + 1 = 1 + cc5DilutionColumnCount x y t := by omega
        rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
        omega
  · push Not at h1
    have e : c.val + 1 = cc5DilutionColumnCount x y t := by omega
    rw [e, Nat.mod_self] at hval
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < cc5DilutionColumnCount x y t)] at hval
    omega

/-- Coverage: every graph edge lies in some column's charged set.  Internal
edges land in their own column's side image; rung and lane edges land in the
charged set of their tail column. -/
theorem cc5D5LChargedCol_cover_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (_hx : 0 < x) (_ht : 0 < t)
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ (cc5DilutionGraph x y t).edgeFinset) :
    ∃ c, e ∈ cc5D5LChargedCol_proved x y t c := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
  rw [mem_edgeFinset, mem_edgeSet, cc5DilutionGraph_eq_fromRel x y t,
    SimpleGraph.fromRel_adj] at he
  obtain ⟨-, hrel⟩ := he
  rcases hrel with (hInt | hJoin) | (hInt | hJoin)
  · obtain ⟨i, side, u, v, rfl, rfl, hlocal⟩ := hInt
    refine ⟨i, ?_⟩
    have hmem : s(u, v) ∈
        (cc5DilutionLocalGraph (cc5DilutionWord x y t i)).edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet]
      exact hlocal
    exact cc5D5LInternalSide_subset_charged_proved x y t i side _
      (cc5D5LInternalSide_mem_proved x y t i side u v hmem)
  · obtain ⟨i0, h0⟩ := hJoin
    rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i0, cc5D5LRung_mem_charged_proved x y t i0⟩
    · refine ⟨i0, ?_⟩
      show s((⟨i0, .B, cc5DilutionTerminal (cc5DilutionWord x y t i0) .w⟩ :
        CC5DilutionVertex x y t),
        (⟨i0, .A, cc5DilutionTerminal (cc5DilutionWord x y t i0) .w⟩ :
        CC5DilutionVertex x y t)) ∈ _
      rw [Sym2.eq_swap]
      exact cc5D5LRung_mem_charged_proved x y t i0
    · exact ⟨i0, cc5D5LLane_mem_charged_proved x y t i0 0⟩
    · refine ⟨i0, ?_⟩
      show s((⟨cc5DilutionNext x y t i0, .B, cc5DilutionTerminal
          (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) .v⟩ :
        CC5DilutionVertex x y t),
        (⟨i0, .A, cc5DilutionTerminal (cc5DilutionWord x y t i0) .u⟩ :
        CC5DilutionVertex x y t)) ∈ _
      rw [Sym2.eq_swap]
      exact cc5D5LLane_mem_charged_proved x y t i0 0
    · exact ⟨i0, cc5D5LLane_mem_charged_proved x y t i0 1⟩
    · refine ⟨i0, ?_⟩
      show s((⟨cc5DilutionNext x y t i0, .B, cc5DilutionTerminal
          (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) .x⟩ :
        CC5DilutionVertex x y t),
        (⟨i0, .A, cc5DilutionTerminal (cc5DilutionWord x y t i0) .v⟩ :
        CC5DilutionVertex x y t)) ∈ _
      rw [Sym2.eq_swap]
      exact cc5D5LLane_mem_charged_proved x y t i0 1
    · exact ⟨i0, cc5D5LLane_mem_charged_proved x y t i0 2⟩
    · refine ⟨i0, ?_⟩
      show s((⟨cc5DilutionNext x y t i0, .A, cc5DilutionTerminal
          (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) .x⟩ :
        CC5DilutionVertex x y t),
        (⟨i0, .B, cc5DilutionTerminal (cc5DilutionWord x y t i0) .y⟩ :
        CC5DilutionVertex x y t)) ∈ _
      rw [Sym2.eq_swap]
      exact cc5D5LLane_mem_charged_proved x y t i0 2
    · exact ⟨i0, cc5D5LLane_mem_charged_proved x y t i0 3⟩
    · refine ⟨i0, ?_⟩
      show s((⟨cc5DilutionNext x y t i0, .A, cc5DilutionTerminal
          (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) .y⟩ :
        CC5DilutionVertex x y t),
        (⟨i0, .B, cc5DilutionTerminal (cc5DilutionWord x y t i0) .u⟩ :
        CC5DilutionVertex x y t)) ∈ _
      rw [Sym2.eq_swap]
      exact cc5D5LLane_mem_charged_proved x y t i0 3
  · obtain ⟨i, side, u, v, rfl, rfl, hlocal⟩ := hInt
    refine ⟨i, ?_⟩
    have hmem : s(v, u) ∈
        (cc5DilutionLocalGraph (cc5DilutionWord x y t i)).edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet]
      exact hlocal.symm
    exact cc5D5LInternalSide_subset_charged_proved x y t i side _
      (cc5D5LInternalSide_mem_proved x y t i side v u hmem)
  · obtain ⟨i0, h0⟩ := cc5DilutionJoiningRel_symm hJoin
    rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i0, cc5D5LRung_mem_charged_proved x y t i0⟩
    · refine ⟨i0, ?_⟩
      show s((⟨i0, .B, cc5DilutionTerminal (cc5DilutionWord x y t i0) .w⟩ :
        CC5DilutionVertex x y t),
        (⟨i0, .A, cc5DilutionTerminal (cc5DilutionWord x y t i0) .w⟩ :
        CC5DilutionVertex x y t)) ∈ _
      rw [Sym2.eq_swap]
      exact cc5D5LRung_mem_charged_proved x y t i0
    · exact ⟨i0, cc5D5LLane_mem_charged_proved x y t i0 0⟩
    · refine ⟨i0, ?_⟩
      show s((⟨cc5DilutionNext x y t i0, .B, cc5DilutionTerminal
          (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) .v⟩ :
        CC5DilutionVertex x y t),
        (⟨i0, .A, cc5DilutionTerminal (cc5DilutionWord x y t i0) .u⟩ :
        CC5DilutionVertex x y t)) ∈ _
      rw [Sym2.eq_swap]
      exact cc5D5LLane_mem_charged_proved x y t i0 0
    · exact ⟨i0, cc5D5LLane_mem_charged_proved x y t i0 1⟩
    · refine ⟨i0, ?_⟩
      show s((⟨cc5DilutionNext x y t i0, .B, cc5DilutionTerminal
          (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) .x⟩ :
        CC5DilutionVertex x y t),
        (⟨i0, .A, cc5DilutionTerminal (cc5DilutionWord x y t i0) .v⟩ :
        CC5DilutionVertex x y t)) ∈ _
      rw [Sym2.eq_swap]
      exact cc5D5LLane_mem_charged_proved x y t i0 1
    · exact ⟨i0, cc5D5LLane_mem_charged_proved x y t i0 2⟩
    · refine ⟨i0, ?_⟩
      show s((⟨cc5DilutionNext x y t i0, .A, cc5DilutionTerminal
          (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) .x⟩ :
        CC5DilutionVertex x y t),
        (⟨i0, .B, cc5DilutionTerminal (cc5DilutionWord x y t i0) .y⟩ :
        CC5DilutionVertex x y t)) ∈ _
      rw [Sym2.eq_swap]
      exact cc5D5LLane_mem_charged_proved x y t i0 2
    · exact ⟨i0, cc5D5LLane_mem_charged_proved x y t i0 3⟩
    · refine ⟨i0, ?_⟩
      show s((⟨cc5DilutionNext x y t i0, .A, cc5DilutionTerminal
          (cc5DilutionWord x y t (cc5DilutionNext x y t i0)) .y⟩ :
        CC5DilutionVertex x y t),
        (⟨i0, .B, cc5DilutionTerminal (cc5DilutionWord x y t i0) .u⟩ :
        CC5DilutionVertex x y t)) ∈ _
      rw [Sym2.eq_swap]
      exact cc5D5LLane_mem_charged_proved x y t i0 3

/-- Disjointness: charged sets of distinct columns share no edge.  Each common
edge would own an endpoint in each column, forcing the two columns to be each
other's successor, against `cc5D5LNextNext_ne_proved`. -/
theorem cc5D5LChargedCol_disjoint_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (c1 c2 : Fin (cc5DilutionColumnCount x y t)) (hne : c1 ≠ c2) :
    Disjoint (cc5D5LChargedCol_proved x y t c1)
      (cc5D5LChargedCol_proved x y t c2) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨v1, hv1, hcol1⟩ := cc5D5LOwn_mem_proved x y t c1 e he1
  obtain ⟨v2, hv2, hcol2⟩ := cc5D5LOwn_mem_proved x y t c2 e he2
  have h1 := cc5D5LChargedCol_endpoints_proved x y t c2 e he2 v1 hv1
  have h2 := cc5D5LChargedCol_endpoints_proved x y t c1 e he1 v2 hv2
  rw [hcol1] at h1
  rw [hcol2] at h2
  have hc1 : c1 = cc5DilutionNext x y t c2 := by
    rcases h1 with h | h
    · exact (hne h).elim
    · exact h
  have hc2 : c2 = cc5DilutionNext x y t c1 := by
    rcases h2 with h | h
    · exact (hne h.symm).elim
    · exact h
  have hnn := cc5D5LNextNext_ne_proved x y t hx ht c1
  rw [hc2] at hc1
  exact hnn hc1.symm

/-- Every phase-restricted column edge set sits inside the full charged set.
Internal template edges are valid local edges (active case shown with the
explicit `DVertexCC5` cast, neutral case with the `NVertexCC5` cast); rung and
lane template edges are the rung and lanes by definition. -/
lemma cc5D5LPhase_subset_charged_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (j : Fin 3) :
    cc5DilutionColEdges x y t c j ⊆ cc5D5LChargedCol_proved x y t c := by
  intro e he
  dsimp only [cc5DilutionColEdges] at he
  split_ifs at he with h
  · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
    have hk : cc5DilutionWord x y t c = .active := by
      dsimp [cc5DilutionWord]
      rw [ite_eq_left h]
    cases e0 with
    | internal side u v =>
      have he_valid := cc5ActiveTemplateEdge_valid j (cc5ActiveColPhase x y t c) _
        (List.mem_toFinset.mp he0)
      have hab : s(u, v) ∈ dInternalEdges :=
        of_decide_eq_true (by simpa [CC5ActiveTemplateEdge.isValid] using he_valid)
      exact cc5D5LInternalSide_subset_charged_proved x y t c side _
        (cc5D5LInternalSide_mem_of_active_proved x y t c hk side u v hab)
    | rung =>
      exact cc5D5LRung_mem_charged_proved x y t c
    | lane l =>
      exact cc5D5LLane_mem_charged_proved x y t c l
  · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
    have hk : cc5DilutionWord x y t c = .neutral := by
      dsimp [cc5DilutionWord]
      rw [ite_eq_right h]
    cases e0 with
    | internal side u v =>
      have he_valid := cc5NeutralTemplateEdge_valid j (cc5NeutralColPhase x y t c) _
        (List.mem_toFinset.mp he0)
      have hab : s(u, v) ∈ nInternalEdges :=
        of_decide_eq_true (by simpa [CC5NeutralTemplateEdge.isValid] using he_valid)
      exact cc5D5LInternalSide_subset_charged_proved x y t c side _
        (cc5D5LInternalSide_mem_of_neutral_proved x y t c hk side u v hab)
    | rung =>
      exact cc5D5LRung_mem_charged_proved x y t c
    | lane l =>
      exact cc5D5LLane_mem_charged_proved x y t c l

/-- Phase-restricted endpoint bound, reusing the canonical endpoint lemma: phase-restricted column edges
satisfy the same column bound as full charged edges. -/
lemma cc5D5LPhase_endpoints_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (j : Fin 3)
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ cc5DilutionColEdges x y t c j)
    (v : CC5DilutionVertex x y t) (hv : v ∈ e) :
    v.1 = c ∨ v.1 = cc5DilutionNext x y t c :=
  cc5DilutionColEdges_endpoints x y t c j e he v hv










open Finset SimpleGraph

/-! ## D5L-02: restricted-state summation for the CC5 dilution

The restricted matching block state of one dilution column keeps the three
global perfect matchings intersected with the single charged column owned by
that column.  The exact summation identity below applies the generic
`uncovered3Card_eq_sum_restrictedBlockCharges` transfer lemma, taking the
charged-column cover and disjointness (the D5L-01 partition) as hypotheses so
this task stays independent of D5L-01.  It never cites the canonical
`cc5DilutionGraph_uncovered_lower` bound or its defect wrapper. -/

/-- Restricted matching block state of one dilution column: the three
intersections of the global perfect matchings with the one charged column
`charged c`.  The boundary signature is the empty placeholder; D5L-03 will
refine it into a certified finite state. -/
def cc5DilutionRestrictedBlockState_proved (x y t : Nat)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (charged : Fin (cc5DilutionColumnCount x y t) ->
      Finset (Sym2 (CC5DilutionVertex x y t)))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    MatchingBlockState (CC5DilutionVertex x y t) 4 where
  edgeSet := fun j =>
    match j with
    | 0 => M1.val ∩ charged c
    | 1 => M2.val ∩ charged c
    | 2 => M3.val ∩ charged c
  boundarySignature := fun _ => ∅

@[simp] lemma cc5DilutionRestrictedBlockState_edgeSet_zero_proved (x y t : Nat)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (charged : Fin (cc5DilutionColumnCount x y t) ->
      Finset (Sym2 (CC5DilutionVertex x y t)))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    (cc5DilutionRestrictedBlockState_proved x y t M1 M2 M3 charged c).edgeSet 0 =
      M1.val ∩ charged c := rfl

@[simp] lemma cc5DilutionRestrictedBlockState_edgeSet_one_proved (x y t : Nat)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (charged : Fin (cc5DilutionColumnCount x y t) ->
      Finset (Sym2 (CC5DilutionVertex x y t)))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    (cc5DilutionRestrictedBlockState_proved x y t M1 M2 M3 charged c).edgeSet 1 =
      M2.val ∩ charged c := rfl

@[simp] lemma cc5DilutionRestrictedBlockState_edgeSet_two_proved (x y t : Nat)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (charged : Fin (cc5DilutionColumnCount x y t) ->
      Finset (Sym2 (CC5DilutionVertex x y t)))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    (cc5DilutionRestrictedBlockState_proved x y t M1 M2 M3 charged c).edgeSet 2 =
      M3.val ∩ charged c := rfl

/-- The local uncovered charge of the restricted state is the charged column
minus the union of the three global matchings. -/
lemma cc5DilutionRestrictedBlockState_charged_uncovered_eq_proved (x y t : Nat)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (charged : Fin (cc5DilutionColumnCount x y t) ->
      Finset (Sym2 (CC5DilutionVertex x y t)))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    (cc5DilutionRestrictedBlockState_proved x y t M1 M2 M3 charged c).chargedUncovered
        (charged c) =
      charged c \ (M1.val ∪ M2.val ∪ M3.val) := by
  dsimp [MatchingBlockState.chargedUncovered]
  rw [← Finset.union_inter_distrib_right, ← Finset.union_inter_distrib_right]
  rw [Finset.sdiff_inter_self_right]

/-- Exact equality between the global uncovered-edge count and the sum of the
local uncovered charges over all dilution columns, assuming the D5L-01
charged-column partition as hypotheses. -/
theorem cc5Dilution_uncovered_eq_sum_restrictedBlockCharges_proved (x y t : Nat)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (charged : Fin (cc5DilutionColumnCount x y t) ->
      Finset (Sym2 (CC5DilutionVertex x y t)))
    (hcover : (cc5DilutionGraph x y t).edgeFinset = Finset.univ.biUnion charged)
    (hdisjoint : ((Finset.univ : Finset (Fin (cc5DilutionColumnCount x y t))) :
      Set (Fin (cc5DilutionColumnCount x y t))).PairwiseDisjoint charged) :
    uncovered3Card (cc5DilutionGraph x y t) M1 M2 M3 =
      ∑ c, (((cc5DilutionRestrictedBlockState_proved x y t M1 M2 M3 charged c).chargedUncovered
        (charged c)).card) := by
  exact uncovered3Card_eq_sum_restrictedBlockCharges
    (cc5DilutionGraph x y t) M1 M2 M3
    (fun c => cc5DilutionRestrictedBlockState_proved x y t M1 M2 M3 charged c)
    charged hcover hdisjoint
    (cc5DilutionRestrictedBlockState_charged_uncovered_eq_proved x y t M1 M2 M3 charged)





end SnarkBounds
