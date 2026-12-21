module

public import SnarkBounds.CC5DilutionCharged
public import SnarkBounds.CC5DilutionCutState
public import SnarkBounds.CC5DilutionLowerFinite
public import Cubic.Matching.External.Edmonds

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph

open Finset SimpleGraph





/-- Terminal vertex of column `c` on `side`. -/
def d5lTermV_proved (x y t : Nat) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (s : DTerminal) : CC5DilutionVertex x y t :=
  ⟨c, side, cc5DilutionTerminal (cc5DilutionWord x y t c) s⟩

/-- Unique external edge at a terminal: the rung for `w`, the outgoing
lane for tail terminals, the previous-column lane for head terminals. -/
def d5lExtEdge_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal) :
    Sym2 (CC5DilutionVertex x y t) :=
  s(d5lTermV_proved x y t c side s, cc5DilutionExternalNeighbor x y t c side s)

/-- Exposure bit: true iff the terminal is matched externally in `M`. -/
def d5lExposureBit_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal) :
    Bool :=
  decide (d5lExtEdge_proved x y t c side s ∈ M.val)

/-- Bit read of an exposure mask at a terminal position. -/
def d5lMaskBit_proved (m : UInt32) (s : DTerminal) : Bool :=
  ((m >>> (certTerminalBitIndex s).val.toUInt32) &&& 1) == 1

/-- The `w` mask bit is the `d5lWBit_proved` projection. -/
theorem d5lMaskBit_w_proved (m : UInt32) :
    d5lMaskBit_proved m .w = d5lWBit_proved m := rfl

/-- The terminal lies in its own external edge. -/
theorem d5lTermV_mem_extEdge_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal) :
    d5lTermV_proved x y t c side s ∈ d5lExtEdge_proved x y t c side s :=
  Sym2.mem_iff.mpr (Or.inl rfl)



/-- The `A`-side `w` external edge is the rung. -/
theorem d5lExtEdge_rungA_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lExtEdge_proved x y t c .A .w = cc5DilutionRungEdge x y t c := by
  dsimp only [d5lExtEdge_proved, d5lTermV_proved, cc5DilutionExternalNeighbor,
    cc5DilutionRungEdge]

/-- The `B`-side `w` external edge is the rung (swapped endpoints). -/
theorem d5lExtEdge_rungB_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lExtEdge_proved x y t c .B .w = cc5DilutionRungEdge x y t c := by
  dsimp only [d5lExtEdge_proved, d5lTermV_proved, cc5DilutionExternalNeighbor,
    cc5DilutionRungEdge]
  exact Sym2.eq_swap

/-- Tail-terminal external edges are the outgoing lanes. -/
theorem d5lExtEdge_out0_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lExtEdge_proved x y t c .A .u = cc5DilutionLaneEdge x y t c 0 := by
  dsimp only [d5lExtEdge_proved, d5lTermV_proved, cc5DilutionExternalNeighbor,
    cc5DilutionLaneEdge]

theorem d5lExtEdge_out1_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lExtEdge_proved x y t c .A .v = cc5DilutionLaneEdge x y t c 1 := by
  dsimp only [d5lExtEdge_proved, d5lTermV_proved, cc5DilutionExternalNeighbor,
    cc5DilutionLaneEdge]

theorem d5lExtEdge_out2_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lExtEdge_proved x y t c .B .y = cc5DilutionLaneEdge x y t c 2 := by
  dsimp only [d5lExtEdge_proved, d5lTermV_proved, cc5DilutionExternalNeighbor,
    cc5DilutionLaneEdge]

theorem d5lExtEdge_out3_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lExtEdge_proved x y t c .B .u = cc5DilutionLaneEdge x y t c 3 := by
  dsimp only [d5lExtEdge_proved, d5lTermV_proved, cc5DilutionExternalNeighbor,
    cc5DilutionLaneEdge]

/-- Head-terminal external edges are the previous-column lanes. -/
theorem d5lExtEdge_in0_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lExtEdge_proved x y t c .B .v =
      cc5DilutionLaneEdge x y t (cc5DilutionPrev x y t c) 0 := by
  dsimp only [d5lExtEdge_proved, d5lTermV_proved, cc5DilutionExternalNeighbor,
    cc5DilutionLaneEdge]
  rw [cc5DilutionNext_prev]
  exact Sym2.eq_swap

theorem d5lExtEdge_in1_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lExtEdge_proved x y t c .B .x =
      cc5DilutionLaneEdge x y t (cc5DilutionPrev x y t c) 1 := by
  dsimp only [d5lExtEdge_proved, d5lTermV_proved, cc5DilutionExternalNeighbor,
    cc5DilutionLaneEdge]
  rw [cc5DilutionNext_prev]
  exact Sym2.eq_swap

theorem d5lExtEdge_in2_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lExtEdge_proved x y t c .A .x =
      cc5DilutionLaneEdge x y t (cc5DilutionPrev x y t c) 2 := by
  dsimp only [d5lExtEdge_proved, d5lTermV_proved, cc5DilutionExternalNeighbor,
    cc5DilutionLaneEdge]
  rw [cc5DilutionNext_prev]
  exact Sym2.eq_swap

theorem d5lExtEdge_in3_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lExtEdge_proved x y t c .A .y =
      cc5DilutionLaneEdge x y t (cc5DilutionPrev x y t c) 3 := by
  dsimp only [d5lExtEdge_proved, d5lTermV_proved, cc5DilutionExternalNeighbor,
    cc5DilutionLaneEdge]
  rw [cc5DilutionNext_prev]
  exact Sym2.eq_swap



/-- Local internal adjacency maps into the charged side image. -/
theorem d5lInternalAdj_mem_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (u v : cc5DilutionLocalVertex (cc5DilutionWord x y t c))
    (huv : (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).Adj u v) :
    s((⟨c, side, u⟩ : CC5DilutionVertex x y t),
      (⟨c, side, v⟩ : CC5DilutionVertex x y t)) ∈
      cc5D5LInternalSide_proved x y t c side := by
  apply cc5D5LInternalSide_mem_proved
  rw [mem_edgeFinset, mem_edgeSet]
  exact huv



/-- Neighbours of a terminal are internal neighbours or the unique
external neighbour: the neighbour-set union plus the singleton. -/
theorem d5lTerminal_adj_class_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal)
    (w : CC5DilutionVertex x y t)
    (hadj : (cc5DilutionGraph x y t).Adj (d5lTermV_proved x y t c side s) w) :
    w = cc5DilutionExternalNeighbor x y t c side s ∨
      w ∈ cc5DilutionInternalNeighbors x y t c side
        (cc5DilutionTerminal (cc5DilutionWord x y t c) s) := by
  have hmem : w ∈ (cc5DilutionGraph x y t).neighborFinset
      (d5lTermV_proved x y t c side s) :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
  have hunion := cc5Dilution_neighborFinset_union_internal_external
    x y t hx ht c side (cc5DilutionTerminal (cc5DilutionWord x y t c) s)
  have hdef : d5lTermV_proved x y t c side s =
      (⟨c, side, cc5DilutionTerminal (cc5DilutionWord x y t c) s⟩ :
        CC5DilutionVertex x y t) := rfl
  rw [hdef, hunion] at hmem
  rcases Finset.mem_union.mp hmem with hint | hext
  · exact Or.inr hint
  · have hsing := cc5DilutionExternalNeighbors_eq_singleton_terminal
      x y t hx ht c side s
    rw [hsing, Finset.mem_singleton] at hext
    exact Or.inl hext

/-- Every matching edge at a terminal is the external edge or an internal
side edge: exact incidence at terminal vertices. -/
theorem d5lTerminal_edge_class_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal)
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ M.val) (hv : d5lTermV_proved x y t c side s ∈ e) :
    e = d5lExtEdge_proved x y t c side s ∨
      e ∈ cc5D5LInternalSide_proved x y t c side := by
  have heG : e ∈ (cc5DilutionGraph x y t).edgeFinset := M.property.1 he
  obtain ⟨a, b, rfl⟩ := sym2_exists e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG
  rw [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · rcases d5lTerminal_adj_class_proved x y t hx ht c side s b heG with h | h
    · exact Or.inl (by unfold d5lExtEdge_proved; rw [h])
    · rw [cc5DilutionInternalNeighbors, Finset.mem_image] at h
      obtain ⟨u', hu', rfl⟩ := h
      exact Or.inr (d5lInternalAdj_mem_proved x y t c side _ _
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hu'))
  · rcases d5lTerminal_adj_class_proved x y t hx ht c side s a heG.symm with h | h
    · exact Or.inl (by unfold d5lExtEdge_proved; rw [h, Sym2.eq_swap])
    · rw [cc5DilutionInternalNeighbors, Finset.mem_image] at h
      obtain ⟨u', hu', rfl⟩ := h
      exact Or.inr (by
        rw [Sym2.eq_swap]
        exact d5lInternalAdj_mem_proved x y t c side _ _
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hu'))

/-- The matching edge at a terminal is unique (perfect incidence). -/
theorem d5lTerminal_unique_edge_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal)
    (e1 e2 : Sym2 (CC5DilutionVertex x y t))
    (h1 : e1 ∈ M.val ∧ d5lTermV_proved x y t c side s ∈ e1)
    (h2 : e2 ∈ M.val ∧ d5lTermV_proved x y t c side s ∈ e2) :
    e1 = e2 := by
  have hcard := M.property.2 (d5lTermV_proved x y t c side s)
  rw [Finset.card_eq_one] at hcard
  obtain ⟨e0, he0⟩ := hcard
  have m1 : e1 ∈ M.val.filter (fun e => d5lTermV_proved x y t c side s ∈ e) :=
    Finset.mem_filter.mpr h1
  have m2 : e2 ∈ M.val.filter (fun e => d5lTermV_proved x y t c side s ∈ e) :=
    Finset.mem_filter.mpr h2
  rw [he0, Finset.mem_singleton] at m1 m2
  rw [m1, m2]



/-- Every internal side edge has both endpoints in its column and side. -/
theorem d5lInternalSide_endpoints_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ cc5D5LInternalSide_proved x y t c side)
    (v : CC5DilutionVertex x y t) (hv : v ∈ e) :
    v.1 = c ∧ v.2.1 = side := by
  unfold cc5D5LInternalSide_proved at he
  rw [Finset.mem_image] at he
  obtain ⟨e0, _, rfl⟩ := he
  refine Sym2.ind (fun a b hv => ?_) e0 hv
  change v ∈ s(cc5D5LLocalEmb_proved x y t c side a,
    cc5D5LLocalEmb_proved x y t c side b) at hv
  rw [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- The cyclic predecessor never fixes a column. -/
theorem d5lPrev_ne_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    cc5DilutionPrev x y t c ≠ c := by
  intro hcon
  have hnext := cc5DilutionNext_prev x y t c
  rw [hcon] at hnext
  exact cc5D5LNext_ne_proved x y t hx ht c hnext

/-- Column of each external neighbour: rung stays, lanes move. -/
theorem d5lExtN_col_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal) :
    (cc5DilutionExternalNeighbor x y t c side s).1 = c ∨
      (cc5DilutionExternalNeighbor x y t c side s).1 =
        cc5DilutionNext x y t c ∨
      (cc5DilutionExternalNeighbor x y t c side s).1 =
        cc5DilutionPrev x y t c := by
  cases side <;> cases s <;> simp [cc5DilutionExternalNeighbor]

/-- Side of each rung external neighbour is the opposite side. -/
theorem d5lExtN_rung_side_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) :
    (cc5DilutionExternalNeighbor x y t c side .w).2.1 ≠ side := by
  cases side <;> dsimp only [cc5DilutionExternalNeighbor] <;> decide

/-- No external edge is an internal side edge. -/
theorem d5lExtEdge_not_internal_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal) :
    d5lExtEdge_proved x y t c side s ∉
      cc5D5LInternalSide_proved x y t c side := by
  intro hcon
  have hNmem : cc5DilutionExternalNeighbor x y t c side s ∈
      d5lExtEdge_proved x y t c side s :=
    Sym2.mem_iff.mpr (Or.inr rfl)
  have hprop := d5lInternalSide_endpoints_proved x y t c side _ hcon _ hNmem
  cases side <;> cases s
  · have e1 : (cc5DilutionExternalNeighbor x y t c .A .u).1 =
        cc5DilutionNext x y t c := by
      dsimp only [cc5DilutionExternalNeighbor]
    have h1 := hprop.1
    rw [e1] at h1
    exact (cc5D5LNext_ne_proved x y t hx ht c) h1
  · have e1 : (cc5DilutionExternalNeighbor x y t c .A .v).1 =
        cc5DilutionNext x y t c := by
      dsimp only [cc5DilutionExternalNeighbor]
    have h1 := hprop.1
    rw [e1] at h1
    exact (cc5D5LNext_ne_proved x y t hx ht c) h1
  · have e1 : (cc5DilutionExternalNeighbor x y t c .A .w).2.1 = .B := by
      dsimp only [cc5DilutionExternalNeighbor]
    have h2 := hprop.2
    rw [e1] at h2
    exact absurd h2 (by decide)
  · have e1 : (cc5DilutionExternalNeighbor x y t c .A .x).1 =
        cc5DilutionPrev x y t c := by
      dsimp only [cc5DilutionExternalNeighbor]
    have h1 := hprop.1
    rw [e1] at h1
    exact (d5lPrev_ne_proved x y t hx ht c) h1
  · have e1 : (cc5DilutionExternalNeighbor x y t c .A .y).1 =
        cc5DilutionPrev x y t c := by
      dsimp only [cc5DilutionExternalNeighbor]
    have h1 := hprop.1
    rw [e1] at h1
    exact (d5lPrev_ne_proved x y t hx ht c) h1
  · have e1 : (cc5DilutionExternalNeighbor x y t c .B .u).1 =
        cc5DilutionNext x y t c := by
      dsimp only [cc5DilutionExternalNeighbor]
    have h1 := hprop.1
    rw [e1] at h1
    exact (cc5D5LNext_ne_proved x y t hx ht c) h1
  · have e1 : (cc5DilutionExternalNeighbor x y t c .B .v).1 =
        cc5DilutionPrev x y t c := by
      dsimp only [cc5DilutionExternalNeighbor]
    have h1 := hprop.1
    rw [e1] at h1
    exact (d5lPrev_ne_proved x y t hx ht c) h1
  · have e1 : (cc5DilutionExternalNeighbor x y t c .B .w).2.1 = .A := by
      dsimp only [cc5DilutionExternalNeighbor]
    have h2 := hprop.2
    rw [e1] at h2
    exact absurd h2 (by decide)
  · have e1 : (cc5DilutionExternalNeighbor x y t c .B .x).1 =
        cc5DilutionPrev x y t c := by
      dsimp only [cc5DilutionExternalNeighbor]
    have h1 := hprop.1
    rw [e1] at h1
    exact (d5lPrev_ne_proved x y t hx ht c) h1
  · have e1 : (cc5DilutionExternalNeighbor x y t c .B .y).1 =
        cc5DilutionNext x y t c := by
      dsimp only [cc5DilutionExternalNeighbor]
    have h1 := hprop.1
    rw [e1] at h1
    exact (cc5D5LNext_ne_proved x y t hx ht c) h1



/-- An exposed terminal carries no internal matching edge. -/
theorem d5lTerminal_exposed_no_internal_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal)
    (hexp : d5lExtEdge_proved x y t c side s ∈ M.val)
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ cc5D5LInternalSide_proved x y t c side)
    (hv : d5lTermV_proved x y t c side s ∈ e) :
    e ∉ M.val := by
  intro hM
  have hclass := d5lTerminal_edge_class_proved x y t hx ht M c side s e hM hv
  rcases hclass with h | h
  · rw [h] at he
    exact d5lExtEdge_not_internal_proved x y t hx ht c side s he
  · have hstar : e = d5lExtEdge_proved x y t c side s :=
      d5lTerminal_unique_edge_proved x y t M c side s e
        (d5lExtEdge_proved x y t c side s) ⟨hM, hv⟩
        ⟨hexp, d5lTermV_mem_extEdge_proved x y t c side s⟩
    rw [hstar] at he
    exact d5lExtEdge_not_internal_proved x y t hx ht c side s he

/-- An unexposed terminal carries an internal matching edge. -/
theorem d5lTerminal_unexposed_has_internal_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) (s : DTerminal)
    (hunexp : d5lExtEdge_proved x y t c side s ∉ M.val) :
    ∃ e ∈ M.val, e ∈ cc5D5LInternalSide_proved x y t c side ∧
      d5lTermV_proved x y t c side s ∈ e := by
  have hcard := M.property.2 (d5lTermV_proved x y t c side s)
  rw [Finset.card_eq_one] at hcard
  obtain ⟨e0, he0⟩ := hcard
  have hne : (M.val.filter
      (fun e => d5lTermV_proved x y t c side s ∈ e)).Nonempty := by
    rw [he0]
    exact Finset.singleton_nonempty _
  obtain ⟨e, he⟩ := Finset.Nonempty.exists_mem hne
  have heM := (Finset.mem_filter.mp he).1
  have hve := (Finset.mem_filter.mp he).2
  have hclass := d5lTerminal_edge_class_proved x y t hx ht M c side s e heM hve
  rcases hclass with h | h
  · exact absurd (h ▸ heM) hunexp
  · exact ⟨e, heM, h, hve⟩



/-- A matching edge at a nonterminal vertex is internal. -/
theorem d5lInternal_edge_internal_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (u : cc5DilutionLocalVertex (cc5DilutionWord x y t c))
    (hterm : ∀ s : DTerminal,
      u ≠ cc5DilutionTerminal (cc5DilutionWord x y t c) s)
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ M.val)
    (hv : (⟨c, side, u⟩ : CC5DilutionVertex x y t) ∈ e) :
    e ∈ cc5D5LInternalSide_proved x y t c side := by
  have hempty : cc5DilutionExternalNeighbors x y t ⟨c, side, u⟩ hx ht = ∅ := by
    have hcard := cc5DilutionExternalNeighbors_card x y t hx ht c side u
    rw [ite_eq_right] at hcard
    · exact Finset.card_eq_zero.mp hcard
    · rintro ⟨s, hs⟩
      exact hterm s hs
  have heG : e ∈ (cc5DilutionGraph x y t).edgeFinset := M.property.1 he
  obtain ⟨a, b, rfl⟩ := sym2_exists e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG
  rw [Sym2.mem_iff] at hv
  have hunion := cc5Dilution_neighborFinset_union_internal_external
    x y t hx ht c side u
  rcases hv with rfl | rfl
  · have hb : b ∈ cc5DilutionInternalNeighbors x y t c side u := by
      have hnb : b ∈ (cc5DilutionGraph x y t).neighborFinset
          (⟨c, side, u⟩ : CC5DilutionVertex x y t) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr heG
      rw [hunion, hempty, Finset.union_empty] at hnb
      exact hnb
    rw [cc5DilutionInternalNeighbors, Finset.mem_image] at hb
    obtain ⟨u', hu', rfl⟩ := hb
    exact d5lInternalAdj_mem_proved x y t c side _ _
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hu')
  · have ha : a ∈ cc5DilutionInternalNeighbors x y t c side u := by
      have hnb : a ∈ (cc5DilutionGraph x y t).neighborFinset
          (⟨c, side, u⟩ : CC5DilutionVertex x y t) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr heG.symm
      rw [hunion, hempty, Finset.union_empty] at hnb
      exact hnb
    rw [cc5DilutionInternalNeighbors, Finset.mem_image] at ha
    obtain ⟨u', hu', rfl⟩ := ha
    rw [Sym2.eq_swap]
    exact d5lInternalAdj_mem_proved x y t c side _ _
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hu')



/-- Both `w` bits equal rung membership, hence agree. -/
theorem d5lWBit_shared_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (mA mB : UInt32)
    (hA : d5lMaskBit_proved mA .w =
      decide (d5lExtEdge_proved x y t c .A .w ∈ M.val))
    (hB : d5lMaskBit_proved mB .w =
      decide (d5lExtEdge_proved x y t c .B .w ∈ M.val)) :
    d5lWBit_proved mA = d5lWBit_proved mB := by
  rw [← d5lMaskBit_w_proved, ← d5lMaskBit_w_proved, hA, hB,
    d5lExtEdge_rungA_proved, d5lExtEdge_rungB_proved]

/-- The rung bit is the conjunction of the two `w` bits. -/
theorem d5lRung_eq_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (mA mB : UInt32)
    (hA : d5lMaskBit_proved mA .w =
      decide (d5lExtEdge_proved x y t c .A .w ∈ M.val))
    (hB : d5lMaskBit_proved mB .w =
      decide (d5lExtEdge_proved x y t c .B .w ∈ M.val)) :
    decide (cc5DilutionRungEdge x y t c ∈ M.val) =
      (d5lWBit_proved mA && d5lWBit_proved mB) := by
  have hAw : d5lWBit_proved mA = decide (cc5DilutionRungEdge x y t c ∈ M.val) := by
    rw [← d5lMaskBit_w_proved, hA, d5lExtEdge_rungA_proved]
  have hBw : d5lWBit_proved mB = decide (cc5DilutionRungEdge x y t c ∈ M.val) := by
    rw [← d5lMaskBit_w_proved, hB, d5lExtEdge_rungB_proved]
  rw [hAw, hBw, Bool.and_self]



theorem d5lOutLane0_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (mA : UInt32)
    (h : d5lMaskBit_proved mA .u =
      decide (d5lExtEdge_proved x y t c .A .u ∈ M.val)) :
    d5lMaskBit_proved mA .u =
      decide (cc5DilutionLaneEdge x y t c 0 ∈ M.val) := by
  rw [h, d5lExtEdge_out0_proved]

theorem d5lOutLane1_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (mA : UInt32)
    (h : d5lMaskBit_proved mA .v =
      decide (d5lExtEdge_proved x y t c .A .v ∈ M.val)) :
    d5lMaskBit_proved mA .v =
      decide (cc5DilutionLaneEdge x y t c 1 ∈ M.val) := by
  rw [h, d5lExtEdge_out1_proved]

theorem d5lOutLane2_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (mB : UInt32)
    (h : d5lMaskBit_proved mB .y =
      decide (d5lExtEdge_proved x y t c .B .y ∈ M.val)) :
    d5lMaskBit_proved mB .y =
      decide (cc5DilutionLaneEdge x y t c 2 ∈ M.val) := by
  rw [h, d5lExtEdge_out2_proved]

theorem d5lOutLane3_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (mB : UInt32)
    (h : d5lMaskBit_proved mB .u =
      decide (d5lExtEdge_proved x y t c .B .u ∈ M.val)) :
    d5lMaskBit_proved mB .u =
      decide (cc5DilutionLaneEdge x y t c 3 ∈ M.val) := by
  rw [h, d5lExtEdge_out3_proved]



theorem d5lInLane0_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (mB : UInt32)
    (h : d5lMaskBit_proved mB .v =
      decide (d5lExtEdge_proved x y t c .B .v ∈ M.val)) :
    d5lMaskBit_proved mB .v =
      decide (cc5DilutionLaneEdge x y t (cc5DilutionPrev x y t c) 0 ∈ M.val) := by
  rw [h, d5lExtEdge_in0_proved]

theorem d5lInLane1_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (mB : UInt32)
    (h : d5lMaskBit_proved mB .x =
      decide (d5lExtEdge_proved x y t c .B .x ∈ M.val)) :
    d5lMaskBit_proved mB .x =
      decide (cc5DilutionLaneEdge x y t (cc5DilutionPrev x y t c) 1 ∈ M.val) := by
  rw [h, d5lExtEdge_in1_proved]

theorem d5lInLane2_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (mA : UInt32)
    (h : d5lMaskBit_proved mA .x =
      decide (d5lExtEdge_proved x y t c .A .x ∈ M.val)) :
    d5lMaskBit_proved mA .x =
      decide (cc5DilutionLaneEdge x y t (cc5DilutionPrev x y t c) 2 ∈ M.val) := by
  rw [h, d5lExtEdge_in2_proved]

theorem d5lInLane3_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (mA : UInt32)
    (h : d5lMaskBit_proved mA .y =
      decide (d5lExtEdge_proved x y t c .A .y ∈ M.val)) :
    d5lMaskBit_proved mA .y =
      decide (cc5DilutionLaneEdge x y t (cc5DilutionPrev x y t c) 3 ∈ M.val) := by
  rw [h, d5lExtEdge_in3_proved]



/-- The single-matching state extracted from rows `ia`, `ib`: rung from
rung membership, lanes from the mask projections. -/
def d5lSingleState_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (ia ib : Fin 146) : D5LSingle_proved :=
  { aRow := ia, bRow := ib,
    rung := decide (cc5DilutionRungEdge x y t c ∈ M.val),
    inLane := (inputLane4 (certMatchingMasks.getD ia.val 0)
      (certMatchingMasks.getD ib.val 0)).toNat,
    outLane := (outputLane4 (certMatchingMasks.getD ia.val 0)
      (certMatchingMasks.getD ib.val 0)).toNat }

/-- Every table mask lies in the listed 16 masks (local table check). -/
theorem d5lTableMask_mem_proved : ∀ i : Fin 146,
    certMatchingMasks.getD i.val 0 ∈ d5lMaskList_proved := by
  decide +kernel

/-- A masked single bit, shifted left by at most `3`, is below `2 ^ 4`
(kernel-checked bit arithmetic on `UInt32`). -/
theorem c5nBitLt2 (x k : UInt32) : ((x >>> k) &&& (1 : UInt32)).toNat < 2 := by
  rw [UInt32.toNat_and]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  rw [h1, Nat.and_one_is_mod]
  exact Nat.mod_lt _ (by decide)

theorem c5nBitShiftLt16 (x k s : UInt32) (hs : s.toNat ≤ 3) :
    (((x >>> k) &&& (1 : UInt32)) <<< s).toNat < 2 ^ 4 := by
  have hv := c5nBitLt2 x k
  rw [UInt32.toNat_shiftLeft]
  generalize ((x >>> k) &&& (1 : UInt32)).toNat = v at hv ⊢
  have hp : (2 : Nat) ^ (s.toNat % 32) ≤ 2 ^ 3 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : v * 2 ^ (s.toNat % 32) ≤ 1 * 2 ^ 3 := Nat.mul_le_mul (by omega) hp
  have hlt : v * 2 ^ (s.toNat % 32) < 2 ^ 32 := by
    have : (2 : Nat) ^ 3 < 2 ^ 32 := by decide
    omega
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  have : (2 : Nat) ^ 3 = 8 := by decide
  have h16 : (2 : Nat) ^ 4 = 16 := by decide
  omega

/-- Lane nibble bounds for the projections. -/
theorem d5lOutNib_bound_proved (A B : UInt32) :
    (outputLane4 A B).toNat < 16 := by
  unfold outputLane4
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or]
  show _ < 2 ^ 4
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) ?_
  · exact Nat.lt_of_lt_of_le (c5nBitLt2 A 0) (by decide)
  · exact c5nBitShiftLt16 A 1 1 (by decide)
  · exact c5nBitShiftLt16 B 4 2 (by decide)
  · exact c5nBitShiftLt16 B 0 3 (by decide)

theorem d5lInNib_bound_proved (A B : UInt32) :
    (inputLane4 A B).toNat < 16 := by
  unfold inputLane4
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or]
  show _ < 2 ^ 4
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) ?_
  · exact Nat.lt_of_lt_of_le (c5nBitLt2 B 1) (by decide)
  · exact c5nBitShiftLt16 B 3 1 (by decide)
  · exact c5nBitShiftLt16 A 3 2 (by decide)
  · exact c5nBitShiftLt16 A 4 3 (by decide)

/-- The two extracted pole masks occur in `d5lSingleMasks_proved`. -/
theorem d5lSingleState_masks_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (ia ib : Fin 146)
    (agreeA : ∀ s : DTerminal, d5lMaskBit_proved
      (certMatchingMasks.getD ia.val 0) s =
      decide (d5lExtEdge_proved x y t c .A s ∈ M.val))
    (agreeB : ∀ s : DTerminal, d5lMaskBit_proved
      (certMatchingMasks.getD ib.val 0) s =
      decide (d5lExtEdge_proved x y t c .B s ∈ M.val)) :
    (certMatchingMasks.getD ia.val 0,
      certMatchingMasks.getD ib.val 0) ∈ d5lSingleMasks_proved := by
  apply d5lSingleMasks_complete_proved
  · exact d5lTableMask_mem_proved ia
  · exact d5lTableMask_mem_proved ib
  · exact d5lWBit_shared_proved x y t M c _ _ (agreeA .w) (agreeB .w)

/-- The extracted rung bit is shared consistently. -/
theorem d5lSingleState_rung_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (ia ib : Fin 146)
    (agreeA : ∀ s : DTerminal, d5lMaskBit_proved
      (certMatchingMasks.getD ia.val 0) s =
      decide (d5lExtEdge_proved x y t c .A s ∈ M.val))
    (agreeB : ∀ s : DTerminal, d5lMaskBit_proved
      (certMatchingMasks.getD ib.val 0) s =
      decide (d5lExtEdge_proved x y t c .B s ∈ M.val)) :
    d5lWBit_proved (certMatchingMasks.getD ia.val 0) =
      d5lWBit_proved (certMatchingMasks.getD ib.val 0) ∧
    (d5lSingleState_proved x y t M c ia ib).rung =
      (d5lWBit_proved (certMatchingMasks.getD ia.val 0) &&
        d5lWBit_proved (certMatchingMasks.getD ib.val 0)) := by
  have hW := d5lWBit_shared_proved x y t M c _ _ (agreeA .w) (agreeB .w)
  have hR := d5lRung_eq_proved x y t M c _ _ (agreeA .w) (agreeB .w)
  refine ⟨hW, ?_⟩
  show decide (cc5DilutionRungEdge x y t c ∈ M.val) = _
  exact hR

/-- The extracted state is admissible. -/
theorem d5lSingleState_adm_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (ia ib : Fin 146)
    (agreeA : ∀ s : DTerminal, d5lMaskBit_proved
      (certMatchingMasks.getD ia.val 0) s =
      decide (d5lExtEdge_proved x y t c .A s ∈ M.val))
    (agreeB : ∀ s : DTerminal, d5lMaskBit_proved
      (certMatchingMasks.getD ib.val 0) s =
      decide (d5lExtEdge_proved x y t c .B s ∈ M.val)) :
    d5lSingleAdm_proved (d5lSingleState_proved x y t M c ia ib) = true := by
  have hR := d5lSingleState_rung_proved x y t M c ia ib agreeA agreeB
  rw [d5lSingleAdm_iff_proved]
  have hA : d5lSingleAMask_proved (d5lSingleState_proved x y t M c ia ib) =
      certMatchingMasks.getD ia.val 0 := rfl
  have hB : d5lSingleBMask_proved (d5lSingleState_proved x y t M c ia ib) =
      certMatchingMasks.getD ib.val 0 := rfl
  have hIn : (d5lSingleState_proved x y t M c ia ib).inLane =
      (inputLane4 (certMatchingMasks.getD ia.val 0)
        (certMatchingMasks.getD ib.val 0)).toNat := rfl
  have hOut : (d5lSingleState_proved x y t M c ia ib).outLane =
      (outputLane4 (certMatchingMasks.getD ia.val 0)
        (certMatchingMasks.getD ib.val 0)).toNat := rfl
  rw [hA, hB]
  exact ⟨by rw [hIn]; exact d5lInNib_bound_proved _ _,
    by rw [hOut]; exact d5lOutNib_bound_proved _ _,
    hR.1, by rw [hR.2], rfl, rfl⟩

/-- The extracted state's 35-bit pole rows satisfy exact incidence. -/
theorem d5lSingleState_incidence_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (ia ib : Fin 146) :
    isDPoleMatchingValid
        (d5lSingleAEdgeBits_proved (d5lSingleState_proved x y t M c ia ib))
        (d5lSingleAMask_proved (d5lSingleState_proved x y t M c ia ib)) = true ∧
      isDPoleMatchingValid
        (d5lSingleBEdgeBits_proved (d5lSingleState_proved x y t M c ia ib))
        (d5lSingleBMask_proved (d5lSingleState_proved x y t M c ia ib)) = true :=
  d5lSingleIncidence_proved _

end SnarkBounds
