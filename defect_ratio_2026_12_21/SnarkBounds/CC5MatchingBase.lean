module

public import SnarkBounds.CC5Construction
public import Mathlib.Tactic.DeriveFintype
public import SnarkBounds.MatchingCertificate
public import SnarkBounds.IntervalDilution
public import Cubic.Matching.External.Edmonds

@[expose] public section


/-!
# Matching proof interfaces for the cyclic-five lift

This module corresponds to the potential and tight-cycle paragraphs of
`sec:cc5certifiedproof`. Executable profiles and their reflection proofs may
be added here or in implementation-only imports, but these graph-level
interfaces are stable.
-/

namespace SnarkBounds

/-! Semantic block interface for the CC5 transfer certificate.  The block
state keeps the three restricted edge sets in global edge coordinates, while
the four-semiedge signature is the boundary alphabet used by the local transfer
automaton. -/

def cc5BlockCol (n : Nat) (i : Fin n) (r : Fin 4) : Fin (4 * n) :=
  ⟨4 * i.val + r.val, by
    have hi := i.isLt
    have hr := r.isLt
    omega⟩

def cc5ColInternalEdges (n : Nat) (c : Fin (4 * n)) (side : CC5Side) : Finset (Sym2 (CC5Vertex n)) :=
  dInternalEdges.image (fun e => e.map (fun u => (⟨c, side, u⟩ : CC5Vertex n)))

def cc5ColRungEdge (n : Nat) (c : Fin (4 * n)) : Sym2 (CC5Vertex n) :=
  s(⟨c, .A, dTerminalVertex .w⟩, ⟨c, .B, dTerminalVertex .w⟩)

def cc5ColSeamEdges (n : Nat) [NeZero (4 * n)] (c : Fin (4 * n)) : Finset (Sym2 (CC5Vertex n)) :=
  { s(⟨c, .A, dTerminalVertex .u⟩, ⟨cc5Next n c, .B, dTerminalVertex .v⟩),
    s(⟨c, .A, dTerminalVertex .v⟩, ⟨cc5Next n c, .B, dTerminalVertex .x⟩),
    s(⟨c, .B, dTerminalVertex .y⟩, ⟨cc5Next n c, .A, dTerminalVertex .x⟩),
    s(⟨c, .B, dTerminalVertex .u⟩, ⟨cc5Next n c, .A, dTerminalVertex .y⟩) }

def cc5ColChargedEdges (n : Nat) [NeZero (4 * n)] (c : Fin (4 * n)) : Finset (Sym2 (CC5Vertex n)) :=
  cc5ColInternalEdges n c .A ∪ cc5ColInternalEdges n c .B ∪ {cc5ColRungEdge n c} ∪ cc5ColSeamEdges n c

def cc5LiftChargedBlockEdges (n : Nat) (hn : 2 <= n) (i : Fin n) :
    Finset (Sym2 (CC5Vertex n)) :=
  haveI : NeZero (4 * n) := ⟨by omega⟩
  Finset.univ.biUnion (fun r : Fin 4 => cc5ColChargedEdges n (cc5BlockCol n i r))

def cc5LiftRestrictedBlockState (n : Nat) (hn : 2 <= n)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (i : Fin n) :
    MatchingBlockState (CC5Vertex n) 4 where
  edgeSet := fun j =>
    match j with
    | 0 => M1.val ∩ cc5LiftChargedBlockEdges n hn i
    | 1 => M2.val ∩ cc5LiftChargedBlockEdges n hn i
    | 2 => M3.val ∩ cc5LiftChargedBlockEdges n hn i
  boundarySignature := fun _ => ∅

lemma cc5LiftRestrictedBlockState_sound (n : Nat) (hn : 2 <= n)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (i : Fin n) (j : Fin 3) :
    (cc5LiftRestrictedBlockState n hn M1 M2 M3 i).edgeSet j ⊆
      (cc5Lift n).edgeFinset := by
  dsimp [cc5LiftRestrictedBlockState]
  fin_cases j
  · exact Finset.inter_subset_left.trans M1.property.1
  · exact Finset.inter_subset_left.trans M2.property.1
  · exact Finset.inter_subset_left.trans M3.property.1

lemma cc5Lift_adj_extB (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (i : Fin (4 * n)) (t : DTerminal) :
    (cc5Lift n).Adj (cc5PoleEmbedding n i .B (dTerminalVertex t)) (cc5ExtB n i t) := by
  have hpos : 0 < 4 * n := by omega
  dsimp only [cc5Lift]
  rw [dite_eq_left hpos]
  fin_cases t
  all_goals exact cc5Lift_adj_of_ext_B n hn i _ _ _ rfl

lemma cc5ColInternalEdges_subset (n : Nat) (hn : 2 ≤ n)
    (c : Fin (4 * n)) (side : CC5Side) :
    cc5ColInternalEdges n c side ⊆ (cc5Lift n).edgeFinset := by
  intro e he
  rw [cc5ColInternalEdges, Finset.mem_image] at he
  obtain ⟨e0, he0, rfl⟩ := he
  obtain ⟨u, v, rfl⟩ := sym2_exists e0
  have he0' : s(u, v) ∈ dInternalEdges := he0
  have hadj : dGraph.Adj u v := (dGraph_adj_iff u v).mpr he0'
  have hmap := (cc5PoleHom n hn c side).map_rel hadj
  exact SimpleGraph.mem_edgeFinset.mpr hmap

lemma cc5ColRungEdge_mem (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (c : Fin (4 * n)) :
    cc5ColRungEdge n c ∈ (cc5Lift n).edgeFinset := by
  dsimp [cc5ColRungEdge]
  have hadj := cc5Lift_adj_extA n hn c .w
  exact SimpleGraph.mem_edgeFinset.mpr hadj

lemma cc5ColSeamEdges_subset (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (c : Fin (4 * n)) :
    cc5ColSeamEdges n c ⊆ (cc5Lift n).edgeFinset := by
  intro e he
  rw [cc5ColSeamEdges] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact SimpleGraph.mem_edgeFinset.mpr (cc5Lift_adj_extA n hn c .u)
  · exact SimpleGraph.mem_edgeFinset.mpr (cc5Lift_adj_extA n hn c .v)
  · exact SimpleGraph.mem_edgeFinset.mpr (cc5Lift_adj_extB n hn c .y)
  · exact SimpleGraph.mem_edgeFinset.mpr (cc5Lift_adj_extB n hn c .u)

lemma cc5ColChargedEdges_subset_edgeFinset (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (c : Fin (4 * n)) :
    cc5ColChargedEdges n c ⊆ (cc5Lift n).edgeFinset := by
  dsimp [cc5ColChargedEdges]
  intro e he
  simp only [Finset.mem_union, Finset.mem_singleton] at he
  rcases he with ((he | he) | rfl) | he
  · exact cc5ColInternalEdges_subset n hn c .A he
  · exact cc5ColInternalEdges_subset n hn c .B he
  · exact cc5ColRungEdge_mem n hn c
  · exact cc5ColSeamEdges_subset n hn c he

lemma edgeFinset_subset_biUnion_cc5ColChargedEdges (n : Nat) (hn : 2 ≤ n) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    (cc5Lift n).edgeFinset ⊆ Finset.univ.biUnion (fun c : Fin (4 * n) => cc5ColChargedEdges n c) := by
  have : NeZero (4 * n) := ⟨by omega⟩
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he
  have hgraph : cc5Lift n = SimpleGraph.fromRel (cc5LiftRel n) := by
    dsimp only [cc5Lift]
    rw [dite_eq_left (by omega)]
  have hadj : (SimpleGraph.fromRel (cc5LiftRel n)).Adj e.out.1 e.out.2 := by
    have he_eq : e = s(e.out.1, e.out.2) := e.out_eq.symm
    rw [he_eq] at he
    rw [hgraph] at he
    exact he
  rw [SimpleGraph.fromRel_adj] at hadj
  have hrel_norm : cc5LiftRel n e.out.1 e.out.2 := by
    rcases hadj.2 with h | h
    · exact h
    · exact cc5LiftRel_symm n hn h
  rcases hrel_norm with ⟨hcol, hside, hadj_int⟩ | h_rung | h_seam
  · rw [Finset.mem_biUnion]
    refine ⟨e.out.1.1, Finset.mem_univ _, ?_⟩
    dsimp [cc5ColChargedEdges]
    simp only [Finset.mem_union, Finset.mem_singleton]
    have he0 : s(e.out.1.2.2, e.out.2.2.2) ∈ dInternalEdges := (dGraph_adj_iff _ _).mp hadj_int
    generalize hsa : e.out.1.2.1 = side
    cases side with
    | A =>
      refine Or.inl (Or.inl (Or.inl ?_))
      rw [cc5ColInternalEdges, Finset.mem_image]
      refine ⟨s(e.out.1.2.2, e.out.2.2.2), he0, ?_⟩
      calc
        Sym2.map (fun u => (⟨e.out.1.1, CC5Side.A, u⟩ : CC5Vertex n))
            s(e.out.1.2.2, e.out.2.2.2) =
            s((e.out.1.1, CC5Side.A, e.out.1.2.2),
              (e.out.1.1, CC5Side.A, e.out.2.2.2)) := by rw [Sym2.map_mk]
        _ = s(e.out.1, e.out.2) := by
          apply Sym2.eq_iff.mpr
          left
          refine ⟨Prod.ext rfl (Prod.ext hsa.symm rfl), ?_⟩
          exact Prod.ext hcol (Prod.ext (hsa.symm.trans hside) (by rfl))
        _ = e := e.out_eq
    | B =>
      refine Or.inl (Or.inl (Or.inr ?_))
      rw [cc5ColInternalEdges, Finset.mem_image]
      refine ⟨s(e.out.1.2.2, e.out.2.2.2), he0, ?_⟩
      calc
        Sym2.map (fun u => (⟨e.out.1.1, CC5Side.B, u⟩ : CC5Vertex n))
            s(e.out.1.2.2, e.out.2.2.2) =
            s((e.out.1.1, CC5Side.B, e.out.1.2.2),
              (e.out.1.1, CC5Side.B, e.out.2.2.2)) := by rw [Sym2.map_mk]
        _ = s(e.out.1, e.out.2) := by
          apply Sym2.eq_iff.mpr
          left
          refine ⟨Prod.ext rfl (Prod.ext hsa.symm rfl), ?_⟩
          exact Prod.ext hcol (Prod.ext (hsa.symm.trans hside) (by rfl))
        _ = e := e.out_eq
  · obtain ⟨i, h1 | h2⟩ := h_rung
    · rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ _, ?_⟩
      dsimp [cc5ColChargedEdges]
      simp only [Finset.mem_union, Finset.mem_singleton]
      refine Or.inl (Or.inr ?_)
      calc
        e = s(e.out.1, e.out.2) := e.out_eq.symm
        _ = cc5ColRungEdge n i := by rw [h1.1, h1.2]; simp [cc5ColRungEdge]
    · rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ _, ?_⟩
      dsimp [cc5ColChargedEdges]
      simp only [Finset.mem_union, Finset.mem_singleton]
      refine Or.inl (Or.inr ?_)
      calc
        e = s(e.out.1, e.out.2) := e.out_eq.symm
        _ = s((i, .B, dTerminalVertex .w), (i, .A, dTerminalVertex .w)) := by
          rw [h2.1, h2.2]
        _ = cc5ColRungEdge n i := by rw [Sym2.eq_swap]; simp [cc5ColRungEdge]
  · obtain ⟨i, hcase⟩ := h_seam
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    dsimp [cc5ColChargedEdges]
    simp only [Finset.mem_union, Finset.mem_singleton]
    refine Or.inr ?_
    rw [cc5ColSeamEdges]
    rcases hcase with
      h | h | h | h | h | h | h | h
    · rw [e.out_eq.symm.trans (congrArg₂ (fun x y => s(x, y)) h.1 h.2)]; simp
    · rw [e.out_eq.symm.trans (congrArg₂ (fun x y => s(x, y)) h.2 h.1), Sym2.eq_swap]; simp
    · rw [e.out_eq.symm.trans (congrArg₂ (fun x y => s(x, y)) h.1 h.2)]; simp
    · rw [e.out_eq.symm.trans (congrArg₂ (fun x y => s(x, y)) h.2 h.1), Sym2.eq_swap]; simp
    · rw [e.out_eq.symm.trans (congrArg₂ (fun x y => s(x, y)) h.1 h.2)]; simp
    · rw [e.out_eq.symm.trans (congrArg₂ (fun x y => s(x, y)) h.2 h.1), Sym2.eq_swap]; simp
    · rw [e.out_eq.symm.trans (congrArg₂ (fun x y => s(x, y)) h.1 h.2)]; simp
    · rw [e.out_eq.symm.trans (congrArg₂ (fun x y => s(x, y)) h.2 h.1), Sym2.eq_swap]; simp

lemma biUnion_cc5ColChargedEdges_eq_biUnion_chargedBlockEdges (n : Nat) (hn : 2 ≤ n) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    (Finset.univ.biUnion (fun c : Fin (4 * n) => cc5ColChargedEdges n c) : Finset (Sym2 (CC5Vertex n))) =
      Finset.univ.biUnion (cc5LiftChargedBlockEdges n hn) := by
  have : NeZero (4 * n) := ⟨by omega⟩
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    have hi : c.val / 4 < n := by
      have hc_lt := c.isLt
      omega
    have hr : c.val % 4 < 4 := by omega
    let i : Fin n := ⟨c.val / 4, hi⟩
    let r : Fin 4 := ⟨c.val % 4, hr⟩
    have hcol : cc5BlockCol n i r = c := by
      ext
      dsimp [cc5BlockCol, i, r]
      exact Nat.div_add_mod c.val 4
    refine ⟨i, ?_⟩
    dsimp [cc5LiftChargedBlockEdges]
    rw [Finset.mem_biUnion]
    refine ⟨r, Finset.mem_univ _, ?_⟩
    rw [hcol]
    exact hc
  · rintro ⟨i, hi⟩
    dsimp [cc5LiftChargedBlockEdges] at hi
    rw [Finset.mem_biUnion] at hi
    obtain ⟨r, -, hr⟩ := hi
    exact ⟨cc5BlockCol n i r, hr⟩

lemma cc5LiftChargedBlockEdges_cover (n : Nat) (hn : 2 <= n) :
    (cc5Lift n).edgeFinset =
      Finset.univ.biUnion (cc5LiftChargedBlockEdges n hn) := by
  have : NeZero (4 * n) := ⟨by omega⟩
  rw [← biUnion_cc5ColChargedEdges_eq_biUnion_chargedBlockEdges n hn]
  ext e
  constructor
  · exact fun he => (edgeFinset_subset_biUnion_cc5ColChargedEdges n hn) he
  · intro he
    rw [Finset.mem_biUnion] at he
    obtain ⟨c, -, hc⟩ := he
    exact cc5ColChargedEdges_subset_edgeFinset n hn c hc

lemma cc5ColChargedEdges_mem_cases (n : Nat) [NeZero (4 * n)]
    (c : Fin (4 * n)) (u v : CC5Vertex n) (he : s(u, v) ∈ cc5ColChargedEdges n c) :
    (u.1 = c ∧ v.1 = c) ∨
    (u.1 = c ∧ v.1 = cc5Next n c ∧
      ((u.2.1 = .A ∧ (u.2.2 = dTerminalVertex .u ∨ u.2.2 = dTerminalVertex .v)) ∨
       (u.2.1 = .B ∧ (u.2.2 = dTerminalVertex .y ∨ u.2.2 = dTerminalVertex .u))) ∧
      ((v.2.1 = .B ∧ (v.2.2 = dTerminalVertex .v ∨ v.2.2 = dTerminalVertex .x)) ∨
       (v.2.1 = .A ∧ (v.2.2 = dTerminalVertex .x ∨ v.2.2 = dTerminalVertex .y)))) ∨
    (v.1 = c ∧ u.1 = cc5Next n c ∧
      ((v.2.1 = .A ∧ (v.2.2 = dTerminalVertex .u ∨ v.2.2 = dTerminalVertex .v)) ∨
       (v.2.1 = .B ∧ (v.2.2 = dTerminalVertex .y ∨ v.2.2 = dTerminalVertex .u))) ∧
      ((u.2.1 = .B ∧ (u.2.2 = dTerminalVertex .v ∨ u.2.2 = dTerminalVertex .x)) ∨
       (u.2.1 = .A ∧ (u.2.2 = dTerminalVertex .x ∨ u.2.2 = dTerminalVertex .y)))) := by
  dsimp [cc5ColChargedEdges] at he
  simp only [Finset.mem_union, Finset.mem_singleton] at he
  rcases he with ((he | he) | he) | he
  · rw [cc5ColInternalEdges, Finset.mem_image] at he
    obtain ⟨e0, -, he_eq⟩ := he
    obtain ⟨x, y, rfl⟩ := sym2_exists e0
    have h_sym : s((⟨c, .A, x⟩ : CC5Vertex n), (⟨c, .A, y⟩ : CC5Vertex n)) = s(u, v) := by
      simpa only [Sym2.map_mk] using he_eq
    rw [Sym2.eq_iff] at h_sym
    rcases h_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(congrArg (fun z : CC5Vertex n => z.1) h1).symm,
        (congrArg (fun z : CC5Vertex n => z.1) h2).symm⟩
    · exact Or.inl ⟨(congrArg (fun z : CC5Vertex n => z.1) h2).symm,
        (congrArg (fun z : CC5Vertex n => z.1) h1).symm⟩
  · rw [cc5ColInternalEdges, Finset.mem_image] at he
    obtain ⟨e0, -, he_eq⟩ := he
    obtain ⟨x, y, rfl⟩ := sym2_exists e0
    have h_sym : s((⟨c, .B, x⟩ : CC5Vertex n), (⟨c, .B, y⟩ : CC5Vertex n)) = s(u, v) := by
      simpa only [Sym2.map_mk] using he_eq
    rw [Sym2.eq_iff] at h_sym
    rcases h_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(congrArg (fun z : CC5Vertex n => z.1) h1).symm,
        (congrArg (fun z : CC5Vertex n => z.1) h2).symm⟩
    · exact Or.inl ⟨(congrArg (fun z : CC5Vertex n => z.1) h2).symm,
        (congrArg (fun z : CC5Vertex n => z.1) h1).symm⟩
  · dsimp [cc5ColRungEdge] at he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · rw [cc5ColSeamEdges] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he | he | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, Or.inr rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, Or.inr rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, Or.inl rfl⟩, Or.inr ⟨rfl, Or.inl rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, Or.inl rfl⟩, Or.inr ⟨rfl, Or.inl rfl⟩⟩)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, Or.inr rfl⟩, Or.inr ⟨rfl, Or.inr rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, Or.inr rfl⟩, Or.inr ⟨rfl, Or.inr rfl⟩⟩)

lemma cc5Next_ne_self_of_two_le (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c : Fin (4 * n)) :
    cc5Next n c ≠ c := by
  rw [cc5Next_eq_add n c (by omega)]
  intro h
  have hzero : (1 : Fin (4 * n)) = 0 := by
    apply add_left_cancel (a := c)
    simp at h
  have hval := congrArg Fin.val hzero
  simp [Nat.mod_eq_of_lt (by omega : 1 < 4 * n)] at hval

lemma cc5Next_next_ne_self_of_two_le (n : Nat) [NeZero (4 * n)]
    (hn : 2 ≤ n) (c : Fin (4 * n)) : cc5Next n (cc5Next n c) ≠ c := by
  rw [cc5Next_eq_add n c (by omega), cc5Next_eq_add n (c + 1) (by omega)]
  intro h
  have hzero : (1 + 1 : Fin (4 * n)) = 0 := by
    apply add_left_cancel (a := c)
    simpa [add_assoc] using h
  have hval := congrArg Fin.val hzero
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < 4 * n)] at hval

lemma cc5ColChargedEdges_disjoint (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    {c1 c2 : Fin (4 * n)} (hneq : c1 ≠ c2) :
    Disjoint (cc5ColChargedEdges n c1) (cc5ColChargedEdges n c2) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨u, v, rfl⟩ := sym2_exists e
  have hcases1 := cc5ColChargedEdges_mem_cases n c1 u v he1
  have hcases2 := cc5ColChargedEdges_mem_cases n c2 u v he2
  have hnext1 := cc5Next_ne_self_of_two_le n hn c1
  have hnext2 := cc5Next_ne_self_of_two_le n hn c2
  rcases hcases1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1, _, _⟩ | ⟨hv1, hu1, _, _⟩
  · rcases hcases2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2, _, _⟩ | ⟨hv2, hu2, _, _⟩
    · exact hneq (hu1.symm.trans hu2)
    · exact hnext2 ((hv1.symm.trans hv2).symm.trans (hu1.symm.trans hu2))
    · exact hnext2 ((hu1.symm.trans hu2).symm.trans (hv1.symm.trans hv2))
  · rcases hcases2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2, _, _⟩ | ⟨hv2, hu2, _, _⟩
    · exact hnext1 ((hv1.symm.trans hv2).trans (hu1.symm.trans hu2).symm)
    · exact hneq (hu1.symm.trans hu2)
    ·
      have h12 : c1 = cc5Next n c2 := hu1.symm.trans hu2
      have h21 : cc5Next n c1 = c2 := hv1.symm.trans hv2
      have hnext := congrArg (cc5Next n) h12
      exact cc5Next_next_ne_self_of_two_le n hn c2 (hnext.symm.trans h21)
  · rcases hcases2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2, _, _⟩ | ⟨hv2, hu2, _, _⟩
    · exact hnext1 ((hu1.symm.trans hu2).trans (hv1.symm.trans hv2).symm)
    ·
      have h12 : c1 = cc5Next n c2 := hv1.symm.trans hv2
      have h21 : cc5Next n c1 = c2 := hu1.symm.trans hu2
      have hnext := congrArg (cc5Next n) h12
      exact cc5Next_next_ne_self_of_two_le n hn c2 (hnext.symm.trans h21)
    · exact hneq (hv1.symm.trans hv2)

lemma cc5LiftChargedBlockEdges_disjoint (n : Nat) (hn : 2 <= n) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
      (cc5LiftChargedBlockEdges n hn) := by
  have : NeZero (4 * n) := ⟨by omega⟩
  intro i1 _ i2 _ hneq
  change Disjoint
    (Finset.univ.biUnion (fun r : Fin 4 => cc5ColChargedEdges n (cc5BlockCol n i1 r)))
    (Finset.univ.biUnion (fun r : Fin 4 => cc5ColChargedEdges n (cc5BlockCol n i2 r)))
  rw [Finset.disjoint_biUnion_left]
  intro r1 _
  rw [Finset.disjoint_biUnion_right]
  intro r2 _
  have hcol_neq : cc5BlockCol n i1 r1 ≠ cc5BlockCol n i2 r2 := by
    intro hcol
    have hval : 4 * i1.val + r1.val = 4 * i2.val + r2.val := by
      exact congrArg Fin.val hcol
    have hr1 := r1.isLt
    have hr2 := r2.isLt
    have hi : i1.val = i2.val := by omega
    exact hneq (Fin.ext hi)
  exact cc5ColChargedEdges_disjoint n hn hcol_neq

lemma cc5LiftRestrictedBlockState_complete (n : Nat) (hn : 2 <= n)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) :
    M1.val ∪ M2.val ∪ M3.val =
      decodeMatchingBlockStates
        (fun i => cc5LiftRestrictedBlockState n hn M1 M2 M3 i) 0 ∪
      decodeMatchingBlockStates
        (fun i => cc5LiftRestrictedBlockState n hn M1 M2 M3 i) 1 ∪
      decodeMatchingBlockStates
        (fun i => cc5LiftRestrictedBlockState n hn M1 M2 M3 i) 2 := by
  have hcov := cc5LiftChargedBlockEdges_cover n hn
  have hM (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (j : Fin 3)
      (hj : (fun i => (cc5LiftRestrictedBlockState n hn M1 M2 M3 i).edgeSet j) =
        (fun i => M.val ∩ cc5LiftChargedBlockEdges n hn i)) :
      decodeMatchingBlockStates (fun i => cc5LiftRestrictedBlockState n hn M1 M2 M3 i) j = M.val := by
    dsimp [decodeMatchingBlockStates]
    simp_rw [hj]
    rw [← Finset.inter_biUnion, ← hcov, Finset.inter_eq_left.mpr M.property.1]
  have h0 : decodeMatchingBlockStates (fun i => cc5LiftRestrictedBlockState n hn M1 M2 M3 i) 0 = M1.val := by
    apply hM M1 0; ext i; rfl
  have h1 : decodeMatchingBlockStates (fun i => cc5LiftRestrictedBlockState n hn M1 M2 M3 i) 1 = M2.val := by
    apply hM M2 1; ext i; rfl
  have h2 : decodeMatchingBlockStates (fun i => cc5LiftRestrictedBlockState n hn M1 M2 M3 i) 2 = M3.val := by
    apply hM M3 2; ext i; rfl
  rw [h0, h1, h2]

@[simp] lemma cc5LiftRestrictedBlockState_edgeSet_zero (n : Nat) (hn : 2 <= n)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (i : Fin n) :
    (cc5LiftRestrictedBlockState n hn M1 M2 M3 i).edgeSet 0 =
      M1.val ∩ cc5LiftChargedBlockEdges n hn i := rfl

@[simp] lemma cc5LiftRestrictedBlockState_edgeSet_one (n : Nat) (hn : 2 <= n)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (i : Fin n) :
    (cc5LiftRestrictedBlockState n hn M1 M2 M3 i).edgeSet 1 =
      M2.val ∩ cc5LiftChargedBlockEdges n hn i := rfl

@[simp] lemma cc5LiftRestrictedBlockState_edgeSet_two (n : Nat) (hn : 2 <= n)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (i : Fin n) :
    (cc5LiftRestrictedBlockState n hn M1 M2 M3 i).edgeSet 2 =
      M3.val ∩ cc5LiftChargedBlockEdges n hn i := rfl

lemma cc5LiftRestrictedBlockState_charged_uncovered_eq (n : Nat) (hn : 2 <= n)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (i : Fin n) :
    (cc5LiftRestrictedBlockState n hn M1 M2 M3 i).chargedUncovered
        (cc5LiftChargedBlockEdges n hn i) =
      cc5LiftChargedBlockEdges n hn i \
        (M1.val ∪ M2.val ∪ M3.val) := by
  dsimp [MatchingBlockState.chargedUncovered]
  rw [← Finset.union_inter_distrib_right, ← Finset.union_inter_distrib_right]
  rw [Finset.sdiff_inter_self_right]

inductive CC5TemplateEdge
  | internal (side : CC5Side) (u v : DVertexCC5)
  | rung
  | seam (s1 : CC5Side) (u : DVertexCC5) (s2 : CC5Side) (v : DVertexCC5)
  deriving DecidableEq, Fintype, Repr

def realizeCC5TemplateEdge (n : Nat) [NeZero (4 * n)] (c : Fin (4 * n)) :
    CC5TemplateEdge -> Sym2 (CC5Vertex n)
  | .internal side u v => s(⟨c, side, u⟩, ⟨c, side, v⟩)
  | .rung => s(⟨c, .A, dTerminalVertex .w⟩, ⟨c, .B, dTerminalVertex .w⟩)
  | .seam s1 u s2 v => s(⟨c, s1, u⟩, ⟨cc5Next n c, s2, v⟩)

def cc5TemplateEdges (j : Fin 3) (r : Fin 4) : List CC5TemplateEdge :=
  match j, r with
  | 0, 0 => [.internal .A 0 1, .internal .A 2 5, .internal .A 3 4, .internal .A 6 8, .internal .A 7 9, .internal .A 10 11, .internal .A 13 16, .internal .A 14 15, .internal .A 17 22, .internal .A 18 19, .internal .A 20 23, .internal .A 21 24, .internal .B 1 3, .internal .B 2 6, .internal .B 4 8, .internal .B 5 7, .internal .B 9 14, .internal .B 10 13, .internal .B 11 15, .internal .B 16 17, .internal .B 18 19, .internal .B 20 23, .internal .B 21 24, .rung, .seam .B 0 .A 22, .seam .B 22 .A 23]
  | 0, 1 => [.internal .A 0 1, .internal .A 3 5, .internal .A 4 24, .internal .A 6 8, .internal .A 7 9, .internal .A 10 11, .internal .A 12 14, .internal .A 13 16, .internal .A 15 19, .internal .A 17 21, .internal .A 18 20, .internal .B 1 3, .internal .B 2 6, .internal .B 4 8, .internal .B 5 7, .internal .B 9 13, .internal .B 10 11, .internal .B 12 14, .internal .B 15 19, .internal .B 16 23, .internal .B 17 22, .internal .B 18 20, .internal .B 21 24, .seam .A 2 .B 23, .seam .B 0 .A 22]
  | 0, 2 => [.internal .A 0 7, .internal .A 1 6, .internal .A 3 5, .internal .A 4 8, .internal .A 9 13, .internal .A 10 11, .internal .A 14 15, .internal .A 16 23, .internal .A 17 21, .internal .A 18 20, .internal .A 19 24, .internal .B 0 1, .internal .B 2 6, .internal .B 3 4, .internal .B 5 7, .internal .B 8 11, .internal .B 9 14, .internal .B 10 13, .internal .B 15 19, .internal .B 16 17, .internal .B 18 20, .internal .B 21 24, .rung, .seam .A 2 .B 23, .seam .B 22 .A 23]
  | 0, 3 => [.internal .A 0 1, .internal .A 2 5, .internal .A 3 4, .internal .A 6 8, .internal .A 7 9, .internal .A 10 11, .internal .A 12 14, .internal .A 13 16, .internal .A 15 19, .internal .A 17 22, .internal .A 18 20, .internal .A 21 24, .internal .B 0 1, .internal .B 2 5, .internal .B 3 4, .internal .B 6 8, .internal .B 7 9, .internal .B 10 13, .internal .B 11 15, .internal .B 12 14, .internal .B 16 17, .internal .B 18 22, .internal .B 19 24, .internal .B 20 21]
  | 1, 0 => [.internal .A 0 7, .internal .A 1 6, .internal .A 3 5, .internal .A 4 8, .internal .A 9 14, .internal .A 10 13, .internal .A 11 15, .internal .A 16 23, .internal .A 17 21, .internal .A 18 20, .internal .A 19 24, .internal .B 0 1, .internal .B 2 5, .internal .B 3 4, .internal .B 6 8, .internal .B 7 9, .internal .B 10 11, .internal .B 13 16, .internal .B 14 15, .internal .B 17 21, .internal .B 18 20, .internal .B 19 24, .rung, .seam .A 2 .B 23, .seam .B 22 .A 23]
  | 1, 1 => [.internal .A 0 7, .internal .A 1 6, .internal .A 2 5, .internal .A 3 4, .internal .A 8 11, .internal .A 9 13, .internal .A 10 12, .internal .A 14 15, .internal .A 16 17, .internal .A 18 22, .internal .A 19 24, .internal .A 20 21, .internal .B 0 1, .internal .B 2 5, .internal .B 3 4, .internal .B 6 8, .internal .B 7 9, .internal .B 10 13, .internal .B 11 15, .internal .B 12 14, .internal .B 16 17, .internal .B 18 22, .internal .B 19 24, .internal .B 20 21]
  | 1, 2 => [.internal .A 0 1, .internal .A 2 6, .internal .A 3 4, .internal .A 5 7, .internal .A 8 11, .internal .A 9 14, .internal .A 10 13, .internal .A 15 19, .internal .A 16 17, .internal .A 18 22, .internal .A 20 23, .internal .A 21 24, .internal .B 0 7, .internal .B 1 3, .internal .B 2 5, .internal .B 4 24, .internal .B 6 8, .internal .B 9 13, .internal .B 10 11, .internal .B 14 15, .internal .B 16 23, .internal .B 17 22, .internal .B 18 19, .internal .B 20 21, .rung]
  | 1, 3 => [.internal .A 0 7, .internal .A 1 6, .internal .A 3 5, .internal .A 4 8, .internal .A 9 14, .internal .A 10 12, .internal .A 11 15, .internal .A 13 16, .internal .A 17 21, .internal .A 18 22, .internal .A 19 24, .internal .A 20 23, .internal .B 1 3, .internal .B 2 6, .internal .B 4 8, .internal .B 5 7, .internal .B 9 13, .internal .B 10 11, .internal .B 12 14, .internal .B 15 19, .internal .B 16 23, .internal .B 17 22, .internal .B 18 20, .internal .B 21 24, .seam .A 2 .B 23, .seam .B 0 .A 22]
  | 2, 0 => [.internal .A 1 3, .internal .A 2 6, .internal .A 4 24, .internal .A 5 7, .internal .A 8 11, .internal .A 9 13, .internal .A 10 12, .internal .A 14 15, .internal .A 16 17, .internal .A 18 19, .internal .A 20 21, .internal .B 0 7, .internal .B 1 6, .internal .B 3 5, .internal .B 4 24, .internal .B 8 11, .internal .B 9 13, .internal .B 10 12, .internal .B 14 15, .internal .B 16 23, .internal .B 17 22, .internal .B 18 19, .internal .B 20 21, .seam .A 0 .B 2]
  | 2, 1 => [.internal .A 1 3, .internal .A 2 6, .internal .A 4 8, .internal .A 5 7, .internal .A 9 14, .internal .A 10 12, .internal .A 11 15, .internal .A 13 16, .internal .A 17 22, .internal .A 18 19, .internal .A 20 23, .internal .A 21 24, .internal .B 0 7, .internal .B 1 6, .internal .B 3 5, .internal .B 4 24, .internal .B 8 11, .internal .B 9 14, .internal .B 10 12, .internal .B 13 16, .internal .B 15 19, .internal .B 17 21, .internal .B 18 22, .internal .B 20 23, .seam .A 0 .B 2]
  | 2, 2 => [.internal .A 1 3, .internal .A 2 5, .internal .A 4 24, .internal .A 6 8, .internal .A 7 9, .internal .A 10 13, .internal .A 11 15, .internal .A 12 14, .internal .A 16 23, .internal .A 17 22, .internal .A 18 19, .internal .A 20 21, .internal .B 0 7, .internal .B 1 6, .internal .B 3 5, .internal .B 4 8, .internal .B 9 14, .internal .B 10 12, .internal .B 11 15, .internal .B 13 16, .internal .B 17 21, .internal .B 18 22, .internal .B 19 24, .internal .B 20 23, .seam .A 0 .B 2]
  | 2, 3 => [.internal .A 1 3, .internal .A 2 6, .internal .A 4 24, .internal .A 5 7, .internal .A 8 11, .internal .A 9 13, .internal .A 10 12, .internal .A 14 15, .internal .A 16 23, .internal .A 17 22, .internal .A 18 19, .internal .A 20 21, .internal .B 1 6, .internal .B 3 5, .internal .B 4 24, .internal .B 7 9, .internal .B 8 11, .internal .B 10 12, .internal .B 13 16, .internal .B 14 15, .internal .B 17 21, .internal .B 18 19, .internal .B 20 23, .seam .A 0 .B 2, .seam .B 0 .A 22, .seam .B 22 .A 23]

def CC5TemplateEdge.isValid : CC5TemplateEdge -> Bool
  | .internal _side u v => decide (s(u, v) ∈ dInternalEdges)
  | .rung => true
  | .seam .A 0 .B 2 => true
  | .seam .A 2 .B 23 => true
  | .seam .B 22 .A 23 => true
  | .seam .B 0 .A 22 => true
  | _ => false

lemma cc5TemplateEdge_valid (j : Fin 3) (r : Fin 4) (e : CC5TemplateEdge)
    (he : e ∈ cc5TemplateEdges j r) : e.isValid = true := by
  have hall : (cc5TemplateEdges j r).all CC5TemplateEdge.isValid = true := by
    fin_cases j <;> fin_cases r <;> rfl
  exact List.all_eq_true.mp hall e he

lemma realizeCC5TemplateEdge_mem_edgeFinset (n : Nat) (hn : 2 <= n) (c : Fin (4 * n))
    (e : CC5TemplateEdge) (he : e.isValid = true) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    realizeCC5TemplateEdge n c e ∈ (cc5Lift n).edgeFinset := by
  have : NeZero (4 * n) := ⟨by omega⟩
  cases e with
  | internal side u v =>
    dsimp [CC5TemplateEdge.isValid] at he
    have he' : s(u, v) ∈ dInternalEdges := of_decide_eq_true he
    have hadj : dGraph.Adj u v := (dGraph_adj_iff u v).mpr he'
    have hhom := (cc5PoleHom n hn c side).map_rel hadj
    exact SimpleGraph.mem_edgeFinset.mpr hhom
  | rung =>
    dsimp [realizeCC5TemplateEdge]
    have hadj := cc5Lift_adj_extA n hn c .w
    exact SimpleGraph.mem_edgeFinset.mpr hadj
  | seam s1 u s2 v =>
    dsimp [realizeCC5TemplateEdge]
    cases s1 <;> cases s2
    · have hcon : (CC5TemplateEdge.seam CC5Side.A u CC5Side.A v).isValid = false := by
        revert u v; decide
      rw [hcon] at he; contradiction
    · dsimp [CC5TemplateEdge.isValid] at he
      have hcases : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 23) := by
        revert u v he; decide
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hadj := cc5Lift_adj_extA n hn c .u
        exact SimpleGraph.mem_edgeFinset.mpr hadj
      · have hadj := cc5Lift_adj_extA n hn c .v
        exact SimpleGraph.mem_edgeFinset.mpr hadj
    · dsimp [CC5TemplateEdge.isValid] at he
      have hcases : (u = 22 ∧ v = 23) ∨ (u = 0 ∧ v = 22) := by
        revert u v he; decide
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hadj := cc5Lift_adj_extB n hn c .y
        exact SimpleGraph.mem_edgeFinset.mpr hadj
      · have hadj := cc5Lift_adj_extB n hn c .u
        exact SimpleGraph.mem_edgeFinset.mpr hadj
    · have hcon : (CC5TemplateEdge.seam CC5Side.B u CC5Side.B v).isValid = false := by
        revert u v; decide
      rw [hcon] at he; contradiction

/-- Raw periodic edge sets decoded from the recorded four-state tight cycle.
The separate validity theorem below is the only place where local incidence
and the exact union cardinality have to be checked. -/
def cc5AttainingBlockState (n : Nat) (hn : 2 <= n) (i : Fin n) :
    MatchingBlockState (CC5Vertex n) 4 where
  edgeSet := fun j =>
    haveI : NeZero (4 * n) := ⟨by omega⟩
    Finset.univ.biUnion (fun r : Fin 4 =>
      (cc5TemplateEdges j r).toFinset.image (realizeCC5TemplateEdge n (cc5BlockCol n i r)))
  boundarySignature := fun _ => ∅

noncomputable def cc5AttainingEdgeSet (n : Nat) (hn : 2 <= n) (j : Fin 3) :
    Finset (Sym2 (CC5Vertex n)) := by
  exact decodeMatchingBlockStates (cc5AttainingBlockState n hn) j

/-- Data-only certificate assembled from the three raw periodic edge sets. -/
noncomputable def cc5AttainingCertificate (n : Nat) (hn : 2 <= n) :
    MatchingTripleCertificate (cc5Lift n) where
  first := cc5AttainingEdgeSet n hn 0
  second := cc5AttainingEdgeSet n hn 1
  third := cc5AttainingEdgeSet n hn 2
  covered := 278 * n

/-- The local gluing and exact-cardinality obligation for the tight cycle. -/
lemma cc5AttainingEdgeSet_subset (n : Nat) (hn : 2 <= n) (j : Fin 3) :
    cc5AttainingEdgeSet n hn j ⊆ (cc5Lift n).edgeFinset := by
  have : NeZero (4 * n) := ⟨by omega⟩
  intro e he
  dsimp [cc5AttainingEdgeSet, decodeMatchingBlockStates, cc5AttainingBlockState] at he
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
  rcases he with ⟨i, r, e0, he0, rfl⟩
  have hvalid := cc5TemplateEdge_valid j r e0 (List.mem_toFinset.mp he0)
  exact realizeCC5TemplateEdge_mem_edgeFinset n hn (cc5BlockCol n i r) e0 hvalid

/-! ### Realization combinatorics

The attaining edge sets are realized from the recorded template lists.  The
lemmas below reduce the global incidence and cardinality obligations to finite
checks on those lists. -/

lemma cc5Vertex_fst_eq {n : Nat} {a : Fin (4 * n)} {s1 : CC5Side} {u : DVertexCC5}
    {z : CC5Vertex n} (h : (⟨a, s1, u⟩ : CC5Vertex n) = z) : a = z.1 := by
  simpa using congrArg (fun w : CC5Vertex n => w.1) h

lemma cc5Prev_ne_self (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c : Fin (4 * n)) :
    cc5Prev n c ≠ c := by
  intro h
  have h1 : cc5Next n (cc5Prev n c) = c := cc5Next_prev n hn c
  rw [h] at h1
  exact cc5Next_ne_self_of_two_le n hn c h1

/-- Boolean predicate: the realization of `e` at its own column contains the
vertex `(c, side, u)`. -/
def cc5OwnIncB (e : CC5TemplateEdge) (side : CC5Side) (u : DVertexCC5) : Bool :=
  match e with
  | .internal s' a b => side == s' && (u == a || u == b)
  | .rung => u == dTerminalVertex .w
  | .seam s1 a _ _ => side == s1 && u == a

/-- Boolean predicate: the realization of `e` at the previous column lands on
the vertex `(c, side, u)`. -/
def cc5LandIncB (e : CC5TemplateEdge) (side : CC5Side) (u : DVertexCC5) : Bool :=
  match e with
  | .seam _ _ s2 v => side == s2 && u == v
  | _ => false

lemma realize_own_mem_base (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c : Fin (4 * n))
    (e : CC5TemplateEdge) (side : CC5Side) (u : DVertexCC5) :
    (⟨c, side, u⟩ : CC5Vertex n) ∈ realizeCC5TemplateEdge n c e ↔
      cc5OwnIncB e side u = true := by
  have hnext : cc5Next n c ≠ c := cc5Next_ne_self_of_two_le n hn c
  cases e with
  | internal s' a b =>
    dsimp only [realizeCC5TemplateEdge, cc5OwnIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · simp only [Prod.mk.injEq, true_and] at h
        obtain ⟨hs, hu⟩ := h
        simp [hs, hu]
      · simp only [Prod.mk.injEq, true_and] at h
        obtain ⟨hs, hu⟩ := h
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
    dsimp only [realizeCC5TemplateEdge, cc5OwnIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · simp only [Prod.mk.injEq, true_and] at h
        obtain ⟨-, hu⟩ := h
        simp [hu]
      · simp only [Prod.mk.injEq, true_and] at h
        obtain ⟨-, hu⟩ := h
        simp [hu]
    · intro h
      have hu : u = dTerminalVertex .w := eq_of_beq h
      fin_cases side
      · refine Or.inl ?_
        simp [hu]
      · refine Or.inr ?_
        simp [hu]
  | seam s1 a s2 b =>
    dsimp only [realizeCC5TemplateEdge, cc5OwnIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · simp only [Prod.mk.injEq, true_and] at h
        obtain ⟨hs, hu⟩ := h
        subst hs; subst hu; simp
      · simp only [Prod.mk.injEq] at h
        obtain ⟨hcontra, -, -⟩ := h
        exact absurd hcontra.symm hnext
    · intro h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hs, hu⟩ := h
      refine Or.inl ?_
      simp [eq_of_beq hs, eq_of_beq hu]

lemma realize_landing_mem_base (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c : Fin (4 * n))
    (e : CC5TemplateEdge) (side : CC5Side) (u : DVertexCC5) :
    (⟨cc5Next n c, side, u⟩ : CC5Vertex n) ∈ realizeCC5TemplateEdge n c e ↔
      cc5LandIncB e side u = true := by
  have hnext : cc5Next n c ≠ c := cc5Next_ne_self_of_two_le n hn c
  cases e with
  | internal s' a b =>
    dsimp only [realizeCC5TemplateEdge, cc5LandIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨hcontra, -, -⟩ := h
        exact absurd hcontra hnext
      · simp only [Prod.mk.injEq] at h
        obtain ⟨hcontra, -, -⟩ := h
        exact absurd hcontra hnext
    · intro h
      exact absurd h (by simp)
  | rung =>
    dsimp only [realizeCC5TemplateEdge, cc5LandIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨hcontra, -, -⟩ := h
        exact absurd hcontra hnext
      · simp only [Prod.mk.injEq] at h
        obtain ⟨hcontra, -, -⟩ := h
        exact absurd hcontra hnext
    · intro h
      exact absurd h (by simp)
  | seam s1 a s2 b =>
    dsimp only [realizeCC5TemplateEdge, cc5LandIncB]
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨hcontra, -, -⟩ := h
        exact absurd hcontra hnext
      · simp only [Prod.mk.injEq, true_and] at h
        obtain ⟨hs, hu⟩ := h
        refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
        · simp [hs]
        · simp [hu]
    · intro h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hs, hu⟩ := h
      refine Or.inr ?_
      simp [eq_of_beq hs, eq_of_beq hu]

lemma realize_own_mem (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (e : CC5TemplateEdge)
    (v : CC5Vertex n) :
    v ∈ realizeCC5TemplateEdge n v.1 e ↔ cc5OwnIncB e v.2.1 v.2.2 = true := by
  rcases v with ⟨c, side, u⟩
  exact realize_own_mem_base n hn c e side u

lemma realize_landing_mem (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (e : CC5TemplateEdge)
    (v : CC5Vertex n) :
    v ∈ realizeCC5TemplateEdge n (cc5Prev n v.1) e ↔ cc5LandIncB e v.2.1 v.2.2 = true := by
  rcases v with ⟨c, side, u⟩
  have h := realize_landing_mem_base n hn (cc5Prev n c) e side u
  rw [cc5Next_prev n hn] at h
  exact h

lemma realizeCC5_mem_coord (n : Nat) [NeZero (4 * n)] (c : Fin (4 * n))
    (e : CC5TemplateEdge) (z : CC5Vertex n) (h : z ∈ realizeCC5TemplateEdge n c e) :
    z.1 = c ∨ z.1 = cc5Next n c := by
  cases e with
  | internal s' a b =>
    dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.mem_iff] at h
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inl (by rw [h])
  | rung =>
    dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.mem_iff] at h
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inl (by rw [h])
  | seam s1 a s2 b =>
    dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.mem_iff] at h
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])

/-- Boolean compatibility: two template edges realize to the same edge at a
common column only in these cases. -/
def cc5TeCompatB : CC5TemplateEdge → CC5TemplateEdge → Bool
  | .internal s a b, .internal s' a' b' =>
      s == s' && ((a == a' && b == b') || (a == b' && b == a'))
  | .rung, .rung => true
  | .seam s1 u s2 v, .seam s1' u' s2' v' =>
      s1 == s1' && u == u' && s2 == s2' && v == v'
  | _, _ => false

lemma realize_eq_or_compat (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c : Fin (4 * n))
    (e1 e2 : CC5TemplateEdge)
    (h : realizeCC5TemplateEdge n c e1 = realizeCC5TemplateEdge n c e2) :
    e1 = e2 ∨ cc5TeCompatB e1 e2 = true := by
  have hnext : cc5Next n c ≠ c := cc5Next_ne_self_of_two_le n hn c
  rcases e1 with ⟨sa, ua, va⟩ | _ | ⟨ta, pa, ta', qa⟩ <;>
    rcases e2 with ⟨sb, ub, vb⟩ | _ | ⟨tb, pb, tb', qb⟩
  · dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Prod.mk.injEq, true_and] at h1 h2
      obtain ⟨hsa, hua⟩ := h1
      obtain ⟨-, hvb⟩ := h2
      subst hua; subst hvb; subst hsa
      exact Or.inl rfl
    · simp only [Prod.mk.injEq, true_and] at h1 h2
      obtain ⟨hsa, hab⟩ := h1
      obtain ⟨-, hba⟩ := h2
      refine Or.inr ?_
      show (sa == sb && ((ua == ub && va == vb) || (ua == vb && va == ub))) = true
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · rw [hsa]; exact beq_self_eq_true sb
      · simp only [Bool.or_eq_true, Bool.and_eq_true]
        refine Or.inr ⟨?_, ?_⟩
        · rw [hab]; exact beq_self_eq_true vb
        · rw [hba]; exact beq_self_eq_true ub
  · dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Prod.mk.injEq, true_and] at h1 h2 <;>
      cases sa <;> simp_all
  · dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Prod.mk.injEq, true_and] at h1 h2
    · exact absurd h2.1.symm hnext
    · exact absurd h1.1.symm hnext
  · dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Prod.mk.injEq, true_and] at h1 h2 <;>
      cases sb <;> simp_all
  · exact Or.inl rfl
  · dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Prod.mk.injEq, true_and] at h1 h2
    · exact absurd h2.1.symm hnext
    · exact absurd h1.1.symm hnext
  · dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Prod.mk.injEq, true_and] at h1 h2
    · exact absurd h2.1 hnext
    · exact absurd h2.1 hnext
  · dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Prod.mk.injEq, true_and] at h1 h2
    · exact absurd h2.1 hnext
    · exact absurd h2.1 hnext
  · dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Prod.mk.injEq, true_and] at h1 h2
      obtain ⟨ht1, hp1⟩ := h1
      obtain ⟨ht2, hq1⟩ := h2
      subst hp1; subst hq1; subst ht1; subst ht2
      exact Or.inl rfl
    · simp only [Prod.mk.injEq] at h1
      exact absurd h1.1.symm hnext

lemma cc5TeCompatB_concat_all (r : Fin 4) :
    (cc5TemplateEdges 0 r ++ cc5TemplateEdges 1 r ++ cc5TemplateEdges 2 r).all
      (fun a => (cc5TemplateEdges 0 r ++ cc5TemplateEdges 1 r ++ cc5TemplateEdges 2 r).all
        (fun b => !(cc5TeCompatB a b) || a == b)) = true := by
  fin_cases r <;> rfl

lemma cc5TeCompatB_concat (r : Fin 4) (e1 e2 : CC5TemplateEdge)
    (h1 : e1 ∈ cc5TemplateEdges 0 r ++ cc5TemplateEdges 1 r ++ cc5TemplateEdges 2 r)
    (h2 : e2 ∈ cc5TemplateEdges 0 r ++ cc5TemplateEdges 1 r ++ cc5TemplateEdges 2 r)
    (h : cc5TeCompatB e1 e2 = true) : e1 = e2 := by
  have hall := cc5TeCompatB_concat_all r
  have h1' := List.all_eq_true.mp hall e1 h1
  have h2' := List.all_eq_true.mp h1' e2 h2
  rw [h] at h2'
  simpa using h2'

lemma realizeCC5_injOn_union (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c : Fin (4 * n))
    (r : Fin 4) :
    Set.InjOn (realizeCC5TemplateEdge n c)
      ↑((cc5TemplateEdges 0 r).toFinset ∪ (cc5TemplateEdges 1 r).toFinset ∪
        (cc5TemplateEdges 2 r).toFinset) := by
  have hconv : ∀ e : CC5TemplateEdge,
      e ∈ (cc5TemplateEdges 0 r).toFinset ∪ (cc5TemplateEdges 1 r).toFinset ∪
        (cc5TemplateEdges 2 r).toFinset →
      e ∈ cc5TemplateEdges 0 r ++ cc5TemplateEdges 1 r ++ cc5TemplateEdges 2 r := by
    intro e he
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_append] at he ⊢
    tauto
  intro e1 he1 e2 he2 heq
  rcases realize_eq_or_compat n hn c e1 e2 heq with h | h
  · exact h
  · exact cc5TeCompatB_concat r e1 e2 (hconv e1 (Finset.mem_coe.mp he1))
      (hconv e2 (Finset.mem_coe.mp he2)) h

lemma realizeCC5_injOn_list (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) (c : Fin (4 * n))
    (j : Fin 3) (r : Fin 4) :
    Set.InjOn (realizeCC5TemplateEdge n c) ↑((cc5TemplateEdges j r).toFinset) := by
  refine (realizeCC5_injOn_union n hn c r).mono ?_
  intro a ha
  simp only [Finset.mem_coe, List.mem_toFinset] at ha
  fin_cases j <;>
    simp only [Finset.mem_coe, Finset.mem_union, List.mem_toFinset] <;>
    simp_all

lemma realizeCC5_coord_pair (n : Nat) [NeZero (4 * n)] (c : Fin (4 * n))
    (e : CC5TemplateEdge) (x y : CC5Vertex n)
    (h : realizeCC5TemplateEdge n c e = s(x, y)) :
    (x.1 = c ∧ y.1 = c) ∨ (x.1 = c ∧ y.1 = cc5Next n c) ∨
      (x.1 = cc5Next n c ∧ y.1 = c) := by
  cases e with
  | internal s' a b =>
    dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(cc5Vertex_fst_eq h1).symm, (cc5Vertex_fst_eq h2).symm⟩
    · exact Or.inl ⟨(cc5Vertex_fst_eq h2).symm, (cc5Vertex_fst_eq h1).symm⟩
  | rung =>
    dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(cc5Vertex_fst_eq h1).symm, (cc5Vertex_fst_eq h2).symm⟩
    · exact Or.inl ⟨(cc5Vertex_fst_eq h2).symm, (cc5Vertex_fst_eq h1).symm⟩
  | seam s1 a s2 b =>
    dsimp only [realizeCC5TemplateEdge] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨(cc5Vertex_fst_eq h1).symm, (cc5Vertex_fst_eq h2).symm⟩)
    · exact Or.inr (Or.inr ⟨(cc5Vertex_fst_eq h2).symm, (cc5Vertex_fst_eq h1).symm⟩)

lemma realizeCC5_inj_of_col_ne (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    {c1 c2 : Fin (4 * n)} (hcol : c1 ≠ c2) (e1 e2 : CC5TemplateEdge) :
    realizeCC5TemplateEdge n c1 e1 ≠ realizeCC5TemplateEdge n c2 e2 := by
  have hnn2 : cc5Next n (cc5Next n c2) ≠ c2 := cc5Next_next_ne_self_of_two_le n hn c2
  have hinj : Function.Injective (cc5Next n) := cc5Next_injective n hn
  intro heq
  obtain ⟨x, y, hx⟩ := sym2_exists (realizeCC5TemplateEdge n c1 e1)
  rw [hx] at heq
  rcases realizeCC5_coord_pair n c1 e1 x y hx with
    (⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩) <;>
  rcases realizeCC5_coord_pair n c2 e2 x y heq.symm with
    (⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩)
  · exact hcol (hx1.symm.trans hx2)
  · exact hcol (hx1.symm.trans hx2)
  · exact hcol (hy1.symm.trans hy2)
  · exact hcol (hx1.symm.trans hx2)
  · exact hcol (hx1.symm.trans hx2)
  · have h12 : c1 = cc5Next n c2 := hx1.symm.trans hx2
    have h21 : cc5Next n c1 = c2 := hy1.symm.trans hy2
    rw [h12] at h21
    exact hnn2 h21
  · exact hcol (hy1.symm.trans hy2)
  · have h12 : c1 = cc5Next n c2 := hy1.symm.trans hy2
    have h21 : cc5Next n c1 = c2 := hx1.symm.trans hx2
    rw [h12] at h21
    exact hnn2 h21
  · exact hcol (hinj (hx1.symm.trans hx2))

/-- The residue class of a column index modulo 4. -/
def cc5ColState (n : Nat) (c : Fin (4 * n)) : Fin 4 :=
  ⟨c.val % 4, Nat.mod_lt c.val (by omega)⟩

lemma cc5BlockCol_eq_col (n : Nat) (i : Fin n) (r : Fin 4) :
    cc5ColState n (cc5BlockCol n i r) = r := by
  apply Fin.ext
  dsimp only [cc5ColState, cc5BlockCol]
  have hr := r.isLt
  omega

lemma cc5ColState_next (n : Nat) [NeZero (4 * n)] (_hn : 2 ≤ n) (c : Fin (4 * n)) :
    cc5ColState n (cc5Next n c) = cc5ColState n c + 1 := by
  apply Fin.ext
  have hdvd : (4 : Nat) ∣ 4 * n := by omega
  have h1 : (cc5Next n c).val = (c.val + 1) % (4 * n) := rfl
  have h2 : (cc5ColState n c + 1 : Fin 4).val = (c.val % 4 + 1) % 4 := by
    rw [Fin.val_add]; rfl
  show (cc5Next n c).val % 4 = (cc5ColState n c + 1 : Fin 4).val
  rw [h1, h2, Nat.mod_mod_of_dvd _ hdvd]
  omega

/-- Number of template edges in the `(j, r)` list whose realization at the
column itself contains the given local vertex. -/
def cc5OwnIncCount (j : Fin 3) (r : Fin 4) (side : CC5Side) (u : DVertexCC5) : Nat :=
  ((cc5TemplateEdges j r).toFinset.filter
    (fun e => cc5OwnIncB e side u = true)).card

/-- Number of template edges in the `(j, r)` list whose realization at the
previous column lands on the given local vertex. -/
def cc5LandIncCount (j : Fin 3) (r : Fin 4) (side : CC5Side) (u : DVertexCC5) : Nat :=
  ((cc5TemplateEdges j r).toFinset.filter
    (fun e => cc5LandIncB e side u = true)).card

/-- The recorded template data leaves exactly one incident edge per vertex:
the own-column count at state `r + 1` plus the landing count at state `r`. -/
lemma cc5_incidence_table (j : Fin 3) (r : Fin 4) (side : CC5Side) (u : DVertexCC5) :
    cc5OwnIncCount j (r + 1) side u + cc5LandIncCount j r side u = 1 := by
  revert j r side u
  decide

lemma cc5_image_filter_card {α : Type*} {β : Type*} [DecidableEq β]
    {f : α → β} {s : Finset α} {q : β → Prop} [DecidablePred q]
    (hinj : Set.InjOn f ↑s) :
    ((s.image f).filter q).card = (s.filter fun x => q (f x)).card := by
  have h : (s.image f).filter q = (s.filter fun x => q (f x)).image f := by
    ext e
    constructor
    · intro he
      obtain ⟨he_img, hq⟩ := Finset.mem_filter.mp he
      obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp he_img
      refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, hae⟩
      rw [hae]
      exact hq
    · intro he
      obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp he
      obtain ⟨ha', hq⟩ := Finset.mem_filter.mp ha
      rw [← hae]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha', rfl⟩, hq⟩
  have hinj' : Set.InjOn f ↑(s.filter fun x => q (f x)) := by
    intro a ha b hb hab
    exact hinj (Finset.mem_coe.mpr (Finset.mem_filter.mp ha).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1) hab
  rw [h, Finset.card_image_of_injOn hinj']

lemma cc5AttainingEdgeSet_eq_biUnion_col (n : Nat) [NeZero (4 * n)] (hn : 2 <= n)
    (j : Fin 3) :
    cc5AttainingEdgeSet n hn j =
      Finset.univ.biUnion (fun c : Fin (4 * n) =>
        (cc5TemplateEdges j (cc5ColState n c)).toFinset.image
          (realizeCC5TemplateEdge n c)) := by
  dsimp only [cc5AttainingEdgeSet, decodeMatchingBlockStates, cc5AttainingBlockState]
  ext e
  constructor
  · intro he
    rw [Finset.mem_biUnion] at he
    obtain ⟨i, -, he⟩ := he
    rw [Finset.mem_biUnion] at he
    obtain ⟨r, -, he⟩ := he
    obtain ⟨e0, he0, hae⟩ := Finset.mem_image.mp he
    refine Finset.mem_biUnion.mpr ⟨cc5BlockCol n i r, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨e0, ?_, hae⟩
    rw [cc5BlockCol_eq_col]
    exact he0
  · intro he
    rw [Finset.mem_biUnion] at he
    obtain ⟨c, -, he⟩ := he
    obtain ⟨e0, he0, hae⟩ := Finset.mem_image.mp he
    have hlt : c.val / 4 < n := by have hc := c.isLt; omega
    refine Finset.mem_biUnion.mpr ⟨(⟨c.val / 4, hlt⟩ : Fin n), Finset.mem_univ _, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨cc5ColState n c, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨e0, he0, ?_⟩
    have hcol : cc5BlockCol n (⟨c.val / 4, hlt⟩ : Fin n) (cc5ColState n c) = c := by
      apply Fin.ext
      dsimp only [cc5BlockCol, cc5ColState]
      have hc := c.isLt
      omega
    rw [hcol]
    exact hae

lemma cc5AttainingEdgeSet_incident (n : Nat) (hn : 2 <= n) (j : Fin 3) :
    ∀ v : CC5Vertex n,
      ((cc5AttainingEdgeSet n hn j).filter (fun e => v ∈ e)).card = 1 := by
  have : NeZero (4 * n) := ⟨by omega⟩
  intro v
  rw [cc5AttainingEdgeSet_eq_biUnion_col n hn j, Finset.filter_biUnion]
  have hempty : ∀ c : Fin (4 * n), c ≠ v.1 → c ≠ cc5Prev n v.1 →
      (((cc5TemplateEdges j (cc5ColState n c)).toFinset.image
          (realizeCC5TemplateEdge n c)).filter (fun e => v ∈ e)) = ∅ := by
    intro c hc1 hc2
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he_img, he_v⟩ := Finset.mem_filter.mp he
    obtain ⟨e0, -, hae⟩ := Finset.mem_image.mp he_img
    have hmem : v ∈ realizeCC5TemplateEdge n c e0 := by rw [hae]; exact he_v
    rcases realizeCC5_mem_coord n c e0 v hmem with h | h
    · exact hc1 h.symm
    · exact hc2 ((cc5Prev_next n hn c).symm.trans (by rw [h]))
  have hrestrict : (Finset.univ : Finset (Fin (4 * n))).biUnion
      (fun c : Fin (4 * n) =>
        ((cc5TemplateEdges j (cc5ColState n c)).toFinset.image
          (realizeCC5TemplateEdge n c)).filter (fun e => v ∈ e)) =
      ({v.1, cc5Prev n v.1} : Finset (Fin (4 * n))).biUnion
      (fun c : Fin (4 * n) =>
        ((cc5TemplateEdges j (cc5ColState n c)).toFinset.image
          (realizeCC5TemplateEdge n c)).filter (fun e => v ∈ e)) := by
    ext e
    constructor
    · intro he
      rw [Finset.mem_biUnion] at he
      obtain ⟨c, -, he⟩ := he
      by_cases h1 : c = v.1
      · refine Finset.mem_biUnion.mpr ⟨v.1, ?_, ?_⟩
        · simp
        · rw [h1] at he
          exact he
      by_cases h2 : c = cc5Prev n v.1
      · refine Finset.mem_biUnion.mpr ⟨cc5Prev n v.1, ?_, ?_⟩
        · simp
        · rw [h2] at he
          exact he
      rw [hempty c h1 h2] at he
      exact absurd he (by simp)
    · intro he
      rw [Finset.mem_biUnion] at he
      obtain ⟨c, hc, he⟩ := he
      rcases Finset.mem_insert.mp hc with h1 | h1
      · refine Finset.mem_biUnion.mpr ⟨v.1, Finset.mem_univ _, ?_⟩
        rw [h1] at he
        exact he
      · refine Finset.mem_biUnion.mpr ⟨cc5Prev n v.1, Finset.mem_univ _, ?_⟩
        rw [Finset.mem_singleton.mp h1] at he
        exact he
  have hdisj : Disjoint
      (((cc5TemplateEdges j (cc5ColState n v.1)).toFinset.image
          (realizeCC5TemplateEdge n v.1)).filter (fun e => v ∈ e))
      (((cc5TemplateEdges j (cc5ColState n (cc5Prev n v.1))).toFinset.image
          (realizeCC5TemplateEdge n (cc5Prev n v.1))).filter (fun e => v ∈ e)) := by
    rw [Finset.disjoint_left]
    rintro e he1 he2
    obtain ⟨he1_img, -⟩ := Finset.mem_filter.mp he1
    obtain ⟨he2_img, -⟩ := Finset.mem_filter.mp he2
    obtain ⟨e1, -, he1'⟩ := Finset.mem_image.mp he1_img
    obtain ⟨e2, -, he2'⟩ := Finset.mem_image.mp he2_img
    exact realizeCC5_inj_of_col_ne n hn (cc5Prev_ne_self n hn v.1) e2 e1
      (he2'.trans he1'.symm)
  have htwo : ({v.1, cc5Prev n v.1} : Finset (Fin (4 * n))).biUnion
      (fun c : Fin (4 * n) =>
        ((cc5TemplateEdges j (cc5ColState n c)).toFinset.image
          (realizeCC5TemplateEdge n c)).filter (fun e => v ∈ e)) =
      ((fun c : Fin (4 * n) =>
        ((cc5TemplateEdges j (cc5ColState n c)).toFinset.image
          (realizeCC5TemplateEdge n c)).filter (fun e => v ∈ e)) v.1 ∪
      (fun c : Fin (4 * n) =>
        ((cc5TemplateEdges j (cc5ColState n c)).toFinset.image
          (realizeCC5TemplateEdge n c)).filter (fun e => v ∈ e)) (cc5Prev n v.1)) := by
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
      · exact Finset.mem_biUnion.mpr ⟨v.1, Finset.mem_insert_self _ _, he⟩
      · exact Finset.mem_biUnion.mpr ⟨cc5Prev n v.1,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), he⟩
  have hcard1 : (((cc5TemplateEdges j (cc5ColState n v.1)).toFinset.image
      (realizeCC5TemplateEdge n v.1)).filter (fun e => v ∈ e)).card =
      cc5OwnIncCount j (cc5ColState n v.1) v.2.1 v.2.2 := by
    rw [cc5_image_filter_card
      (realizeCC5_injOn_list n hn v.1 j (cc5ColState n v.1)),
      Finset.filter_congr (fun a _ => realize_own_mem n hn a v)]
    rfl
  have hcard2 : (((cc5TemplateEdges j (cc5ColState n (cc5Prev n v.1))).toFinset.image
      (realizeCC5TemplateEdge n (cc5Prev n v.1))).filter (fun e => v ∈ e)).card =
      cc5LandIncCount j (cc5ColState n (cc5Prev n v.1)) v.2.1 v.2.2 := by
    rw [cc5_image_filter_card (realizeCC5_injOn_list n hn (cc5Prev n v.1) j
      (cc5ColState n (cc5Prev n v.1))),
      Finset.filter_congr (fun a _ => realize_landing_mem n hn a v)]
    rfl
  rw [hrestrict, htwo, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
  have hstate : cc5ColState n v.1 = cc5ColState n (cc5Prev n v.1) + 1 := by
    rw [← cc5ColState_next n hn (cc5Prev n v.1), cc5Next_prev n hn]
  rw [hstate]
  exact cc5_incidence_table j (cc5ColState n (cc5Prev n v.1)) v.2.1 v.2.2

theorem cc5AttainingEdgeSet_isPerfectMatching
    (n : Nat) (hn : 2 <= n) (j : Fin 3) :
    Cubic.Matching.IsPerfectMatchingEdges (cc5Lift n) (cc5AttainingEdgeSet n hn j) := by
  exact ⟨cc5AttainingEdgeSet_subset n hn j,
    cc5AttainingEdgeSet_incident n hn j⟩

lemma cc5_biUnion_union {α : Type*} {β : Type*} [DecidableEq β] (s : Finset α)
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

lemma cc5AttainingEdgeSet_charged_union_card (n : Nat) (hn : 2 <= n) :
    (cc5AttainingEdgeSet n hn 0 ∪ cc5AttainingEdgeSet n hn 1 ∪
      cc5AttainingEdgeSet n hn 2).card = 278 * n := by
  have : NeZero (4 * n) := ⟨by omega⟩
  have hgroup : (cc5AttainingEdgeSet n hn 0 ∪ cc5AttainingEdgeSet n hn 1 ∪
      cc5AttainingEdgeSet n hn 2) =
      (Finset.univ : Finset (Fin n)).biUnion (fun i : Fin n =>
        (cc5AttainingBlockState n hn i).edgeSet 0 ∪
        (cc5AttainingBlockState n hn i).edgeSet 1 ∪
        (cc5AttainingBlockState n hn i).edgeSet 2) := by
    dsimp only [cc5AttainingEdgeSet, decodeMatchingBlockStates]
    ext e
    constructor
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp he with he | he
        · obtain ⟨i, -, h0⟩ := Finset.mem_biUnion.mp he
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_union_left _ (Finset.mem_union_left _ h0)⟩
        · obtain ⟨i, -, h1⟩ := Finset.mem_biUnion.mp he
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_union_left _ (Finset.mem_union_right _ h1)⟩
      · obtain ⟨i, -, h2⟩ := Finset.mem_biUnion.mp he
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_union_right _ h2⟩
    · intro he
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp he
      refine Finset.mem_union.mpr ?_
      rcases Finset.mem_union.mp hi with hi | hi
      · rcases Finset.mem_union.mp hi with h0 | h1
        · refine Or.inl (Finset.mem_union.mpr (Or.inl ?_))
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h0⟩
        · refine Or.inl (Finset.mem_union.mpr (Or.inr ?_))
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h1⟩
      · refine Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  have cc5_mem_concat : ∀ (j : Fin 3) (r : Fin 4) (e0 : CC5TemplateEdge),
      e0 ∈ cc5TemplateEdges j r →
      e0 ∈ cc5TemplateEdges 0 r ++ cc5TemplateEdges 1 r ++ cc5TemplateEdges 2 r := by
    intro j r e0 h
    fin_cases j
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h)))
    · exact List.mem_append.mpr (Or.inr h)
  have hmem_block (i : Fin n) (e : Sym2 (CC5Vertex n))
      (he : e ∈ (cc5AttainingBlockState n hn i).edgeSet 0 ∪
        (cc5AttainingBlockState n hn i).edgeSet 1 ∪
        (cc5AttainingBlockState n hn i).edgeSet 2) :
      ∃ (r : Fin 4) (e0 : CC5TemplateEdge),
        realizeCC5TemplateEdge n (cc5BlockCol n i r) e0 = e ∧
        e0 ∈ cc5TemplateEdges 0 r ++ cc5TemplateEdges 1 r ++ cc5TemplateEdges 2 r := by
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨r, -, he⟩ := Finset.mem_biUnion.mp he
        obtain ⟨e0, he0, hae⟩ := Finset.mem_image.mp he
        exact ⟨r, e0, hae, cc5_mem_concat 0 r e0 (List.mem_toFinset.mp he0)⟩
      · obtain ⟨r, -, he⟩ := Finset.mem_biUnion.mp he
        obtain ⟨e0, he0, hae⟩ := Finset.mem_image.mp he
        exact ⟨r, e0, hae, cc5_mem_concat 1 r e0 (List.mem_toFinset.mp he0)⟩
    · obtain ⟨r, -, he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨e0, he0, hae⟩ := Finset.mem_image.mp he
      exact ⟨r, e0, hae, cc5_mem_concat 2 r e0 (List.mem_toFinset.mp he0)⟩
  have hmem_col (i : Fin n) (r : Fin 4) (e : Sym2 (CC5Vertex n))
      (he : e ∈ (((cc5TemplateEdges 0 r).toFinset ∪ (cc5TemplateEdges 1 r).toFinset ∪
        (cc5TemplateEdges 2 r).toFinset).image
          (realizeCC5TemplateEdge n (cc5BlockCol n i r)))) :
      ∃ e0 : CC5TemplateEdge, realizeCC5TemplateEdge n (cc5BlockCol n i r) e0 = e ∧
        e0 ∈ cc5TemplateEdges 0 r ++ cc5TemplateEdges 1 r ++ cc5TemplateEdges 2 r := by
    obtain ⟨e0, he0, hae⟩ := Finset.mem_image.mp he
    refine ⟨e0, hae, ?_⟩
    rcases Finset.mem_union.mp he0 with he0 | he0
    · rcases Finset.mem_union.mp he0 with he0 | he0
      · exact List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp he0))))
      · exact List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inr (List.mem_toFinset.mp he0))))
    · exact List.mem_append.mpr (Or.inr (List.mem_toFinset.mp he0))
  have hblocks_disj : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
      fun i : Fin n =>
        (cc5AttainingBlockState n hn i).edgeSet 0 ∪
        (cc5AttainingBlockState n hn i).edgeSet 1 ∪
        (cc5AttainingBlockState n hn i).edgeSet 2 := by
    intro i1 _ i2 _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    rintro e he1 he2
    obtain ⟨r1, e1, hae1, -⟩ := hmem_block i1 e he1
    obtain ⟨r2, e2, hae2, -⟩ := hmem_block i2 e he2
    have hcol : cc5BlockCol n i1 r1 ≠ cc5BlockCol n i2 r2 := by
      intro h
      apply hne
      have hval := congrArg Fin.val h
      dsimp only [cc5BlockCol] at hval
      have hr1 := r1.isLt
      have hr2 := r2.isLt
      exact Fin.ext (by omega)
    exact realizeCC5_inj_of_col_ne n hn hcol e1 e2 (hae1.trans hae2.symm)
  have hcols_disj (i : Fin n) : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4))
      fun r : Fin 4 =>
        (((cc5TemplateEdges 0 r).toFinset ∪ (cc5TemplateEdges 1 r).toFinset ∪
            (cc5TemplateEdges 2 r).toFinset).image
          (realizeCC5TemplateEdge n (cc5BlockCol n i r))) := by
    intro r1 _ r2 _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    rintro e he1 he2
    obtain ⟨e1, hae1, -⟩ := hmem_col i r1 e he1
    obtain ⟨e2, hae2, -⟩ := hmem_col i r2 e he2
    have hcol : cc5BlockCol n i r1 ≠ cc5BlockCol n i r2 := by
      intro h
      apply hne
      have hval := congrArg Fin.val h
      dsimp only [cc5BlockCol] at hval
      have hr1 := r1.isLt
      have hr2 := r2.isLt
      exact Fin.ext (by omega)
    exact realizeCC5_inj_of_col_ne n hn hcol e1 e2 (hae1.trans hae2.symm)
  have hblock (i : Fin n) :
      (cc5AttainingBlockState n hn i).edgeSet 0 ∪
          (cc5AttainingBlockState n hn i).edgeSet 1 ∪
          (cc5AttainingBlockState n hn i).edgeSet 2 =
      (Finset.univ : Finset (Fin 4)).biUnion (fun r : Fin 4 =>
        (((cc5TemplateEdges 0 r).toFinset ∪ (cc5TemplateEdges 1 r).toFinset ∪
            (cc5TemplateEdges 2 r).toFinset).image
          (realizeCC5TemplateEdge n (cc5BlockCol n i r)))) := by
    dsimp only [cc5AttainingBlockState]
    rw [cc5_biUnion_union, cc5_biUnion_union]
    refine Finset.biUnion_congr rfl fun r _ => ?_
    rw [Finset.image_union, Finset.image_union]
  have hper (i : Fin n) :
      ((cc5AttainingBlockState n hn i).edgeSet 0 ∪
        (cc5AttainingBlockState n hn i).edgeSet 1 ∪
        (cc5AttainingBlockState n hn i).edgeSet 2).card = 278 := by
    set_option maxRecDepth 8000 in
    rw [hblock i, Finset.card_biUnion (hcols_disj i)]
    have hc : ∀ r : Fin 4,
        (((cc5TemplateEdges 0 r).toFinset ∪ (cc5TemplateEdges 1 r).toFinset ∪
            (cc5TemplateEdges 2 r).toFinset).image
          (realizeCC5TemplateEdge n (cc5BlockCol n i r))).card =
          ((cc5TemplateEdges 0 r).toFinset ∪ (cc5TemplateEdges 1 r).toFinset ∪
            (cc5TemplateEdges 2 r).toFinset).card :=
      fun r => Finset.card_image_of_injOn
        (realizeCC5_injOn_union n hn (cc5BlockCol n i r) r)
    rw [Finset.sum_congr rfl (fun r _ => hc r)]
    decide
  rw [hgroup, Finset.card_biUnion hblocks_disj,
    Finset.sum_congr rfl (fun i _ => hper i)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  omega

theorem cc5AttainingEdgeSet_covered (n : Nat) (hn : 2 <= n) :
    (cc5AttainingEdgeSet n hn 0 ∪ cc5AttainingEdgeSet n hn 1 ∪
      cc5AttainingEdgeSet n hn 2).card = 278 * n := by
  exact cc5AttainingEdgeSet_charged_union_card n hn

theorem cc5AttainingCertificate_valid (n : Nat) (hn : 2 <= n) :
    (cc5AttainingCertificate n hn).IsValid := by
  apply MatchingTripleCertificate.isValid_of_edgeSet
  · intro j
    have h := cc5AttainingEdgeSet_isPerfectMatching n hn j
    fin_cases j <;>
      simpa [MatchingTripleCertificate.edgeSet, cc5AttainingCertificate] using
        h
  · exact cc5AttainingEdgeSet_covered n hn

/-- Once the raw certificate is valid, selecting an actual perfect matching
is generic plumbing. -/
noncomputable def cc5AttainingMatching (n : Nat) (hn : 2 <= n) (j : Fin 3) :
    Cubic.Matching.PerfectMatchingEdges (cc5Lift n) :=
  (cc5AttainingCertificate n hn).perfectMatching
    (cc5AttainingCertificate_valid n hn) j

theorem cc5Attaining_covered (n : Nat) (hn : 2 <= n) :
    covered3Card (cc5Lift n)
      (cc5AttainingMatching n hn 0)
      (cc5AttainingMatching n hn 1)
      (cc5AttainingMatching n hn 2) = 278 * n := by
  simpa [cc5AttainingMatching, MatchingTripleCertificate.perfectMatching,
    cc5AttainingCertificate] using
    (MatchingTripleCertificate.covered3Card_perfectMatchings
      (cc5AttainingCertificate n hn) (cc5AttainingCertificate_valid n hn))

end SnarkBounds
