module

public import SnarkBounds.DefectRatio.CC6Word
public import SnarkBounds.SmallCuts.Model

@[expose] public section

/-!
# Structural properties of `P_6`, `N_6`, and `cc6SmallCutComposition` (`cl:cc6cut`)

Certifies via fast adjacency-list checks and bounded BFS on `p6Links` (`174` links,
`118` vertices) and `n6Links` (`84` links, `58` vertices):
1. Connectedness and bridgelessness of `p6Graph` and `n6Graph` (and thus `blockGraph`);
2. Girth `>= 6` inside `p6Graph` and `n6Graph` (`cc6Pole_no_short_cycle`);
3. Pairwise distance `>= 3` between distinct terminals (`cc6Pole_terminal_dist_ge_three`)
   and distance `>= 6` between corresponding left and right terminals
   (`cc6Pole_left_right_dist_ge_six`);
4. Three vertex-disjoint (hence edge-disjoint) paths pairing `left j` to `right j` in
   each block (`cc6ConnectorPaths`).
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph Cubic.GraphData

/-! ## 1. Soundness of precomputed `Nat` adjacency lists -/

def cc6AdjListOf (N : Nat) (es : List (Nat × Nat)) : List (List Nat) :=
  (List.range N).map fun u =>
    es.filterMap fun e =>
      if e.1 == u then some e.2
      else if e.2 == u then some e.1
      else none

def cc6P6AdjL : List (List Nat) := cc6AdjListOf 118 p6Links
def cc6N6AdjL : List (List Nat) := cc6AdjListOf 58 n6Links

theorem mem_adjListOf_iff {N : Nat} [NeZero N] (es : List (Nat × Nat))
    (hbnd : ∀ e ∈ es, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2)
    (E : Finset (Sym2 (Fin N)))
    (hE : E = (es.map fun e => s(Fin.ofNat N e.1, Fin.ofNat N e.2)).toFinset)
    (u : Fin N) (w : Nat) :
    w ∈ (cc6AdjListOf N es).getD u.val [] ↔
      ∃ hw : w < N, (graphOfEdgeFinset E).Adj u ⟨w, hw⟩ := by
  have hget : (cc6AdjListOf N es).getD u.val [] =
      es.filterMap fun e =>
        if e.1 == u.val then some e.2 else if e.2 == u.val then some e.1 else none := by
    unfold cc6AdjListOf
    have hilt : u.val < ((List.range N).map fun k =>
        es.filterMap fun e =>
          if e.1 == k then some e.2 else if e.2 == k then some e.1 else none).length := by
      simp [u.isLt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some,
      List.getElem_map, List.getElem_range]
  rw [hget]
  constructor
  · intro hw
    rw [List.mem_filterMap] at hw
    obtain ⟨e, he, hres⟩ := hw
    obtain ⟨h1, h2, hne⟩ := hbnd e he
    have he_mem : s(⟨e.1, h1⟩, ⟨e.2, h2⟩) ∈ E := by
      rw [hE, List.mem_toFinset, List.mem_map]
      refine ⟨e, he, ?_⟩
      congr 1 <;> apply Fin.ext <;> simp [Nat.mod_eq_of_lt, h1, h2]
    by_cases he1 : (e.1 == u.val) = true
    · simp only [he1, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      have hu : (⟨e.1, h1⟩ : Fin N) = u := Fin.ext (Nat.beq_eq.mp he1)
      refine ⟨h2, ?_⟩
      rw [graphOfEdgeFinset, SimpleGraph.fromRel_adj]
      refine ⟨fun heq => hne (by
        have := congrArg Fin.val heq
        rw [← hu] at this; exact this), Or.inl ?_⟩
      rw [← hu]; exact he_mem
    · by_cases he2 : (e.2 == u.val) = true
      · simp only [he1, he2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        have hu : (⟨e.2, h2⟩ : Fin N) = u := Fin.ext (Nat.beq_eq.mp he2)
        refine ⟨h1, ?_⟩
        rw [graphOfEdgeFinset, SimpleGraph.fromRel_adj]
        refine ⟨fun heq => hne (by
          have := congrArg Fin.val heq
          rw [← hu] at this; exact this.symm), Or.inr ?_⟩
        rw [← hu]; exact he_mem
      · simp [he1, he2] at hres
  · rintro ⟨hw, hadj⟩
    rw [graphOfEdgeFinset, SimpleGraph.fromRel_adj] at hadj
    have hE' : s(u, ⟨w, hw⟩) ∈ E := by
      rcases hadj.2 with h | h
      · exact h
      · rwa [Sym2.eq_swap] at h
    rw [hE, List.mem_toFinset, List.mem_map] at hE'
    obtain ⟨e, he, he_eq⟩ := hE'
    obtain ⟨h1, h2, hne⟩ := hbnd e he
    rw [List.mem_filterMap]
    refine ⟨e, he, ?_⟩
    rcases Sym2.eq_iff.mp he_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : e.1 = u.val := by
        have := congrArg Fin.val ha
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt h1] using this
      have hb' : e.2 = w := by
        have := congrArg Fin.val hb
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt h2] using this
      simp [ha', hb']
    · have ha' : e.1 = w := by
        have := congrArg Fin.val ha
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt h1] using this
      have hb' : e.2 = u.val := by
        have := congrArg Fin.val hb
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt h2] using this
      have hne' : ¬ (e.1 == u.val) = true := fun h =>
        hadj.1 (Fin.ext ((Nat.beq_eq.mp h).symm.trans ha'))
      have hb2 : (e.2 == u.val) = true := by rw [hb']; exact beq_self_eq_true _
      rw [ite_eq_right hne', ite_eq_left hb2, ha']

theorem p6AdjL_iff (u : Fin 118) (w : Nat) :
    w ∈ cc6P6AdjL.getD u.val [] ↔ ∃ hw : w < 118, p6Graph.Adj u ⟨w, hw⟩ :=
  mem_adjListOf_iff p6Links p6Links_bnd p6EdgesFinset p6EdgesFinset_eq_map u w

theorem n6AdjL_iff (u : Fin 58) (w : Nat) :
    w ∈ cc6N6AdjL.getD u.val [] ↔ ∃ hw : w < 58, n6Graph.Adj u ⟨w, hw⟩ :=
  mem_adjListOf_iff n6Links n6Links_bnd n6EdgesFinset n6EdgesFinset_eq_map u w

/-! ## 2. Connectedness and bridgelessness via walk and cycle-cover witnesses -/

def cc6PairAdjBool (es : List (Nat × Nat)) (u v : Nat) : Bool :=
  es.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

theorem cc6PairAdjBool_sound {N : Nat} (G : SimpleGraph (Fin N)) (es : List (Nat × Nat))
    (hes : ∀ e ∈ es, ∃ hu : e.1 < N, ∃ hv : e.2 < N, G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩)
    {u v : Nat} (h : cc6PairAdjBool es u v = true) :
    ∃ hu : u < N, ∃ hv : v < N, G.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  obtain ⟨e, he, hor⟩ := List.any_eq_true.mp h
  obtain ⟨h1, h2, hadj⟩ := hes e he
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hor
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2, hadj⟩
  · exact ⟨h2, h1, hadj.symm⟩

def cc6WalkOk (es : List (Nat × Nat)) : List Nat → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => cc6PairAdjBool es u v && cc6WalkOk es (v :: rest)

theorem cc6WalkOk_reachable {N : Nat} (G : SimpleGraph (Fin N)) (es : List (Nat × Nat))
    (hes : ∀ e ∈ es, ∃ hu : e.1 < N, ∃ hv : e.2 < N, G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩) :
    ∀ (x : Nat) (hx : x < N) (rest : List Nat),
      cc6WalkOk es (x :: rest) = true →
      ∀ y ∈ (x :: rest), ∃ hy : y < N, G.Reachable ⟨x, hx⟩ ⟨y, hy⟩
  | x, hx, [], _, y, hy => by
    rcases List.mem_singleton.mp hy with rfl
    exact ⟨hx, Reachable.refl _⟩
  | x, hx, v :: rest, hok, y, hy => by
    simp only [cc6WalkOk, Bool.and_eq_true] at hok
    obtain ⟨_, hv, hadj⟩ := cc6PairAdjBool_sound G es hes hok.1
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨hx, Reachable.refl _⟩
    · obtain ⟨hyN, hr⟩ := cc6WalkOk_reachable G es hes v hv rest hok.2 y hy'
      exact ⟨hyN, hadj.reachable.trans hr⟩

def cc6WalkAvoidOk (es : List (Nat × Nat)) (a b : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest =>
    cc6PairAdjBool es u v &&
    !((u == a && v == b) || (u == b && v == a)) &&
    cc6WalkAvoidOk es a b (v :: rest)

def cc6CheckAltWalk (es : List (Nat × Nat)) (a b : Nat) : List Nat → Bool
  | [] => false
  | hd :: tl => hd == a && (hd :: tl).getLast (by simp) == b && cc6WalkAvoidOk es a b (hd :: tl)

theorem cc6WalkAvoidOk_reachable {N : Nat} (G : SimpleGraph (Fin N))
    (es : List (Nat × Nat))
    (hes : ∀ e ∈ es, ∃ hu : e.1 < N, ∃ hv : e.2 < N, G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩)
    (a b : Fin N) :
    ∀ (x : Nat) (hx : x < N) (rest : List Nat),
      cc6WalkAvoidOk es a.val b.val (x :: rest) = true →
      (x :: rest).getLast (by simp) = b.val →
      (G.deleteEdges {s(a, b)}).Reachable ⟨x, hx⟩ b
  | x, hx, [], _, hlast => by
    simp only [List.getLast_singleton] at hlast
    have hxb : (⟨x, hx⟩ : Fin N) = b := Fin.ext hlast
    rw [hxb]
  | x, hx, v :: rest, hok, hlast => by
    simp only [cc6WalkAvoidOk] at hok
    have hok1 := Bool.and_eq_true_iff.mp hok
    have hA := Bool.and_eq_true_iff.mp hok1.1
    have hB := hA.2
    obtain ⟨_, hv, hadj⟩ := cc6PairAdjBool_sound G es hes hA.1
    have hnot : s((⟨x, hx⟩ : Fin N), ⟨v, hv⟩) ≠ s(a, b) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hx' : x = a.val := congrArg Fin.val h1
        have hv' : v = b.val := congrArg Fin.val h2
        simp [hx', hv'] at hB
      · have hx' : x = b.val := congrArg Fin.val h1
        have hv' : v = a.val := congrArg Fin.val h2
        simp [hx', hv'] at hB
    have hadj' : (G.deleteEdges {s(a, b)}).Adj ⟨x, hx⟩ ⟨v, hv⟩ := by
      rw [SimpleGraph.deleteEdges_adj]; exact ⟨hadj, hnot⟩
    have hlast' : (v :: rest).getLast (by simp) = b.val := by
      simpa [List.getLast_cons (by simp : v :: rest ≠ [])] using hlast
    exact hadj'.reachable.trans (cc6WalkAvoidOk_reachable G es hes a b v hv rest hok1.2 hlast')

theorem cc6CheckAltWalk_reachable {N : Nat} (G : SimpleGraph (Fin N))
    (es : List (Nat × Nat))
    (hes : ∀ e ∈ es, ∃ hu : e.1 < N, ∃ hv : e.2 < N, G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩)
    (a b : Fin N) (w : List Nat) (hok : cc6CheckAltWalk es a.val b.val w = true) :
    (G.deleteEdges {s(a, b)}).Reachable a b := by
  cases w with
  | nil => cases hok
  | cons hd tl =>
    simp only [cc6CheckAltWalk, Bool.and_eq_true, beq_iff_eq] at hok
    have hhd : (⟨hd, hok.1.1 ▸ a.isLt⟩ : Fin N) = a := Fin.ext hok.1.1
    have hr := cc6WalkAvoidOk_reachable G es hes a b hd (hok.1.1 ▸ a.isLt) tl hok.2 hok.1.2
    rwa [hhd] at hr

def cc6FindAltWalk (a b : Nat) : Nat → List Nat → Option (List Nat)
  | 0, _ => none
  | _, [] => none
  | _, [_] => none
  | fuel + 1, x :: y :: rest =>
    if x == a && y == b then some ((y :: rest ++ [x]).reverse)
    else if x == b && y == a then some (y :: rest ++ [x])
    else cc6FindAltWalk a b fuel (y :: rest ++ [x])

def cc6AltWalkFound (es : List (Nat × Nat)) (cycles : List (List Nat)) (a b : Nat) : Bool :=
  cycles.any fun c =>
    match cc6FindAltWalk a b c.length c with
    | none => false
    | some w => cc6CheckAltWalk es a b w

theorem cc6AltWalkFound_reachable {N : Nat} (G : SimpleGraph (Fin N)) (es : List (Nat × Nat))
    (hes : ∀ e ∈ es, ∃ hu : e.1 < N, ∃ hv : e.2 < N, G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩)
    (cycles : List (List Nat)) (a b : Fin N)
    (hok : cc6AltWalkFound es cycles a.val b.val = true) :
    (G.deleteEdges {s(a, b)}).Reachable a b := by
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hok
  cases hopt : cc6FindAltWalk a.val b.val c.length c with
  | none => rw [hopt] at hc; cases hc
  | some w =>
    rw [hopt] at hc
    exact cc6CheckAltWalk_reachable G es hes a b w hc

theorem p6Links_adj :
    ∀ e ∈ p6Links, ∃ hu : e.1 < 118, ∃ hv : e.2 < 118, p6Graph.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ := by
  intro e he
  obtain ⟨h1, h2, hne⟩ := p6Links_bnd e he
  refine ⟨h1, h2, ?_⟩
  rw [p6Graph, graphOfEdgeFinset, SimpleGraph.fromRel_adj]
  refine ⟨fun heq => hne (congrArg Fin.val heq), Or.inl ?_⟩
  rw [p6EdgesFinset_eq_map, List.mem_toFinset, List.mem_map]
  exact ⟨e, he, by congr 1 <;> apply Fin.ext <;> simp [Nat.mod_eq_of_lt, h1, h2]⟩

theorem n6Links_adj :
    ∀ e ∈ n6Links, ∃ hu : e.1 < 58, ∃ hv : e.2 < 58, n6Graph.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ := by
  intro e he
  obtain ⟨h1, h2, hne⟩ := n6Links_bnd e he
  refine ⟨h1, h2, ?_⟩
  rw [n6Graph, graphOfEdgeFinset, SimpleGraph.fromRel_adj]
  refine ⟨fun heq => hne (congrArg Fin.val heq), Or.inl ?_⟩
  rw [n6EdgesFinset_eq_map, List.mem_toFinset, List.mem_map]
  exact ⟨e, he, by congr 1 <;> apply Fin.ext <;> simp [Nat.mod_eq_of_lt, h1, h2]⟩

def cc6YSpanWalk (bn q : Nat) : List Nat :=
  let b := bn + 18 * q
  [b + 9, b + 10, b + 11, b + 12, b + 17, b + 3, b + 2, b + 1, b + 15, b + 6, b + 5,
   b + 14, b + 5, b + 4, b + 13, b + 0, b + 8, b + 7, b + 16, b + 7, b + 8, b + 0]

def cc6YCycles (bn q : Nat) : List (List Nat) :=
  let b := bn + 18 * q
  [[b + 1, b + 2, b + 16, b + 7, b + 6, b + 15],
   [b + 2, b + 3, b + 17, b + 8, b + 7, b + 16],
   [b + 0, b + 8, b + 7, b + 6, b + 5, b + 4, b + 13],
   [b + 3, b + 4, b + 5, b + 6, b + 7, b + 8, b + 17],
   [b + 5, b + 14, b + 9, b + 10, b + 15, b + 6],
   [b + 10, b + 11, b + 16, b + 2, b + 1, b + 15],
   [b + 11, b + 12, b + 17, b + 3, b + 2, b + 16]]

def cc6JoinCycle (bn q : Nat) : List Nat :=
  let b := bn + 18 * q
  let n := bn + 18 * (q + 1)
  [b + 0, n + 9, n + 10, n + 11, n + 12, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8]

def p6SpanWalk : List Nat :=
  [0, 4, 3, 4, 9, 7, 2, 7, 5, 7, 9, 6, 8, 6, 1, 23, 14, 15, 24] ++
    (List.finRange 6).flatMap fun q => cc6YSpanWalk 10 q.val

def n6SpanWalk : List Nat :=
  [0, 3, 1, 3, 2, 3, 0, 17, 8, 9, 18] ++
    (List.finRange 3).flatMap fun q => cc6YSpanWalk 4 q.val

def p6ChainSeg (q : Fin 6) : List Nat :=
  let b := 10 + 18 * q.val
  [p6CycleVert q, b + 13, b + 4, b + 5, b + 14]

def n6ChainSeg (q : Fin 3) : List Nat :=
  let b := 4 + 18 * q.val
  [n6CycleVert q, b + 13, b + 4, b + 5, b + 14]

def p6Cycles : List (List Nat) :=
  ((List.finRange 6).flatMap fun q => cc6YCycles 10 q.val) ++
  ((List.finRange 5).map fun q => cc6JoinCycle 10 q.val) ++
  [p6ChainSeg 2 ++ p6ChainSeg 3 ++ p6ChainSeg 4 ++ [0, 4],
   p6ChainSeg 0 ++ p6ChainSeg 1 ++ p6ChainSeg 2 ++ [8, 6],
   p6ChainSeg 1 ++ p6ChainSeg 2 ++ p6ChainSeg 3 ++ [5, 7],
   p6ChainSeg 2 ++ [8, 6, 9, 4],
   p6ChainSeg 3 ++ [5, 7, 9, 6],
   [82, 109, 110, 115, 106, 105, 104, 113, 0, 96, 87, 88, 89, 90]]

def n6Cycles : List (List Nat) :=
  ((List.finRange 3).flatMap fun q => cc6YCycles 4 q.val) ++
  ((List.finRange 2).map fun q => cc6JoinCycle 4 q.val) ++
  [n6ChainSeg 0 ++ [2, 3],
   n6ChainSeg 1 ++ [1, 3],
   [22, 49, 50, 55, 46, 45, 44, 53, 1, 36, 27, 28, 29, 30]]

theorem p6Graph_connected : p6Graph.Connected := by
  have hcheck : (cc6WalkOk p6Links p6SpanWalk &&
      (List.range 118).all (fun v => p6SpanWalk.contains v)) = true := by
    decide +kernel
  have hw := (Bool.and_eq_true _ _).mp hcheck
  have hreach0 : ∀ v : Fin 118, p6Graph.Reachable 0 v := fun v =>
    (cc6WalkOk_reachable p6Graph p6Links p6Links_adj 0 (by decide) p6SpanWalk.tail hw.1
      v.val (List.contains_iff_mem.mp (List.all_eq_true.mp hw.2 v.val (List.mem_range.mpr v.isLt)))).2
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v), ⟨0⟩⟩

theorem n6Graph_connected : n6Graph.Connected := by
  have hcheck : (cc6WalkOk n6Links n6SpanWalk &&
      (List.range 58).all (fun v => n6SpanWalk.contains v)) = true := by
    decide +kernel
  have hw := (Bool.and_eq_true _ _).mp hcheck
  have hreach0 : ∀ v : Fin 58, n6Graph.Reachable 0 v := fun v =>
    (cc6WalkOk_reachable n6Graph n6Links n6Links_adj 0 (by decide) n6SpanWalk.tail hw.1
      v.val (List.contains_iff_mem.mp (List.all_eq_true.mp hw.2 v.val (List.mem_range.mpr v.isLt)))).2
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v), ⟨0⟩⟩

theorem p6Graph_hasNoBridge : p6Graph.HasNoBridge := by
  have hcheck : p6Links.all (fun e => cc6AltWalkFound p6Links p6Cycles e.1 e.2) = true := by
    decide +kernel
  intro e he hb
  rw [p6Graph_edgeFinset, p6EdgesFinset_eq_map, List.mem_toFinset, List.mem_map] at he
  obtain ⟨pe, hpe_mem, rfl⟩ := he
  obtain ⟨h1, h2, _⟩ := p6Links_bnd pe hpe_mem
  have hfin : (Fin.ofNat 118 pe.1 : Fin 118) = ⟨pe.1, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
  have hfin2 : (Fin.ofNat 118 pe.2 : Fin 118) = ⟨pe.2, h2⟩ := Fin.ext (Nat.mod_eq_of_lt h2)
  rw [hfin, hfin2, SimpleGraph.isBridge_iff] at hb
  exact hb (cc6AltWalkFound_reachable p6Graph p6Links p6Links_adj p6Cycles
    ⟨pe.1, h1⟩ ⟨pe.2, h2⟩ (List.all_eq_true.mp hcheck pe hpe_mem))

theorem n6Graph_hasNoBridge : n6Graph.HasNoBridge := by
  have hcheck : n6Links.all (fun e => cc6AltWalkFound n6Links n6Cycles e.1 e.2) = true := by
    decide +kernel
  intro e he hb
  rw [n6Graph_edgeFinset, n6EdgesFinset_eq_map, List.mem_toFinset, List.mem_map] at he
  obtain ⟨pe, hpe_mem, rfl⟩ := he
  obtain ⟨h1, h2, _⟩ := n6Links_bnd pe hpe_mem
  have hfin : (Fin.ofNat 58 pe.1 : Fin 58) = ⟨pe.1, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
  have hfin2 : (Fin.ofNat 58 pe.2 : Fin 58) = ⟨pe.2, h2⟩ := Fin.ext (Nat.mod_eq_of_lt h2)
  rw [hfin, hfin2, SimpleGraph.isBridge_iff] at hb
  exact hb (cc6AltWalkFound_reachable n6Graph n6Links n6Links_adj n6Cycles
    ⟨pe.1, h1⟩ ⟨pe.2, h2⟩ (List.all_eq_true.mp hcheck pe hpe_mem))

theorem cc6PoleGraph_connected (L : CC6Letter) : (cc6PoleGraph L).Connected := by
  cases L <;> [exact p6Graph_connected; exact n6Graph_connected]

theorem cc6PoleGraph_hasNoBridge (L : CC6Letter) : (cc6PoleGraph L).HasNoBridge := by
  cases L <;> [exact p6Graph_hasNoBridge; exact n6Graph_hasNoBridge]

/-! ## 3. Girth >= 6 and terminal distances inside `P_6` and `N_6` -/

def noShortCyclesCheck (adjL : List (List Nat)) (N : Nat) : Bool :=
  (List.range N).all fun u =>
    let n1 := adjL.getD u []
    n1.all fun v1 =>
      ((adjL.getD v1 []).filter fun v2 => v2 != u).all fun v2 =>
        !(n1.contains v2) &&
        ((adjL.getD v2 []).filter fun v3 => v3 != v1).all fun v3 =>
          v3 != u && !(n1.contains v3) &&
          (adjL.getD v3 []).all fun v4 => !(n1.contains v4)

theorem p6NoShortCycles_ok : noShortCyclesCheck cc6P6AdjL 118 = true := by decide +kernel
theorem n6NoShortCycles_ok : noShortCyclesCheck cc6N6AdjL 58 = true := by decide +kernel

theorem noShortCycles_sound {N : Nat} [NeZero N] (G : SimpleGraph (Fin N))
    (adjL : List (List Nat))
    (hadj_mem : ∀ u v : Fin N, G.Adj u v → v.val ∈ adjL.getD u.val [])
    (hok : noShortCyclesCheck adjL N = true)
    {u0 : Fin N} (w : G.Walk u0 u0) (hw : w.IsCycle) :
    6 ≤ w.length := by
  by_contra! hlt
  have h3 := hw.three_le_length
  have hsu := List.all_eq_true.mp hok u0.val (List.mem_range.mpr u0.isLt)
  dsimp only at hsu
  cases w with
  | nil => simp at h3
  | cons h01 w1 =>
    have hv1 : _ ∈ adjL.getD u0.val [] := hadj_mem _ _ h01
    have hs1 := List.all_eq_true.mp hsu _ hv1
    cases w1 with
    | nil => simp at h3
    | cons h12 w2 =>
      rename_i v1 v2
      have hne12 : u0 ≠ v1 := h01.ne
      cases w2 with
      | nil => simp at h3
      | cons h23 w3 =>
        rename_i v3
        cases w3 with
        | nil =>
          -- Length 3 cycle: u0 - v1 - v2 - u0 (`v3 = u0`)
          have hne02 : v2 ≠ u0 := h23.ne
          have hv2 : v2.val ∈ (adjL.getD v1.val []).filter (· != u0.val) :=
            List.mem_filter.mpr ⟨hadj_mem v1 v2 h12, bne_iff_ne.mpr (Fin.val_ne_iff.mpr hne02)⟩
          have hs2 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs1 v2.val hv2)
          have hin : v2.val ∈ adjL.getD u0.val [] := hadj_mem u0 v2 h23.symm
          have hfalse : (adjL.getD u0.val []).contains v2.val = true := List.contains_iff_mem.mpr hin
          exact absurd hs2.1 (by rw [hfalse]; decide)
        | cons h34 w4 =>
          rename_i v4
          cases w4 with
          | nil =>
            -- Length 4 cycle: u0 - v1 - v2 - v3 - u0 (`v4 = u0`)
            have hnodup := hw.support_nodup
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
            have hne02 : v2 ≠ u0 := by rintro rfl; simp at hnodup
            have hne13 : v3 ≠ v1 := by rintro rfl; simp at hnodup
            have hv2 : v2.val ∈ (adjL.getD v1.val []).filter (· != u0.val) :=
              List.mem_filter.mpr ⟨hadj_mem v1 v2 h12, bne_iff_ne.mpr (Fin.val_ne_iff.mpr hne02)⟩
            have hs2 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs1 v2.val hv2)).2
            have hv3 : v3.val ∈ (adjL.getD v2.val []).filter (· != v1.val) :=
              List.mem_filter.mpr ⟨hadj_mem v2 v3 h23, bne_iff_ne.mpr (Fin.val_ne_iff.mpr hne13)⟩
            have hs3 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs2 v3.val hv3)).1
            have hin : v3.val ∈ adjL.getD u0.val [] := hadj_mem u0 v3 h34.symm
            have hfalse : (adjL.getD u0.val []).contains v3.val = true := List.contains_iff_mem.mpr hin
            exact absurd (Bool.and_eq_true_iff.mp hs3).2 (by rw [hfalse]; decide)
          | cons h45 w5 =>
            rename_i v5
            cases w5 with
            | nil =>
              -- Length 5 cycle: u0 - v1 - v2 - v3 - v4 - u0 (`v5 = u0`)
              have hnodup := hw.support_nodup
              simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
                List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
              have hne02 : v2 ≠ u0 := by rintro rfl; simp at hnodup
              have hne13 : v3 ≠ v1 := by rintro rfl; simp at hnodup
              have hv2 : v2.val ∈ (adjL.getD v1.val []).filter (· != u0.val) :=
                List.mem_filter.mpr ⟨hadj_mem v1 v2 h12, bne_iff_ne.mpr (Fin.val_ne_iff.mpr hne02)⟩
              have hs2 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs1 v2.val hv2)).2
              have hv3 : v3.val ∈ (adjL.getD v2.val []).filter (· != v1.val) :=
                List.mem_filter.mpr ⟨hadj_mem v2 v3 h23, bne_iff_ne.mpr (Fin.val_ne_iff.mpr hne13)⟩
              have hs3 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs2 v3.val hv3)).2
              have hv4 : v4.val ∈ adjL.getD v3.val [] := hadj_mem v3 v4 h34
              have hs4 := List.all_eq_true.mp hs3 v4.val hv4
              have hin : v4.val ∈ adjL.getD u0.val [] := hadj_mem u0 v4 h45.symm
              have hfalse : (adjL.getD u0.val []).contains v4.val = true := List.contains_iff_mem.mpr hin
              exact absurd hs4 (by rw [hfalse]; decide)
            | cons _ _ =>
              simp only [SimpleGraph.Walk.length_cons] at hlt
              omega

theorem cc6Pole_no_short_cycle (L : CC6Letter) {u : Fin (cc6PoleSize L)}
    (w : (cc6PoleGraph L).Walk u u) (hw : w.IsCycle) : 6 ≤ w.length := by
  cases L
  · exact noShortCycles_sound p6Graph cc6P6AdjL (fun u v huv => (p6AdjL_iff u v).mpr ⟨v.isLt, huv⟩)
      p6NoShortCycles_ok w hw
  · exact noShortCycles_sound n6Graph cc6N6AdjL (fun u v huv => (n6AdjL_iff u v).mpr ⟨v.isLt, huv⟩)
      n6NoShortCycles_ok w hw

def cc6BallList (adjL : List (List Nat)) : Nat → Nat → List Nat
  | 0, s => [s]
  | k + 1, s =>
    let prev := cc6BallList adjL k s
    prev ++ prev.flatMap (fun u => adjL.getD u [])

theorem cc6BallList_zero_self (adjL : List (List Nat)) (k s : Nat) :
    s ∈ cc6BallList adjL k s := by
  induction k with
  | zero => exact List.mem_singleton.mpr rfl
  | succ k ih => exact List.mem_append_left _ ih

theorem cc6BallList_mono_step (adjL : List (List Nat)) (k x y : Nat)
    (hy : y ∈ adjL.getD x []) :
    ∀ z ∈ cc6BallList adjL k y, z ∈ cc6BallList adjL (k + 1) x := by
  induction k with
  | zero =>
    intro z hz
    rcases List.mem_singleton.mp hz with rfl
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, List.mem_singleton.mpr rfl, hy⟩)
  | succ k ih =>
    intro z hz
    rcases List.mem_append.mp hz with hprev | hexp
    · exact List.mem_append_left _ (ih z hprev)
    · obtain ⟨w, hw, hzw⟩ := List.mem_flatMap.mp hexp
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, ih w hw, hzw⟩)

theorem walk_mem_ballList {N : Nat} [NeZero N] (G : SimpleGraph (Fin N))
    (adjL : List (List Nat)) (hadj : ∀ u v : Fin N, G.Adj u v → v.val ∈ adjL.getD u.val [])
    {u v : Fin N} (w : G.Walk u v) (k : Nat) (hk : w.length ≤ k) :
    v.val ∈ cc6BallList adjL k u.val := by
  induction w generalizing k with
  | nil => exact cc6BallList_zero_self adjL k _
  | cons hadj_uw w' ih =>
    rename_i a b c
    cases k with
    | zero => simp [Walk.length] at hk
    | succ k =>
      have hk' : w'.length ≤ k := by simp [Walk.length] at hk; omega
      exact cc6BallList_mono_step adjL k a.val b.val (hadj a b hadj_uw) c.val (ih k hk')

theorem cc6Pole_terminal_dist_ge_three (L : CC6Letter) (a b : Fin 6) (hab : a ≠ b)
    (w : (cc6PoleGraph L).Walk (cc6TerminalVert L a) (cc6TerminalVert L b)) :
    3 ≤ w.length := by
  by_contra! hlt
  have hmem : ∀ (adjL : List (List Nat)) (u v : Nat),
      u ∈ adjL.getD 0 [] → True := fun _ _ _ _ => trivial
  cases L
  · have hok : (List.finRange 6).all (fun i => (List.finRange 6).all fun j =>
        (i == j) || !((cc6BallList cc6P6AdjL 2 (cc6TerminalVert .P i).val).contains
          (cc6TerminalVert .P j).val)) = true := by
      decide +kernel
    have hij := List.all_eq_true.mp (List.all_eq_true.mp hok a (List.mem_finRange a)) b (List.mem_finRange b)
    have hne : (a == b) = false := beq_false_of_ne hab
    rw [hne, Bool.false_or, Bool.not_eq_true'] at hij
    have hmemB := walk_mem_ballList p6Graph cc6P6AdjL
      (fun u v huv => (p6AdjL_iff u v).mpr ⟨v.isLt, huv⟩) w 2 (Nat.le_of_lt_succ hlt)
    have htrue : (cc6BallList cc6P6AdjL 2 (cc6TerminalVert .P a).val).contains
        (cc6TerminalVert .P b).val = true := List.contains_iff_mem.mpr hmemB
    rw [hij] at htrue; cases htrue
  · have hok : (List.finRange 6).all (fun i => (List.finRange 6).all fun j =>
        (i == j) || !((cc6BallList cc6N6AdjL 2 (cc6TerminalVert .N i).val).contains
          (cc6TerminalVert .N j).val)) = true := by
      decide +kernel
    have hij := List.all_eq_true.mp (List.all_eq_true.mp hok a (List.mem_finRange a)) b (List.mem_finRange b)
    have hne : (a == b) = false := beq_false_of_ne hab
    rw [hne, Bool.false_or, Bool.not_eq_true'] at hij
    have hmemB := walk_mem_ballList n6Graph cc6N6AdjL
      (fun u v huv => (n6AdjL_iff u v).mpr ⟨v.isLt, huv⟩) w 2 (Nat.le_of_lt_succ hlt)
    have htrue : (cc6BallList cc6N6AdjL 2 (cc6TerminalVert .N a).val).contains
        (cc6TerminalVert .N b).val = true := List.contains_iff_mem.mpr hmemB
    rw [hij] at htrue; cases htrue

theorem cc6Pole_left_right_dist_ge_six (L : CC6Letter) (j : Fin 3)
    (w : (cc6PoleGraph L).Walk (cc6Left L j) (cc6Right L j)) :
    6 ≤ w.length := by
  by_contra! hlt
  cases L
  · have hok : (List.finRange 3).all (fun l =>
        let b4 := cc6BallList cc6P6AdjL 4 (cc6Left .P l).val
        !(b4.any fun u => u == (cc6Right .P l).val ||
          (cc6P6AdjL.getD u []).contains (cc6Right .P l).val)) = true := by
      decide +kernel
    have hj := List.all_eq_true.mp hok j (List.mem_finRange j)
    dsimp only at hj
    rw [Bool.not_eq_true'] at hj
    have hmemB := walk_mem_ballList p6Graph cc6P6AdjL
      (fun u v huv => (p6AdjL_iff u v).mpr ⟨v.isLt, huv⟩) w 5 (Nat.le_of_lt_succ hlt)
    dsimp only [cc6BallList] at hmemB
    rcases List.mem_append.mp hmemB with h4 | h5
    · have : (cc6BallList cc6P6AdjL 4 (cc6Left .P j).val).any (fun u =>
          u == (cc6Right .P j).val || (cc6P6AdjL.getD u []).contains (cc6Right .P j).val) = true :=
        List.any_eq_true.mpr ⟨_, h4, by simp⟩
      rw [hj] at this; cases this
    · obtain ⟨u, hu, hru⟩ := List.mem_flatMap.mp h5
      have hru' : (cc6P6AdjL.getD u []).contains (cc6Right .P j).val = true :=
        List.contains_iff_mem.mpr hru
      have : (cc6BallList cc6P6AdjL 4 (cc6Left .P j).val).any (fun u =>
          u == (cc6Right .P j).val || (cc6P6AdjL.getD u []).contains (cc6Right .P j).val) = true :=
        List.any_eq_true.mpr ⟨u, hu, by rw [hru', Bool.or_true]⟩
      rw [hj] at this; cases this
  · have hok : (List.finRange 3).all (fun l =>
        let b4 := cc6BallList cc6N6AdjL 4 (cc6Left .N l).val
        !(b4.any fun u => u == (cc6Right .N l).val ||
          (cc6N6AdjL.getD u []).contains (cc6Right .N l).val)) = true := by
      decide +kernel
    have hj := List.all_eq_true.mp hok j (List.mem_finRange j)
    dsimp only at hj
    rw [Bool.not_eq_true'] at hj
    have hmemB := walk_mem_ballList n6Graph cc6N6AdjL
      (fun u v huv => (n6AdjL_iff u v).mpr ⟨v.isLt, huv⟩) w 5 (Nat.le_of_lt_succ hlt)
    dsimp only [cc6BallList] at hmemB
    rcases List.mem_append.mp hmemB with h4 | h5
    · have : (cc6BallList cc6N6AdjL 4 (cc6Left .N j).val).any (fun u =>
          u == (cc6Right .N j).val || (cc6N6AdjL.getD u []).contains (cc6Right .N j).val) = true :=
        List.any_eq_true.mpr ⟨_, h4, by simp⟩
      rw [hj] at this; cases this
    · obtain ⟨u, hu, hru⟩ := List.mem_flatMap.mp h5
      have hru' : (cc6N6AdjL.getD u []).contains (cc6Right .N j).val = true :=
        List.contains_iff_mem.mpr hru
      have : (cc6BallList cc6N6AdjL 4 (cc6Left .N j).val).any (fun u =>
          u == (cc6Right .N j).val || (cc6N6AdjL.getD u []).contains (cc6Right .N j).val) = true :=
        List.any_eq_true.mpr ⟨u, hu, by rw [hru', Bool.or_true]⟩
      rw [hj] at this; cases this

/-! ## 4. Three vertex-disjoint connector paths in `P_6` and `N_6` -/

def cc6YVerticesLane0 (bn q : Nat) : List Nat :=
  [bn + 18 * q + 9, bn + 18 * q + 10, bn + 18 * q + 15, bn + 18 * q + 6,
   bn + 18 * q + 7, bn + 18 * q + 8, bn + 18 * q + 0]

def cc6YVerticesLane1 (bn q : Nat) : List Nat :=
  [bn + 18 * q + 12, bn + 18 * q + 17, bn + 18 * q + 3, bn + 18 * q + 2,
   bn + 18 * q + 1]

def cc6YVerticesLane2 (bn q c : Nat) : List Nat :=
  [c, bn + 18 * q + 13, bn + 18 * q + 4, bn + 18 * q + 5, bn + 18 * q + 14]

def cc6P6LaneVerts : Fin 3 → List Nat
  | 0 => (List.finRange 6).flatMap fun q => cc6YVerticesLane0 10 q.val
  | 1 => (List.finRange 6).flatMap fun q => cc6YVerticesLane1 10 q.val
  | 2 => (List.finRange 6).flatMap fun q => cc6YVerticesLane2 10 q.val (p6CycleVert q)

def cc6N6LaneVerts : Fin 3 → List Nat
  | 0 => (List.finRange 3).flatMap fun q => cc6YVerticesLane0 4 q.val
  | 1 => (List.finRange 3).flatMap fun q => cc6YVerticesLane1 4 q.val
  | 2 => (List.finRange 3).flatMap fun q => cc6YVerticesLane2 4 q.val (n6CycleVert q)

def cc6WalkChainOk (adjL : List (List Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | u, x :: xs => (adjL.getD u []).contains x && cc6WalkChainOk adjL x xs

def buildWalkAux {N : Nat} [NeZero N] (G : SimpleGraph (Fin N))
    (adjL : List (List Nat))
    (hadj : ∀ u : Fin N, ∀ x : Nat, (adjL.getD u.val []).contains x = true →
      ∃ hx : x < N, G.Adj u ⟨x, hx⟩) :
    (u : Fin N) → (xs : List Nat) → cc6WalkChainOk adjL u.val xs = true →
    (v : Fin N) → v.val = xs.getLastD u.val → G.Walk u v
  | u, [], _, v, hv => (Walk.nil : G.Walk u u).copy rfl (Fin.ext (by simpa using hv.symm))
  | u, x :: rest, hok, v, hv =>
    have hc : (adjL.getD u.val []).contains x = true := (Bool.and_eq_true_iff.mp hok).1
    have hrest : cc6WalkChainOk adjL x rest = true := (Bool.and_eq_true_iff.mp hok).2
    have hspec := hadj u x hc
    have hlast : (x :: rest).getLastD u.val = rest.getLastD x := by cases rest <;> rfl
    Walk.cons hspec.2 (buildWalkAux G adjL hadj ⟨x, hspec.1⟩ rest hrest v (hv.trans hlast))

theorem buildWalkAux_support {N : Nat} [NeZero N] (G : SimpleGraph (Fin N))
    (adjL : List (List Nat))
    (hadj : ∀ u : Fin N, ∀ x : Nat, (adjL.getD u.val []).contains x = true →
      ∃ hx : x < N, G.Adj u ⟨x, hx⟩) (xs : List Nat) :
    ∀ (u : Fin N) (hok : cc6WalkChainOk adjL u.val xs = true) (v : Fin N)
      (hv : v.val = xs.getLastD u.val),
      (buildWalkAux G adjL hadj u xs hok v hv).support.map Fin.val = u.val :: xs := by
  induction xs with
  | nil =>
    intro u hok v hv
    simp [buildWalkAux, Walk.support_copy]
  | cons x rest ih =>
    intro u hok v hv
    simp only [buildWalkAux, Walk.support_cons, List.map_cons, ih]

theorem buildWalkAux_props {N : Nat} [NeZero N] (G : SimpleGraph (Fin N))
    (adjL : List (List Nat))
    (hadj : ∀ u : Fin N, ∀ x : Nat, (adjL.getD u.val []).contains x = true →
      ∃ hx : x < N, G.Adj u ⟨x, hx⟩)
    (u v : Fin N) (xs : List Nat) (hok : cc6WalkChainOk adjL u.val xs = true)
    (hv : v.val = xs.getLastD u.val) (hnd : (u.val :: xs).Nodup) :
    (buildWalkAux G adjL hadj u xs hok v hv).IsPath ∧
      (buildWalkAux G adjL hadj u xs hok v hv).support.map Fin.val = u.val :: xs := by
  refine ⟨(SimpleGraph.Walk.isPath_def _).mpr (List.Nodup.of_map Fin.val ?_),
    buildWalkAux_support G adjL hadj xs u hok v hv⟩
  rw [buildWalkAux_support G adjL hadj xs u hok v hv]
  exact hnd

def cc6LaneVerts : (L : CC6Letter) → Fin 3 → List Nat
  | .P => cc6P6LaneVerts
  | .N => cc6N6LaneVerts

theorem cc6P6Lanes_ok :
    (List.finRange 3).all (fun j =>
      let vs := cc6P6LaneVerts j
      vs.head! == (cc6Left .P j).val &&
      vs.getLastD 0 == (cc6Right .P j).val &&
      cc6WalkChainOk cc6P6AdjL vs.head! vs.tail &&
      decide vs.Nodup) = true ∧
    (List.finRange 3).all (fun j1 => (List.finRange 3).all fun j2 =>
      j1 == j2 || (cc6P6LaneVerts j1).all fun x => !(cc6P6LaneVerts j2).contains x) = true := by
  decide +kernel

theorem cc6N6Lanes_ok :
    (List.finRange 3).all (fun j =>
      let vs := cc6N6LaneVerts j
      vs.head! == (cc6Left .N j).val &&
      vs.getLastD 0 == (cc6Right .N j).val &&
      cc6WalkChainOk cc6N6AdjL vs.head! vs.tail &&
      decide vs.Nodup) = true ∧
    (List.finRange 3).all (fun j1 => (List.finRange 3).all fun j2 =>
      j1 == j2 || (cc6N6LaneVerts j1).all fun x => !(cc6N6LaneVerts j2).contains x) = true := by
  decide +kernel

def cc6PoleLanePath (L : CC6Letter) (j : Fin 3) :
    { p : (cc6PoleGraph L).Walk (cc6Left L j) (cc6Right L j) //
      p.IsPath ∧ p.support.map Fin.val = cc6LaneVerts L j } := by
  cases L
  · have hj := List.all_eq_true.mp cc6P6Lanes_ok.1 j (List.mem_finRange j)
    have hp := Bool.and_eq_true_iff.mp hj
    have hp1 := Bool.and_eq_true_iff.mp hp.1
    have hp2 := Bool.and_eq_true_iff.mp hp1.1
    have hhead : (cc6P6LaneVerts j).head! = (cc6Left .P j).val := Nat.beq_eq.mp hp2.1
    have hlast : (cc6P6LaneVerts j).getLastD 0 = (cc6Right .P j).val := Nat.beq_eq.mp hp2.2
    have hchain : cc6WalkChainOk cc6P6AdjL (cc6Left .P j).val (cc6P6LaneVerts j).tail = true := by
      simpa [hhead] using hp1.2
    have hnodup : (cc6P6LaneVerts j).Nodup := of_decide_eq_true hp.2
    have hne : cc6P6LaneVerts j ≠ [] := by fin_cases j <;> simp [cc6P6LaneVerts, cc6YVerticesLane0, cc6YVerticesLane1, cc6YVerticesLane2]
    have hcons : (cc6Left .P j).val :: (cc6P6LaneVerts j).tail = cc6P6LaneVerts j := by
      cases h : cc6P6LaneVerts j with
      | nil => exact absurd h hne
      | cons a tl =>
        have ha : a = (cc6Left .P j).val := by simpa [h] using hhead
        simp [ha]
    have hv : (cc6Right .P j).val = (cc6P6LaneVerts j).tail.getLastD (cc6Left .P j).val := by
      have hgl : (cc6P6LaneVerts j).tail.getLastD (cc6Left .P j).val = (cc6P6LaneVerts j).getLastD 0 := by
        conv_rhs => rw [← hcons]
        rw [List.getLastD_cons]
      rw [hgl, hlast]
    have hpr := buildWalkAux_props p6Graph cc6P6AdjL
      (fun u x hx => (p6AdjL_iff u x).mp (List.contains_iff_mem.mp hx))
      (cc6Left .P j) (cc6Right .P j) ((cc6P6LaneVerts j).tail) hchain hv (by rw [hcons]; exact hnodup)
    exact ⟨buildWalkAux p6Graph cc6P6AdjL
      (fun u x hx => (p6AdjL_iff u x).mp (List.contains_iff_mem.mp hx))
      (cc6Left .P j) (cc6P6LaneVerts j).tail hchain (cc6Right .P j) hv, hpr.1, hpr.2.trans hcons⟩
  · have hj := List.all_eq_true.mp cc6N6Lanes_ok.1 j (List.mem_finRange j)
    have hp := Bool.and_eq_true_iff.mp hj
    have hp1 := Bool.and_eq_true_iff.mp hp.1
    have hp2 := Bool.and_eq_true_iff.mp hp1.1
    have hhead : (cc6N6LaneVerts j).head! = (cc6Left .N j).val := Nat.beq_eq.mp hp2.1
    have hlast : (cc6N6LaneVerts j).getLastD 0 = (cc6Right .N j).val := Nat.beq_eq.mp hp2.2
    have hchain : cc6WalkChainOk cc6N6AdjL (cc6Left .N j).val (cc6N6LaneVerts j).tail = true := by
      simpa [hhead] using hp1.2
    have hnodup : (cc6N6LaneVerts j).Nodup := of_decide_eq_true hp.2
    have hne : cc6N6LaneVerts j ≠ [] := by fin_cases j <;> simp [cc6N6LaneVerts, cc6YVerticesLane0, cc6YVerticesLane1, cc6YVerticesLane2]
    have hcons : (cc6Left .N j).val :: (cc6N6LaneVerts j).tail = cc6N6LaneVerts j := by
      cases h : cc6N6LaneVerts j with
      | nil => exact absurd h hne
      | cons a tl =>
        have ha : a = (cc6Left .N j).val := by simpa [h] using hhead
        simp [ha]
    have hv : (cc6Right .N j).val = (cc6N6LaneVerts j).tail.getLastD (cc6Left .N j).val := by
      have hgl : (cc6N6LaneVerts j).tail.getLastD (cc6Left .N j).val = (cc6N6LaneVerts j).getLastD 0 := by
        conv_rhs => rw [← hcons]
        rw [List.getLastD_cons]
      rw [hgl, hlast]
    have hpr := buildWalkAux_props n6Graph cc6N6AdjL
      (fun u x hx => (n6AdjL_iff u x).mp (List.contains_iff_mem.mp hx))
      (cc6Left .N j) (cc6Right .N j) ((cc6N6LaneVerts j).tail) hchain hv (by rw [hcons]; exact hnodup)
    exact ⟨buildWalkAux n6Graph cc6N6AdjL
      (fun u x hx => (n6AdjL_iff u x).mp (List.contains_iff_mem.mp hx))
      (cc6Left .N j) (cc6N6LaneVerts j).tail hchain (cc6Right .N j) hv, hpr.1, hpr.2.trans hcons⟩

def cc6BlockWalkHom {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (i : Fin ((k - 1) + 1)) :
    cc6PoleGraph (W (Fin.cast (by have := NeZero.pos k; omega) i)) →g cc6WordGraph W where
  toFun v := ⟨Fin.cast (by have := NeZero.pos k; omega) i, v⟩
  map_rel' {a b} huv := by
    refine (cc6WordGraph_adj_iff W _ _).mpr (Or.inl ⟨rfl, ?_⟩)
    exact huv

theorem cc6BlockWalkHom_injective {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (i : Fin ((k - 1) + 1)) : Function.Injective (cc6BlockWalkHom W i) := by
  intro u v h
  exact eq_of_heq (Sigma.ext_iff.mp h).2

theorem edges_map_exists {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {u v : V} (f : G →g G') (p : G.Walk u v) (e : Sym2 V')
    (he : e ∈ (p.map f).edges) : ∃ e0 ∈ p.edges, Sym2.map f e0 = e := by
  rw [Walk.edges_map, List.mem_map] at he
  obtain ⟨e0, h0, rfl⟩ := he
  exact ⟨e0, h0, rfl⟩

theorem cc6CutPoleNotAdjLR (L : CC6Letter) (l1 l2 : Fin 3) :
    ¬ (cc6PoleGraph L).Adj (cc6Left L l1) (cc6Right L l2) := by
  cases L
  · have h : (List.finRange 3).all (fun a => (List.finRange 3).all fun b =>
        !((cc6P6AdjL.getD (cc6Left .P a).val []).contains (cc6Right .P b).val)) = true := by
      decide +kernel
    intro hadj
    have hm := (p6AdjL_iff (cc6Left .P l1) (cc6Right .P l2).val).mpr ⟨(cc6Right .P l2).isLt, hadj⟩
    have hc : (cc6P6AdjL.getD (cc6Left .P l1).val []).contains (cc6Right .P l2).val = true :=
      List.contains_iff_mem.mpr hm
    have hall : (!(cc6P6AdjL.getD (cc6Left .P l1).val []).contains (cc6Right .P l2).val) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp h l1 (List.mem_finRange l1)) l2 (List.mem_finRange l2)
    rw [hc] at hall
    exact absurd hall (by decide)
  · have h : (List.finRange 3).all (fun a => (List.finRange 3).all fun b =>
        !((cc6N6AdjL.getD (cc6Left .N a).val []).contains (cc6Right .N b).val)) = true := by
      decide +kernel
    intro hadj
    have hm := (n6AdjL_iff (cc6Left .N l1) (cc6Right .N l2).val).mpr ⟨(cc6Right .N l2).isLt, hadj⟩
    have hc : (cc6N6AdjL.getD (cc6Left .N l1).val []).contains (cc6Right .N l2).val = true :=
      List.contains_iff_mem.mpr hm
    have hall : (!(cc6N6AdjL.getD (cc6Left .N l1).val []).contains (cc6Right .N l2).val) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp h l1 (List.mem_finRange l1)) l2 (List.mem_finRange l2)
    rw [hc] at hall
    exact absurd hall (by decide)

theorem cc6RightCastEq {k : Nat} (W : Fin k → CC6Letter) {c c' : Fin k} (e : c = c')
    (l : Fin 3) : (e ▸ cc6Right (W c') l : Fin (cc6PoleSize (W c))) = cc6Right (W c) l := by
  subst e; rfl

theorem cc6LeftCastEq {k : Nat} (W : Fin k → CC6Letter) {c c' : Fin k} (e : c = c')
    (l : Fin 3) : (e ▸ cc6Left (W c') l : Fin (cc6PoleSize (W c))) = cc6Left (W c) l := by
  subst e; rfl

theorem cc6CutSndEq {k : Nat} {W : Fin k → CC6Letter} :
    ∀ {i j : Fin k} {u : Fin (cc6PoleSize (W i))} {v : Fin (cc6PoleSize (W j))}
    (hij : i = j), (⟨i, u⟩ : CC6WordVertex W) = ⟨j, v⟩ → u = hij ▸ v := by
  rintro i j u v rfl h
  exact eq_of_heq (Sigma.ext_iff.mp h).2

theorem cc6LaneVerts_disjoint (L : CC6Letter) {j1 j2 : Fin 3} (hne : j1 ≠ j2) {x : Nat}
    (h1 : x ∈ cc6LaneVerts L j1) (h2 : x ∈ cc6LaneVerts L j2) : False := by
  cases L
  · have hpair := List.all_eq_true.mp (List.all_eq_true.mp cc6P6Lanes_ok.2 j1 (List.mem_finRange j1))
      j2 (List.mem_finRange j2)
    rw [beq_false_of_ne hne, Bool.false_or] at hpair
    have hnot : (!(cc6P6LaneVerts j2).contains x) = true := List.all_eq_true.mp hpair x h1
    have hc : (cc6P6LaneVerts j2).contains x = true := List.contains_iff_mem.mpr h2
    rw [hc] at hnot
    exact absurd hnot (by decide)
  · have hpair := List.all_eq_true.mp (List.all_eq_true.mp cc6N6Lanes_ok.2 j1 (List.mem_finRange j1))
      j2 (List.mem_finRange j2)
    rw [beq_false_of_ne hne, Bool.false_or] at hpair
    have hnot : (!(cc6N6LaneVerts j2).contains x) = true := List.all_eq_true.mp hpair x h1
    have hc : (cc6N6LaneVerts j2).contains x = true := List.contains_iff_mem.mpr h2
    rw [hc] at hnot
    exact absurd hnot (by decide)

def cc6ConnectorPaths {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    SnarkBounds.SmallCutConnectorPaths (cc6SmallCutComposition W) where
  rightIndex _ := Equiv.refl (Fin 3)
  path i j :=
    let i0 : Fin k := Fin.cast (by have := NeZero.pos k; omega) i
    let hw := cc6PoleLanePath (W i0) j
    ⟨hw.1.map (cc6BlockWalkHom W i), hw.2.1.map (cc6BlockWalkHom_injective W i)⟩
  edge_in_links i j e he := by
    let D := cc6SmallCutComposition W
    let i0 : Fin k := Fin.cast (by have := NeZero.pos k; omega) i
    dsimp only at he
    obtain ⟨e0, he0, rfl⟩ := edges_map_exists (cc6BlockWalkHom W i) (cc6PoleLanePath (W i0) j).1 e he
    induction e0 using Sym2.ind with | _ u v =>
    have hadj0 : (cc6PoleGraph (W i0)).Adj u v :=
      Walk.adj_of_mem_edges _ he0
    rw [Sym2.map_mk, D.mem_links_mk i _ _]
    refine ⟨(cc6WordGraph_adj_iff W _ _).mpr (Or.inl ⟨rfl, hadj0⟩), ?_, rfl, rfl⟩
    rintro ⟨⟨i', l'⟩, hl'⟩
    have hsym : s((⟨i0, u⟩ : CC6WordVertex W), ⟨i0, v⟩) = D.junctionEdge (i', l') := hl'.symm
    dsimp only [SmallCutComposition.junctionEdge, cc6SmallCutComposition] at hsym
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi1 : i0 = Fin.cast (by have := NeZero.pos k; omega) i' := congrArg Sigma.fst h1
      have hi2 : i0 = Fin.cast (by have := NeZero.pos k; omega) (i' + 1) := congrArg Sigma.fst h2
      have hu := cc6CutSndEq hi1 h1
      have hv := cc6CutSndEq hi2 h2
      rw [hu, hv] at hadj0
      exact cc6CutPoleNotAdjLR (W i0) l' l' (by
        rw [cc6RightCastEq W hi1 l', cc6LeftCastEq W hi2 l'] at hadj0
        exact hadj0.symm)
    · have hi1 : i0 = Fin.cast (by have := NeZero.pos k; omega) (i' + 1) := congrArg Sigma.fst h1
      have hi2 : i0 = Fin.cast (by have := NeZero.pos k; omega) i' := congrArg Sigma.fst h2
      have hu := cc6CutSndEq hi1 h1
      have hv := cc6CutSndEq hi2 h2
      rw [hu, hv] at hadj0
      exact cc6CutPoleNotAdjLR (W i0) l' l' (by
        rw [cc6LeftCastEq W hi1 l', cc6RightCastEq W hi2 l'] at hadj0
        exact hadj0)
  disjoint i j1 j2 hne := by
    let i0 : Fin k := Fin.cast (by have := NeZero.pos k; omega) i
    rw [Finset.disjoint_left]
    intro e he1 he2
    dsimp only at he1 he2
    rw [List.mem_toFinset] at he1 he2
    obtain ⟨e1, he1_mem, rfl⟩ := edges_map_exists (cc6BlockWalkHom W i) (cc6PoleLanePath (W i0) j1).1 e he1
    obtain ⟨e2, he2_mem, heq⟩ := edges_map_exists (cc6BlockWalkHom W i) (cc6PoleLanePath (W i0) j2).1 _ he2
    have he12 : e1 = e2 :=
      (Sym2.map.injective (cc6BlockWalkHom_injective W i)) heq.symm
    subst he12
    induction e1 using Sym2.ind with | _ a b =>
    have ha1 := (cc6PoleLanePath (W i0) j1).1.fst_mem_support_of_mem_edges he1_mem
    have ha2 := (cc6PoleLanePath (W i0) j2).1.fst_mem_support_of_mem_edges he2_mem
    have hval1 : a.val ∈ ((cc6PoleLanePath (W i0) j1).1.support.map Fin.val) :=
      List.mem_map.mpr ⟨a, ha1, rfl⟩
    have hval2 : a.val ∈ ((cc6PoleLanePath (W i0) j2).1.support.map Fin.val) :=
      List.mem_map.mpr ⟨a, ha2, rfl⟩
    have hval1' : a.val ∈ cc6LaneVerts (W i0) j1 := by
      rw [← (cc6PoleLanePath (W i0) j1).2.2]; exact hval1
    have hval2' : a.val ∈ cc6LaneVerts (W i0) j2 := by
      rw [← (cc6PoleLanePath (W i0) j2).2.2]; exact hval2
    exact cc6LaneVerts_disjoint (W i0) hne hval1' hval2'

end SnarkBounds.DefectRatio
