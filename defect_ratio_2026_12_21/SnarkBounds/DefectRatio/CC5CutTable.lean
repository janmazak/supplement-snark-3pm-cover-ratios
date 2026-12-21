module

public import SnarkBounds.DefectRatio.CC5Word
public import SnarkBounds.Boundary
public import SnarkBounds.BoundaryMembership
public import SnarkBounds.StructuralBoundary
public import SnarkBounds.CyclicConnectivity
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Finite open-shore cut tables and length-6 cyclic cut verification (`lem:cc5cyclic`)

Certifies connectedness and bridgelessness of `pGraph` (`27` vertices) and `cGraph`
(`5` vertices), builds exact capped-at-5 open-shore min-cut tables for `P` (via a
3-piece DP over `8 + 10 + 9` vertices) and `C` (`5` vertices), and proves DP
soundness for paired-column verification on circular words `W` over `{P, C}` of
length `6` (`cc5_len6_cyclicallyAtLeast_five`), taking the isolated length-`6`
table checks (`checkClosedPair3_ok`, `checkTripleRing3_ok`) as hypotheses.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

/-! ## 1. Connectedness and bridgelessness of `pGraph` and `cGraph` -/

private theorem testBit_one_shiftLeft (a b : Nat) :
    (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private def pairAdjBool (es : List (Nat × Nat)) (u v : Nat) : Bool :=
  es.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private theorem pairAdjBool_sound {N : Nat} (G : SimpleGraph (Fin N)) (es : List (Nat × Nat))
    (hes : ∀ e ∈ es, ∃ hu : e.1 < N, ∃ hv : e.2 < N, G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩)
    {u v : Nat} (h : pairAdjBool es u v = true) :
    ∃ hu : u < N, ∃ hv : v < N, G.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  obtain ⟨e, he, hor⟩ := List.any_eq_true.mp h
  obtain ⟨h1, h2, hadj⟩ := hes e he
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hor
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2, hadj⟩
  · exact ⟨h2, h1, hadj.symm⟩

private def walkChainOk (es : List (Nat × Nat)) : List Nat → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => pairAdjBool es u v && walkChainOk es (v :: rest)

private theorem walkChainOk_reachable {N : Nat} (G : SimpleGraph (Fin N)) (es : List (Nat × Nat))
    (hes : ∀ e ∈ es, ∃ hu : e.1 < N, ∃ hv : e.2 < N, G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩) :
    ∀ (x : Nat) (hx : x < N) (rest : List Nat),
      walkChainOk es (x :: rest) = true →
      ∀ y ∈ (x :: rest), ∃ hy : y < N, G.Reachable ⟨x, hx⟩ ⟨y, hy⟩
  | x, hx, [], _, y, hy => by
    rcases List.mem_singleton.mp hy with rfl
    exact ⟨hx, Reachable.refl _⟩
  | x, hx, v :: rest, hok, y, hy => by
    simp only [walkChainOk, Bool.and_eq_true] at hok
    obtain ⟨_, hv, hadj⟩ := pairAdjBool_sound G es hes hok.1
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨hx, Reachable.refl _⟩
    · obtain ⟨hyN, hr⟩ := walkChainOk_reachable G es hes v hv rest hok.2 y hy'
      exact ⟨hyN, hadj.reachable.trans hr⟩

private def walkChainAvoidOk (es : List (Nat × Nat)) (a b : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest =>
    pairAdjBool es u v &&
    !((u == a && v == b) || (u == b && v == a)) &&
    walkChainAvoidOk es a b (v :: rest)

private def checkAltWalk (es : List (Nat × Nat)) (a b : Nat) : List Nat → Bool
  | [] => false
  | hd :: tl => hd == a && (hd :: tl).getLast (by simp) == b && walkChainAvoidOk es a b (hd :: tl)

private theorem walkChainAvoidOk_reachable {N : Nat} (G : SimpleGraph (Fin N))
    (es : List (Nat × Nat))
    (hes : ∀ e ∈ es, ∃ hu : e.1 < N, ∃ hv : e.2 < N, G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩)
    (a b : Fin N) :
    ∀ (x : Nat) (hx : x < N) (rest : List Nat),
      walkChainAvoidOk es a.val b.val (x :: rest) = true →
      (x :: rest).getLast (by simp) = b.val →
      (G.deleteEdges {s(a, b)}).Reachable ⟨x, hx⟩ b
  | x, hx, [], _, hlast => by
    simp only [List.getLast_singleton] at hlast
    have hxb : (⟨x, hx⟩ : Fin N) = b := Fin.ext hlast
    rw [hxb]
  | x, hx, v :: rest, hok, hlast => by
    simp only [walkChainAvoidOk, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_eq_eq_false_and_eq_false, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at hok
    obtain ⟨_, hv, hadj⟩ := pairAdjBool_sound G es hes hok.1.1
    have hnot : s((⟨x, hx⟩ : Fin N), ⟨v, hv⟩) ≠ s(a, b) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hok.1.2.1 with h | h <;> [exact h (congrArg Fin.val h1); exact h (congrArg Fin.val h2)]
      · rcases hok.1.2.2 with h | h <;> [exact h (congrArg Fin.val h1); exact h (congrArg Fin.val h2)]
    have hadj' : (G.deleteEdges {s(a, b)}).Adj ⟨x, hx⟩ ⟨v, hv⟩ := by
      rw [SimpleGraph.deleteEdges_adj]; exact ⟨hadj, hnot⟩
    have hlast' : (v :: rest).getLast (by simp) = b.val := by
      simpa [List.getLast_cons (by simp : v :: rest ≠ [])] using hlast
    exact hadj'.reachable.trans (walkChainAvoidOk_reachable G es hes a b v hv rest hok.2 hlast')

private theorem checkAltWalk_reachable {N : Nat} (G : SimpleGraph (Fin N))
    (es : List (Nat × Nat))
    (hes : ∀ e ∈ es, ∃ hu : e.1 < N, ∃ hv : e.2 < N, G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩)
    (a b : Fin N) (w : List Nat) (hok : checkAltWalk es a.val b.val w = true) :
    (G.deleteEdges {s(a, b)}).Reachable a b := by
  cases w with
  | nil => cases hok
  | cons hd tl =>
    simp only [checkAltWalk, Bool.and_eq_true, beq_iff_eq] at hok
    have hhd : (⟨hd, hok.1.1 ▸ a.isLt⟩ : Fin N) = a := Fin.ext hok.1.1
    have hr := walkChainAvoidOk_reachable G es hes a b hd (hok.1.1 ▸ a.isLt) tl hok.2 hok.1.2
    rwa [hhd] at hr

private def findAltWalkInRot (a b : Nat) : Nat → List Nat → Option (List Nat)
  | 0, _ => none
  | _, [] => none
  | _, [_] => none
  | fuel + 1, x :: y :: rest =>
    if x == a && y == b then some ((y :: rest ++ [x]).reverse)
    else if x == b && y == a then some (y :: rest ++ [x])
    else findAltWalkInRot a b fuel (y :: rest ++ [x])

private def altWalkFound (es : List (Nat × Nat)) (cycles : List (List Nat)) (a b : Nat) : Bool :=
  cycles.any fun c =>
    match findAltWalkInRot a b c.length c with
    | none => false
    | some w => checkAltWalk es a b w

private theorem altWalkFound_reachable {N : Nat} (G : SimpleGraph (Fin N)) (es : List (Nat × Nat))
    (hes : ∀ e ∈ es, ∃ hu : e.1 < N, ∃ hv : e.2 < N, G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩)
    (cycles : List (List Nat)) (a b : Fin N)
    (hok : altWalkFound es cycles a.val b.val = true) :
    (G.deleteEdges {s(a, b)}).Reachable a b := by
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hok
  cases hopt : findAltWalkInRot a.val b.val c.length c with
  | none => rw [hopt] at hc; cases hc
  | some w =>
    rw [hopt] at hc
    exact checkAltWalk_reachable G es hes a b w hc

private theorem pActiveEdges_adj :
    ∀ e ∈ pActiveEdges, ∃ hu : e.1 < 27, ∃ hv : e.2 < 27, pGraph.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ := by
  have hall : pActiveEdges.all (fun e => decide (e.1 < 27 ∧ e.2 < 27 ∧ e.1 ≠ e.2)) = true := by
    decide +kernel
  intro e he
  obtain ⟨h1, h2, hne⟩ := of_decide_eq_true (List.all_eq_true.mp hall e he)
  refine ⟨h1, h2, ?_⟩
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, pGraph_edgeFinset, pEdgesFinset,
    List.mem_toFinset, List.mem_map]
  have hex : ∃ k : Fin 38, pLinkEnds k = (⟨e.1, h1⟩, ⟨e.2, h2⟩) := by
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
    have hidx38 : idx < 38 := by rw [← pActiveEdges_length]; exact hidx
    refine ⟨⟨idx, hidx38⟩, ?_⟩
    unfold pLinkEnds
    have heq : pActiveEdges.get (Fin.cast pActiveEdges_length.symm ⟨idx, hidx38⟩) = e := by
      simpa using hget
    rw [heq]
    ext <;> simp [Fin.ofNat, Nat.mod_eq_of_lt, h1, h2]
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, List.mem_finRange k, by rw [hk]⟩

private theorem cPentagonEdges_adj :
    ∀ e ∈ cPentagonEdges, ∃ hu : e.1 < 5, ∃ hv : e.2 < 5, cGraph.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ := by
  have hall : cPentagonEdges.all (fun e => decide (e.1 < 5 ∧ e.2 < 5 ∧ e.1 ≠ e.2)) = true := by
    decide +kernel
  intro e he
  obtain ⟨h1, h2, hne⟩ := of_decide_eq_true (List.all_eq_true.mp hall e he)
  refine ⟨h1, h2, ?_⟩
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, cGraph_edgeFinset, cEdgesFinset,
    List.mem_toFinset, List.mem_map]
  have hex : ∃ k : Fin 5, cLinkEnds k = (⟨e.1, h1⟩, ⟨e.2, h2⟩) := by
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
    have hidx5 : idx < 5 := by rw [← cPentagonEdges_length]; exact hidx
    refine ⟨⟨idx, hidx5⟩, ?_⟩
    unfold cLinkEnds
    have heq : cPentagonEdges.get (Fin.cast cPentagonEdges_length.symm ⟨idx, hidx5⟩) = e := by
      simpa using hget
    rw [heq]
    ext <;> simp [Fin.ofNat, Nat.mod_eq_of_lt, h1, h2]
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, List.mem_finRange k, by rw [hk]⟩

private def pSpanWalk : List Nat :=
  [0, 7, 8, 16, 15, 11, 12, 14, 1, 5, 3, 6, 18, 17, 4, 2, 21, 22, 21, 2, 10, 9, 13, 19, 20, 23, 24, 26, 25]

private def pCycles : List (List Nat) :=
  [[0, 7, 8, 12, 11, 15],
   [8, 16, 15, 0, 7],
   [12, 14, 1, 5, 3, 7, 8],
   [4, 11, 12, 8, 7, 3, 5, 22, 17],
   [2, 4, 17, 18, 6, 21],
   [3, 6, 21, 22, 5],
   [13, 19, 20, 23, 24, 26],
   [20, 25, 26, 24, 23],
   [9, 10, 2, 4, 11, 15, 0, 19, 13],
   [1, 25, 26, 24, 14]]

private def cSpanWalk : List Nat := [0, 1, 2, 3, 4]
private def cCycles : List (List Nat) := [[0, 1, 2, 3, 4]]

theorem pGraph_connected : pGraph.Connected := by
  have hcheck : (walkChainOk pActiveEdges pSpanWalk &&
      (List.finRange 27).all (fun v => pSpanWalk.contains v.val)) = true := by
    decide +kernel
  have hw := (Bool.and_eq_true _ _).mp hcheck
  have hreach0 : ∀ v : Fin 27, pGraph.Reachable 0 v := fun v =>
    (walkChainOk_reachable pGraph pActiveEdges pActiveEdges_adj 0 (by decide) pSpanWalk.tail hw.1
      v.val (List.contains_iff_mem.mp (List.all_eq_true.mp hw.2 v (List.mem_finRange v)))).2
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v), ⟨0⟩⟩

theorem cGraph_connected : cGraph.Connected := by
  have hcheck : (walkChainOk cPentagonEdges cSpanWalk &&
      (List.finRange 5).all (fun v => cSpanWalk.contains v.val)) = true := by
    decide +kernel
  have hw := (Bool.and_eq_true _ _).mp hcheck
  have hreach0 : ∀ v : Fin 5, cGraph.Reachable 0 v := fun v =>
    (walkChainOk_reachable cGraph cPentagonEdges cPentagonEdges_adj 0 (by decide) cSpanWalk.tail hw.1
      v.val (List.contains_iff_mem.mp (List.all_eq_true.mp hw.2 v (List.mem_finRange v)))).2
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v), ⟨0⟩⟩

theorem pGraph_hasNoBridge : pGraph.HasNoBridge := by
  have hcheck : (List.finRange 38).all (fun k =>
      let ab := pLinkEnds k
      altWalkFound pActiveEdges pCycles ab.1.val ab.2.val) = true := by
    decide +kernel
  intro e he hb
  obtain ⟨k, hk⟩ := pLinkAt_bijective.surjective ⟨e, he⟩
  have hval : e = s((pLinkEnds k).1, (pLinkEnds k).2) := (congrArg Subtype.val hk).symm
  rw [hval, SimpleGraph.isBridge_iff] at hb
  exact hb (altWalkFound_reachable pGraph pActiveEdges pActiveEdges_adj pCycles
    (pLinkEnds k).1 (pLinkEnds k).2 (List.all_eq_true.mp hcheck k (List.mem_finRange k)))

theorem cGraph_hasNoBridge : cGraph.HasNoBridge := by
  have hcheck : (List.finRange 5).all (fun k =>
      let ab := cLinkEnds k
      altWalkFound cPentagonEdges cCycles ab.1.val ab.2.val) = true := by
    decide +kernel
  intro e he hb
  obtain ⟨k, hk⟩ := cLinkAt_bijective.surjective ⟨e, he⟩
  have hval : e = s((cLinkEnds k).1, (cLinkEnds k).2) := (congrArg Subtype.val hk).symm
  rw [hval, SimpleGraph.isBridge_iff] at hb
  exact hb (altWalkFound_reachable cGraph cPentagonEdges cPentagonEdges_adj cCycles
    (cLinkEnds k).1 (cLinkEnds k).2 (List.all_eq_true.mp hcheck k (List.mem_finRange k)))

/-! ## 2. Exact DP utilities and `P`/`C` open-shore helpers -/

private theorem list_perm_of_nodup_contains {α : Type} [DecidableEq α] (xs ys : List α)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (h1 : xs.all (fun x => decide (x ∈ ys)) = true)
    (h2 : ys.all (fun y => decide (y ∈ xs)) = true) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup hx hy).mpr fun a =>
    ⟨fun ha => of_decide_eq_true (List.all_eq_true.mp h1 a ha),
     fun ha => of_decide_eq_true (List.all_eq_true.mp h2 a ha)⟩

def pVertMask (S : Finset (Fin 27)) : Nat :=
  natMask (fun i => if h : i < 27 then decide (⟨i, h⟩ ∈ S) else false) 27

theorem testBit_pVertMask (S : Finset (Fin 27)) (v : Fin 27) :
    (pVertMask S).testBit v.val = decide (v ∈ S) := by
  rw [pVertMask, testBit_natMask]
  simp [v.isLt]

def cVertMask (S : Finset (Fin 5)) : Nat :=
  natMask (fun i => if h : i < 5 then decide (⟨i, h⟩ ∈ S) else false) 5

theorem testBit_cVertMask (S : Finset (Fin 5)) (v : Fin 5) :
    (cVertMask S).testBit v.val = decide (v ∈ S) := by
  rw [cVertMask, testBit_natMask]
  simp [v.isLt]

def crossEdgesCount (es : List (Nat × Nat)) (m : Nat) : Nat :=
  es.countP fun e => m.testBit e.1 != m.testBit e.2

theorem pBoundary_eq_crossEdges (S : Finset (Fin 27)) :
    (SimpleGraph.edgeBoundary pGraph S).card = crossEdgesCount pActiveEdges (pVertMask S) := by
  classical
  let E : Finset (Sym2 (Fin 27)) := pGraph.edgeFinset.filter fun e => ∃ u ∈ S, ∃ w ∉ S, e = s(u, w)
  have hE : SimpleGraph.edgeBoundary pGraph S = E := by
    ext e; simp [SimpleGraph.edgeBoundary, E]
  rw [hE]
  have hbij : E.card =
      ((List.finRange 38).countP fun k =>
        (pVertMask S).testBit (pLinkEnds k).1.val != (pVertMask S).testBit (pLinkEnds k).2.val) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 38).filter _)]
    apply Finset.card_bij (fun e he => Classical.choose (pLinkAt_bijective.surjective ⟨e, (Finset.mem_filter.mp he).1⟩))
    · intro e he
      have he1 : e ∈ pGraph.edgeFinset := (Finset.mem_filter.mp he).1
      set k := Classical.choose (pLinkAt_bijective.surjective ⟨e, he1⟩)
      have hk : (pLinkAt k).val = e := congrArg Subtype.val (Classical.choose_spec (pLinkAt_bijective.surjective ⟨e, he1⟩))
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, ne_eq,
        testBit_pVertMask, decide_eq_decide]
      intro heq
      obtain ⟨_, u, hu, w, hw, heuw⟩ := Finset.mem_filter.mp he
      have hpr : s((pLinkEnds k).1, (pLinkEnds k).2) = s(u, w) := hk.trans heuw
      rcases Sym2.eq_iff.mp hpr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw (heq.mp hu)
      · exact hw (heq.mpr hu)
    · intro e1 h1 e2 h2 heq
      have hs1 : (pLinkAt (Classical.choose (pLinkAt_bijective.surjective ⟨e1, (Finset.mem_filter.mp h1).1⟩))).val = e1 :=
        congrArg Subtype.val (Classical.choose_spec (pLinkAt_bijective.surjective ⟨e1, (Finset.mem_filter.mp h1).1⟩))
      have hs2 : (pLinkAt (Classical.choose (pLinkAt_bijective.surjective ⟨e2, (Finset.mem_filter.mp h2).1⟩))).val = e2 :=
        congrArg Subtype.val (Classical.choose_spec (pLinkAt_bijective.surjective ⟨e2, (Finset.mem_filter.mp h2).1⟩))
      rw [← hs1, ← hs2, heq]
    · intro k hk
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, ne_eq,
        testBit_pVertMask] at hk
      refine ⟨(pLinkAt k).val, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨(pLinkAt k).property, ?_⟩
        by_cases h1 : (pLinkEnds k).1 ∈ S
        · have h2 : (pLinkEnds k).2 ∉ S := fun h2' => hk (by simp [h1, h2'])
          exact ⟨_, h1, _, h2, rfl⟩
        · have h2 : (pLinkEnds k).2 ∈ S := by by_contra h2'; exact hk (by simp [h1, h2'])
          exact ⟨_, h2, _, h1, Sym2.eq_swap⟩
      · exact pLinkAt_bijective.injective
          (Subtype.ext (congrArg Subtype.val (Classical.choose_spec (pLinkAt_bijective.surjective ⟨(pLinkAt k).val, (pLinkAt k).property⟩))))
  rw [hbij]
  have hel : (List.finRange 38).map (fun k => pActiveEdges.get (Fin.cast pActiveEdges_length.symm k)) = pActiveEdges := by
    apply List.ext_getElem (by simp [pActiveEdges_length])
    intro i _ hi2
    simp
  unfold crossEdgesCount
  conv_rhs => rw [← hel]
  rw [List.countP_map]
  congr 1
  ext k
  have h1 : (pLinkEnds k).1.val = (pActiveEdges.get (Fin.cast pActiveEdges_length.symm k)).1 := by
    unfold pLinkEnds; dsimp [Fin.ofNat]
    exact Nat.mod_eq_of_lt (pActiveEdges_adj _ (List.get_mem _ _)).1
  have h2 : (pLinkEnds k).2.val = (pActiveEdges.get (Fin.cast pActiveEdges_length.symm k)).2 := by
    unfold pLinkEnds; dsimp [Fin.ofNat]
    exact Nat.mod_eq_of_lt (pActiveEdges_adj _ (List.get_mem _ _)).2.1
  simp [Function.comp, h1, h2]

theorem cBoundary_eq_crossEdges (S : Finset (Fin 5)) :
    (SimpleGraph.edgeBoundary cGraph S).card = crossEdgesCount cPentagonEdges (cVertMask S) := by
  classical
  let E : Finset (Sym2 (Fin 5)) := cGraph.edgeFinset.filter fun e => ∃ u ∈ S, ∃ w ∉ S, e = s(u, w)
  have hE : SimpleGraph.edgeBoundary cGraph S = E := by
    ext e; simp [SimpleGraph.edgeBoundary, E]
  rw [hE]
  have hbij : E.card =
      ((List.finRange 5).countP fun k =>
        (cVertMask S).testBit (cLinkEnds k).1.val != (cVertMask S).testBit (cLinkEnds k).2.val) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
    apply Finset.card_bij (fun e he => Classical.choose (cLinkAt_bijective.surjective ⟨e, (Finset.mem_filter.mp he).1⟩))
    · intro e he
      have he1 : e ∈ cGraph.edgeFinset := (Finset.mem_filter.mp he).1
      set k := Classical.choose (cLinkAt_bijective.surjective ⟨e, he1⟩)
      have hk : (cLinkAt k).val = e := congrArg Subtype.val (Classical.choose_spec (cLinkAt_bijective.surjective ⟨e, he1⟩))
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, ne_eq,
        testBit_cVertMask, decide_eq_decide]
      intro heq
      obtain ⟨_, u, hu, w, hw, heuw⟩ := Finset.mem_filter.mp he
      have hpr : s((cLinkEnds k).1, (cLinkEnds k).2) = s(u, w) := hk.trans heuw
      rcases Sym2.eq_iff.mp hpr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw (heq.mp hu)
      · exact hw (heq.mpr hu)
    · intro e1 h1 e2 h2 heq
      have hs1 : (cLinkAt (Classical.choose (cLinkAt_bijective.surjective ⟨e1, (Finset.mem_filter.mp h1).1⟩))).val = e1 :=
        congrArg Subtype.val (Classical.choose_spec (cLinkAt_bijective.surjective ⟨e1, (Finset.mem_filter.mp h1).1⟩))
      have hs2 : (cLinkAt (Classical.choose (cLinkAt_bijective.surjective ⟨e2, (Finset.mem_filter.mp h2).1⟩))).val = e2 :=
        congrArg Subtype.val (Classical.choose_spec (cLinkAt_bijective.surjective ⟨e2, (Finset.mem_filter.mp h2).1⟩))
      rw [← hs1, ← hs2, heq]
    · intro k hk
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, ne_eq,
        testBit_cVertMask] at hk
      refine ⟨(cLinkAt k).val, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨(cLinkAt k).property, ?_⟩
        by_cases h1 : (cLinkEnds k).1 ∈ S
        · have h2 : (cLinkEnds k).2 ∉ S := fun h2' => hk (by simp [h1, h2'])
          exact ⟨_, h1, _, h2, rfl⟩
        · have h2 : (cLinkEnds k).2 ∈ S := by by_contra h2'; exact hk (by simp [h1, h2'])
          exact ⟨_, h2, _, h1, Sym2.eq_swap⟩
      · exact cLinkAt_bijective.injective
          (Subtype.ext (congrArg Subtype.val (Classical.choose_spec (cLinkAt_bijective.surjective ⟨(cLinkAt k).val, (cLinkAt k).property⟩))))
  rw [hbij]
  have hel : (List.finRange 5).map (fun k => cPentagonEdges.get (Fin.cast cPentagonEdges_length.symm k)) = cPentagonEdges := by
    apply List.ext_getElem (by simp [cPentagonEdges_length])
    intro i _ hi2
    simp
  unfold crossEdgesCount
  conv_rhs => rw [← hel]
  rw [List.countP_map]
  congr 1
  ext k
  have h1 : (cLinkEnds k).1.val = (cPentagonEdges.get (Fin.cast cPentagonEdges_length.symm k)).1 := by
    unfold cLinkEnds; dsimp [Fin.ofNat]
    exact Nat.mod_eq_of_lt (cPentagonEdges_adj _ (List.get_mem _ _)).1
  have h2 : (cLinkEnds k).2.val = (cPentagonEdges.get (Fin.cast cPentagonEdges_length.symm k)).2 := by
    unfold cLinkEnds; dsimp [Fin.ofNat]
    exact Nat.mod_eq_of_lt (cPentagonEdges_adj _ (List.get_mem _ _)).2.1
  simp [Function.comp, h1, h2]

/-! ### Three-piece treewidth-4 DP for `P` -/

private def pVertsA : List Nat := [0, 7, 8, 11, 12, 14, 15, 16]
private def pVertsB : List Nat := [1, 2, 3, 4, 5, 6, 17, 18, 21, 22]
private def pVertsC : List Nat := [9, 10, 13, 19, 20, 23, 24, 25, 26]

private def pEdgesA : List (Nat × Nat) :=
  [(0, 7), (0, 15), (7, 8), (8, 12), (8, 16), (11, 12), (11, 15), (12, 14), (15, 16)]

private def pEdgesB : List (Nat × Nat) :=
  [(1, 5), (2, 4), (2, 21), (3, 5), (3, 6), (4, 17), (5, 22), (6, 18), (6, 21), (17, 18), (17, 22), (21, 22)]

private def pEdgesC : List (Nat × Nat) :=
  [(9, 10), (9, 13), (13, 19), (13, 26), (19, 20), (20, 23), (20, 25), (23, 24), (24, 26), (25, 26)]

private def pEdgesAB : List (Nat × Nat) := [(1, 14), (3, 7), (4, 11)]
private def pEdgesABC : List (Nat × Nat) := [(0, 19), (1, 25), (2, 10), (14, 24)]

private theorem pEdges_perm :
    pActiveEdges.Perm (pEdgesA ++ pEdgesB ++ pEdgesC ++ pEdgesAB ++ pEdgesABC) := by
  let rhs := pEdgesA ++ pEdgesB ++ pEdgesC ++ pEdgesAB ++ pEdgesABC
  have h1 : pActiveEdges.Nodup := by decide +kernel
  have h2 : rhs.Nodup := by decide +kernel
  have h3 : pActiveEdges.all (fun x => decide (x ∈ rhs)) = true := by decide +kernel
  have h4 : rhs.all (fun y => decide (y ∈ pActiveEdges)) = true := by decide +kernel
  exact list_perm_of_nodup_contains pActiveEdges rhs h1 h2 h3 h4

private theorem pCross_split (m : Nat) :
    crossEdgesCount pActiveEdges m =
      crossEdgesCount pEdgesA m + crossEdgesCount pEdgesB m + crossEdgesCount pEdgesC m +
      crossEdgesCount pEdgesAB m + crossEdgesCount pEdgesABC m := by
  unfold crossEdgesCount
  rw [pEdges_perm.countP_eq]
  simp only [List.countP_append]

private def extractBits (vs : List Nat) (m : Nat) : Nat :=
  (List.range vs.length).foldl (fun acc i =>
    if m.testBit (vs.getD i 0) then acc ||| (1 <<< i) else acc) 0

def bitsBit (b : Bool) : Nat := if b then 1 else 0

private def pc4 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)

def twist4Fast (x : Nat) : Nat :=
  (x % 4) * 4 + x / 4

def pcXor4 (a b : Nat) : Nat :=
  (if a % 2 == b % 2 then 0 else 1) +
  (if (a / 2) % 2 == (b / 2) % 2 then 0 else 1) +
  (if (a / 4) % 2 == (b / 4) % 2 then 0 else 1) +
  (if (a / 8) % 2 == (b / 8) % 2 then 0 else 1)

private theorem pcXor4_eq (a b : Nat) (ha : a < 16) (hb : b < 16) :
    pcXor4 a b = pc4 (a ^^^ b) := by
  have hall : (List.range 16).all (fun x => (List.range 16).all fun y =>
      decide (pcXor4 x y = pc4 (x ^^^ y))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hall a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))

private theorem pcXor4_eq_zero_iff (a b : Nat) (ha : a < 16) (hb : b < 16) :
    pcXor4 a b = 0 ↔ a = b := by
  have hall : (List.range 16).all (fun x => (List.range 16).all fun y =>
      decide (pcXor4 x y = 0 ↔ x = y)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hall a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))

private theorem twist4Fast_invol (x : Nat) (hx : x < 16) :
    twist4Fast (twist4Fast x) = x := by
  have hall : (List.range 16).all (fun k => decide (twist4Fast (twist4Fast k) = k)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall x (List.mem_range.mpr hx))

def flipBit4 (x : Nat) : Fin 4 → Nat
  | 0 => if x % 2 == 0 then x + 1 else x - 1
  | 1 => if (x / 2) % 2 == 0 then x + 2 else x - 2
  | 2 => if (x / 4) % 2 == 0 then x + 4 else x - 4
  | 3 => if (x / 8) % 2 == 0 then x + 8 else x - 8

private theorem flipBit4_lt (x : Nat) (hx : x < 16) (j : Fin 4) : flipBit4 x j < 16 := by
  have hall : (List.range 16).all (fun k => (List.finRange 4).all fun j =>
      decide (flipBit4 k j < 16)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hall x (List.mem_range.mpr hx)) j (List.mem_finRange j))

private theorem flipBit4_invol (x : Nat) (hx : x < 16) (j : Fin 4) :
    flipBit4 (flipBit4 x j) j = x := by
  have hall : (List.range 16).all (fun k => (List.finRange 4).all fun j =>
      decide (flipBit4 (flipBit4 k j) j = k)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hall x (List.mem_range.mpr hx)) j (List.mem_finRange j))

private theorem pcXor4_comm (a b : Nat) (ha : a < 16) (hb : b < 16) :
    pcXor4 a b = pcXor4 b a := by
  have hall : (List.range 16).all (fun x => (List.range 16).all fun y =>
      decide (pcXor4 x y = pcXor4 y x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hall a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))

private theorem pcXor4_le_one_iff (a b : Nat) (ha : a < 16) (hb : b < 16) :
    pcXor4 a b ≤ 1 ↔ b = a ∨ ∃ j : Fin 4, b = flipBit4 a j := by
  have hall : (List.range 16).all (fun x => (List.range 16).all fun y =>
      decide (pcXor4 x y ≤ 1 ↔ y = x ∨ ∃ j : Fin 4, y = flipBit4 x j)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hall a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))

private theorem pcXor4_flipBit4 (x : Nat) (hx : x < 16) (j : Fin 4) :
    pcXor4 x (flipBit4 x j) = 1 := by
  have hall : (List.range 16).all (fun k => (List.finRange 4).all fun j =>
      decide (pcXor4 k (flipBit4 k j) = 1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hall x (List.mem_range.mpr hx)) j (List.mem_finRange j))

def bucketByCost4 {α : Type} (b0 b1 b2 b3 b4 : α) : Nat → α
  | 0 => b4
  | 1 => b3
  | 2 => b2
  | 3 => b1
  | _ => b0

def pKey (t5 cS cC : Nat) : Nat :=
  (t5 * 4 + cS) * 4 + cC

private theorem extractBits_lt (vs : List Nat) (m : Nat) :
    extractBits vs m < 2 ^ vs.length := by
  unfold extractBits
  have hpow : ∀ (is : List Nat) (acc : Nat) (hacc : acc < 2 ^ vs.length),
      (∀ i ∈ is, i < vs.length) →
      (is.foldl (fun a i => if m.testBit (vs.getD i 0) then a ||| (1 <<< i) else a) acc) < 2 ^ vs.length := by
    intro is
    induction is with
    | nil => intro acc hacc _; exact hacc
    | cons hd tl ih =>
      intro acc hacc his
      rw [List.foldl_cons]
      apply ih _ _ (fun i hi => his i (List.mem_cons_of_mem hd hi))
      split_ifs
      · rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.or_lt_two_pow hacc (Nat.pow_lt_pow_right (by decide) (his hd List.mem_cons_self))
      · exact hacc
  exact hpow (List.range vs.length) 0 (by positivity) (fun i hi => List.mem_range.mp hi)

private theorem testBit_extractBits (vs : List Nat) (m i : Nat) (hi : i < vs.length) :
    (extractBits vs m).testBit i = m.testBit (vs.getD i 0) := by
  unfold extractBits
  have hfold : ∀ (is : List Nat) (acc : Nat),
      ((is.foldl (fun a j => if m.testBit (vs.getD j 0) then a ||| (1 <<< j) else a) acc).testBit i) =
        (acc.testBit i || (decide (i ∈ is) && m.testBit (vs.getD i 0))) := by
    intro is
    induction is with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      rw [List.foldl_cons, ih]
      by_cases hm : m.testBit (vs.getD hd 0) = true
      · simp only [hm, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft]
        by_cases heq : i = hd
        · subst heq; have hm' := hm; simp only [List.getD_eq_getElem?_getD] at hm'; simp [hm', List.getD_eq_getElem?_getD]
        · have heq' : hd ≠ i := fun h => heq h.symm
          simp [heq, heq']
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        by_cases heq : i = hd
        · subst heq
          have hmf : m.testBit (vs.getD i 0) = false := Bool.eq_false_iff.mpr hm
          simp only [List.getD_eq_getElem?_getD] at hmf ⊢
          simp [hmf]
        · simp [heq]
  have := hfold (List.range vs.length) 0
  simpa [List.mem_range, hi] using this

private theorem pVerts_nodup :
    pVertsA.Nodup ∧ pVertsB.Nodup ∧ pVertsC.Nodup := by
  decide +kernel

private theorem pVerts_disj :
    (pVertsA ++ pVertsB ++ pVertsC).Perm (List.range 27) := by
  let lhs := pVertsA ++ pVertsB ++ pVertsC
  have h1 : lhs.Nodup := by decide +kernel
  have h2 : (List.range 27).Nodup := @List.nodup_range 27
  have h3 : lhs.all (fun x => decide (x ∈ List.range 27)) = true := by decide +kernel
  have h4 : (List.range 27).all (fun y => decide (y ∈ lhs)) = true := by decide +kernel
  exact list_perm_of_nodup_contains lhs (List.range 27) h1 h2 h3 h4

def pTermMask (S : Finset (Fin 27)) : Nat :=
  bitsBit (decide ((9 : Fin 27) ∈ S)) +
  2 * bitsBit (decide ((23 : Fin 27) ∈ S)) +
  4 * bitsBit (decide ((18 : Fin 27) ∈ S)) +
  8 * bitsBit (decide ((10 : Fin 27) ∈ S)) +
  16 * bitsBit (decide ((16 : Fin 27) ∈ S))

def cTermMask (S : Finset (Fin 5)) : Nat :=
  bitsBit (decide ((0 : Fin 5) ∈ S)) +
  2 * bitsBit (decide ((1 : Fin 5) ∈ S)) +
  4 * bitsBit (decide ((2 : Fin 5) ∈ S)) +
  8 * bitsBit (decide ((4 : Fin 5) ∈ S)) +
  16 * bitsBit (decide ((3 : Fin 5) ∈ S))

private theorem mem_bucketByCost4_fn {α : Type} (costFn : α → Nat) (l : List α) (p : α)
    (hp : p ∈ l) (vA : Nat) (hsum : vA + costFn p ≤ 4) :
    p ∈ bucketByCost4
      (l.filter fun q => decide (costFn q = 0))
      (l.filter fun q => decide (costFn q ≤ 1))
      (l.filter fun q => decide (costFn q ≤ 2))
      (l.filter fun q => decide (costFn q ≤ 3))
      (l.filter fun q => decide (costFn q ≤ 4)) vA := by
  rcases (show vA = 0 ∨ vA = 1 ∨ vA = 2 ∨ vA = 3 ∨ 4 ≤ vA by omega) with
    rfl | rfl | rfl | rfl | hvA
  · exact List.mem_filter.mpr ⟨hp, decide_eq_true (by omega)⟩
  · exact List.mem_filter.mpr ⟨hp, decide_eq_true (by omega)⟩
  · exact List.mem_filter.mpr ⟨hp, decide_eq_true (by omega)⟩
  · exact List.mem_filter.mpr ⟨hp, decide_eq_true (by omega)⟩
  · rcases (show vA = 4 ∨ 5 ≤ vA by omega) with rfl | h5
    · exact List.mem_filter.mpr ⟨hp, decide_eq_true (by omega)⟩
    · exfalso; omega

private theorem pc4_xor_bits3 (a0 a1 a2 b0 b1 b2 : Bool) :
    pc4 ((bitsBit a0 + 2 * bitsBit a1 + 4 * bitsBit a2) ^^^
         (bitsBit b0 + 2 * bitsBit b1 + 4 * bitsBit b2)) =
      (if a0 != b0 then 1 else 0) + (if a1 != b1 then 1 else 0) + (if a2 != b2 then 1 else 0) := by
  have hb_le : ∀ b, bitsBit b ≤ 1 := fun b => by cases b <;> decide
  have ha := hb_le a0; have ha1 := hb_le a1; have ha2 := hb_le a2
  have hb := hb_le b0; have hb1 := hb_le b1; have hb2 := hb_le b2
  rw [← pcXor4_eq _ _ (by omega) (by omega)]
  unfold pcXor4
  have hm0 : (bitsBit a0 + 2 * bitsBit a1 + 4 * bitsBit a2) % 2 = bitsBit a0 := by omega
  have hm1 : ((bitsBit a0 + 2 * bitsBit a1 + 4 * bitsBit a2) / 2) % 2 = bitsBit a1 := by omega
  have hm2 : ((bitsBit a0 + 2 * bitsBit a1 + 4 * bitsBit a2) / 4) % 2 = bitsBit a2 := by omega
  have hm3 : (bitsBit a0 + 2 * bitsBit a1 + 4 * bitsBit a2) / 8 = 0 := by omega
  have hn0 : (bitsBit b0 + 2 * bitsBit b1 + 4 * bitsBit b2) % 2 = bitsBit b0 := by omega
  have hn1 : ((bitsBit b0 + 2 * bitsBit b1 + 4 * bitsBit b2) / 2) % 2 = bitsBit b1 := by omega
  have hn2 : ((bitsBit b0 + 2 * bitsBit b1 + 4 * bitsBit b2) / 4) % 2 = bitsBit b2 := by omega
  have hn3 : (bitsBit b0 + 2 * bitsBit b1 + 4 * bitsBit b2) / 8 = 0 := by omega
  rw [hm0, hm1, hm2, hm3, hn0, hn1, hn2, hn3]
  have hbit : ∀ x y : Bool, (if bitsBit x == bitsBit y then 0 else 1) = if x != y then 1 else 0 := by
    intro x y; cases x <;> cases y <;> rfl
  simp only [Nat.zero_mod, beq_self_eq_true, ↓reduceIte, add_zero, hbit]

private theorem pc4_xor_bits4 (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    pc4 ((bitsBit a0 + 2 * bitsBit a1 + 4 * bitsBit a2 + 8 * bitsBit a3) ^^^
         (bitsBit b0 + 2 * bitsBit b1 + 4 * bitsBit b2 + 8 * bitsBit b3)) =
      (if a0 != b0 then 1 else 0) + (if a1 != b1 then 1 else 0) +
      (if a2 != b2 then 1 else 0) + (if a3 != b3 then 1 else 0) := by
  have hb_le : ∀ b, bitsBit b ≤ 1 := fun b => by cases b <;> decide
  have ha := hb_le a0; have ha1 := hb_le a1; have ha2 := hb_le a2; have ha3 := hb_le a3
  have hb := hb_le b0; have hb1 := hb_le b1; have hb2 := hb_le b2; have hb3 := hb_le b3
  rw [← pcXor4_eq _ _ (by omega) (by omega)]
  unfold pcXor4
  have hm0 : (bitsBit a0 + 2 * bitsBit a1 + 4 * bitsBit a2 + 8 * bitsBit a3) % 2 = bitsBit a0 := by omega
  have hm1 : ((bitsBit a0 + 2 * bitsBit a1 + 4 * bitsBit a2 + 8 * bitsBit a3) / 2) % 2 = bitsBit a1 := by omega
  have hm2 : ((bitsBit a0 + 2 * bitsBit a1 + 4 * bitsBit a2 + 8 * bitsBit a3) / 4) % 2 = bitsBit a2 := by omega
  have hm3 : ((bitsBit a0 + 2 * bitsBit a1 + 4 * bitsBit a2 + 8 * bitsBit a3) / 8) % 2 = bitsBit a3 := by omega
  have hn0 : (bitsBit b0 + 2 * bitsBit b1 + 4 * bitsBit b2 + 8 * bitsBit b3) % 2 = bitsBit b0 := by omega
  have hn1 : ((bitsBit b0 + 2 * bitsBit b1 + 4 * bitsBit b2 + 8 * bitsBit b3) / 2) % 2 = bitsBit b1 := by omega
  have hn2 : ((bitsBit b0 + 2 * bitsBit b1 + 4 * bitsBit b2 + 8 * bitsBit b3) / 4) % 2 = bitsBit b2 := by omega
  have hn3 : ((bitsBit b0 + 2 * bitsBit b1 + 4 * bitsBit b2 + 8 * bitsBit b3) / 8) % 2 = bitsBit b3 := by omega
  rw [hm0, hm1, hm2, hm3, hn0, hn1, hn2, hn3]
  have hbit : ∀ x y : Bool, (if bitsBit x == bitsBit y then 0 else 1) = if x != y then 1 else 0 := by
    intro x y; cases x <;> cases y <;> rfl
  simp only [hbit]

private theorem pEdgesAB_cross_eq (m : Nat) :
    crossEdgesCount pEdgesAB m =
      pc4 ((bitsBit (m.testBit 7) + 2 * bitsBit (m.testBit 11) + 4 * bitsBit (m.testBit 14)) ^^^
           (bitsBit (m.testBit 3) + 2 * bitsBit (m.testBit 4) + 4 * bitsBit (m.testBit 1))) := by
  have hbne : ∀ a b : Bool, (a != b) = (b != a) := fun a b => by cases a <;> cases b <;> rfl
  rw [pc4_xor_bits3]
  unfold crossEdgesCount pEdgesAB
  simp only [List.countP_cons, List.countP_nil, hbne (m.testBit 1) (m.testBit 14),
    hbne (m.testBit 3) (m.testBit 7), hbne (m.testBit 4) (m.testBit 11)]
  omega

private theorem pEdgesABC_cross_eq (m : Nat) :
    crossEdgesCount pEdgesABC m =
      pc4 ((bitsBit (m.testBit 0) + 2 * bitsBit (m.testBit 14) +
            4 * (bitsBit (m.testBit 1) + 2 * bitsBit (m.testBit 2))) ^^^
           (bitsBit (m.testBit 19) + 2 * bitsBit (m.testBit 24) +
            4 * bitsBit (m.testBit 25) + 8 * bitsBit (m.testBit 10))) := by
  have h4 : bitsBit (m.testBit 0) + 2 * bitsBit (m.testBit 14) +
      4 * (bitsBit (m.testBit 1) + 2 * bitsBit (m.testBit 2)) =
      bitsBit (m.testBit 0) + 2 * bitsBit (m.testBit 14) +
      4 * bitsBit (m.testBit 1) + 8 * bitsBit (m.testBit 2) := by omega
  rw [h4, pc4_xor_bits4]
  unfold crossEdgesCount pEdgesABC
  simp only [List.countP_cons, List.countP_nil]
  omega

private theorem range27_countP_pVertMask (S : Finset (Fin 27)) :
    (List.range 27).countP (fun v => (pVertMask S).testBit v) = S.card ∧
    (List.range 27).countP (fun v => !(pVertMask S).testBit v) = (univ \ S).card := by
  have h1 : (List.range 27).countP (fun v => (pVertMask S).testBit v) = S.card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((@List.nodup_range 27).filter _)]
    apply Finset.card_bij (fun i hi => ⟨i, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1⟩)
    · intro i hi
      have h' := List.mem_filter.mp (List.mem_toFinset.mp hi)
      have hilt : i < 27 := List.mem_range.mp h'.1
      have htb : (pVertMask S).testBit (⟨i, hilt⟩ : Fin 27).val = true := h'.2
      rw [testBit_pVertMask] at htb
      exact of_decide_eq_true htb
    · intro i1 _ i2 _ heq
      exact congrArg Fin.val heq
    · intro v hv
      refine ⟨v.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr v.isLt, ?_⟩), Fin.ext rfl⟩
      rw [testBit_pVertMask S v]
      exact decide_eq_true hv
  have h2 : (List.range 27).countP (fun v => !(pVertMask S).testBit v) = (univ \ S).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((@List.nodup_range 27).filter _)]
    apply Finset.card_bij (fun i hi => ⟨i, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1⟩)
    · intro i hi
      have h' := List.mem_filter.mp (List.mem_toFinset.mp hi)
      have hilt : i < 27 := List.mem_range.mp h'.1
      have htb := h'.2
      simp only [mem_sdiff, mem_univ, true_and]
      have htb' : (pVertMask S).testBit (⟨i, hilt⟩ : Fin 27).val = false := by
        simpa using htb
      rw [testBit_pVertMask] at htb'
      exact of_decide_eq_false htb'
    · intro i1 _ i2 _ heq
      exact congrArg Fin.val heq
    · intro v hv
      simp only [mem_sdiff, mem_univ, true_and] at hv
      refine ⟨v.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr v.isLt, ?_⟩), Fin.ext rfl⟩
      simp [testBit_pVertMask, hv]
  exact ⟨h1, h2⟩

private theorem cVertMask_lt (S : Finset (Fin 5)) : cVertMask S < 32 := by
  unfold cVertMask
  exact (natMask_lt _ 5).trans_eq (by decide)

private theorem range5_countP_cVertMask (S : Finset (Fin 5)) :
    (List.range 5).countP (fun v => (cVertMask S).testBit v) = S.card ∧
    (List.range 5).countP (fun v => !(cVertMask S).testBit v) = (univ \ S).card := by
  have h1 : (List.range 5).countP (fun v => (cVertMask S).testBit v) = S.card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((@List.nodup_range 5).filter _)]
    apply Finset.card_bij (fun i hi => ⟨i, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1⟩)
    · intro i hi
      have h' := List.mem_filter.mp (List.mem_toFinset.mp hi)
      have hilt : i < 5 := List.mem_range.mp h'.1
      have htb : (cVertMask S).testBit (⟨i, hilt⟩ : Fin 5).val = true := h'.2
      rw [testBit_cVertMask] at htb
      exact of_decide_eq_true htb
    · intro i1 _ i2 _ heq
      exact congrArg Fin.val heq
    · intro v hv
      refine ⟨v.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr v.isLt, ?_⟩), Fin.ext rfl⟩
      rw [testBit_cVertMask S v]
      exact decide_eq_true hv
  have h2 : (List.range 5).countP (fun v => !(cVertMask S).testBit v) = (univ \ S).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((@List.nodup_range 5).filter _)]
    apply Finset.card_bij (fun i hi => ⟨i, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1⟩)
    · intro i hi
      have h' := List.mem_filter.mp (List.mem_toFinset.mp hi)
      have hilt : i < 5 := List.mem_range.mp h'.1
      have htb := h'.2
      simp only [mem_sdiff, mem_univ, true_and]
      have htb' : (cVertMask S).testBit (⟨i, hilt⟩ : Fin 5).val = false := by
        simpa using htb
      rw [testBit_cVertMask] at htb'
      exact of_decide_eq_false htb'
    · intro i1 _ i2 _ heq
      exact congrArg Fin.val heq
    · intro v hv
      simp only [mem_sdiff, mem_univ, true_and] at hv
      refine ⟨v.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr v.isLt, ?_⟩), Fin.ext rfl⟩
      simp [testBit_cVertMask, hv]
  exact ⟨h1, h2⟩

/-! ## 3. Paired-column binary-trie DP for lengths `6` and `8` -/

/-- Binary radix trie storing sparse min-cut costs `<= 4` keyed by `Nat` bits. -/
inductive TrieMap
  | empty
  | leaf (v : Nat)
  | node (l r : TrieMap)

def lookupT : Nat → Nat → TrieMap → Nat
  | _, _, .empty => 5
  | 0, _, .leaf v => v
  | 0, _, .node _ _ => 5
  | _ + 1, _, .leaf _ => 5
  | d + 1, k, .node l r =>
    if k % 2 == 0 then lookupT d (k / 2) l else lookupT d (k / 2) r

def relaxT (cost : Nat) : Nat → Nat → TrieMap → TrieMap
  | 0, _, .empty => if cost ≤ 4 then .leaf cost else .empty
  | 0, _, .leaf v => .leaf (min v cost)
  | 0, _, .node l r => .node l r
  | d + 1, k, .empty =>
    if cost ≤ 4 then
      if k % 2 == 0 then .node (relaxT cost d (k / 2) .empty) .empty
      else .node .empty (relaxT cost d (k / 2) .empty)
    else .empty
  | _ + 1, _, .leaf v => .leaf v
  | d + 1, k, .node l r =>
    if k % 2 == 0 then .node (relaxT cost d (k / 2) l) r
    else .node l (relaxT cost d (k / 2) r)

def WellFormedT : Nat → TrieMap → Prop
  | _, .empty => True
  | 0, .leaf v => v ≤ 4
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .node l r => WellFormedT d l ∧ WellFormedT d r

private theorem wellFormedT_empty (d : Nat) : WellFormedT d .empty := by
  cases d <;> trivial

theorem WellFormedT_relaxT (cost d k : Nat) (t : TrieMap) (ht : WellFormedT d t) :
    WellFormedT d (relaxT cost d k t) := by
  induction d generalizing k t with
  | zero =>
    cases t with
    | empty =>
      unfold relaxT
      split_ifs with h
      · exact h
      · trivial
    | leaf v =>
      simp only [WellFormedT, relaxT]
      exact (Nat.min_le_left _ _).trans ht
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | empty =>
      unfold relaxT
      split_ifs
      · exact ⟨ih (k / 2) .empty (wellFormedT_empty d), wellFormedT_empty d⟩
      · exact ⟨wellFormedT_empty d, ih (k / 2) .empty (wellFormedT_empty d)⟩
      · exact wellFormedT_empty (d + 1)
    | leaf _ => cases ht
    | node l r =>
      unfold relaxT
      split_ifs
      · exact ⟨ih (k / 2) l ht.1, ht.2⟩
      · exact ⟨ht.1, ih (k / 2) r ht.2⟩

theorem lookupT_le_five (d k : Nat) (t : TrieMap) (ht : WellFormedT d t) :
    lookupT d k t ≤ 5 := by
  induction d generalizing k t with
  | zero =>
    cases t with
    | empty => simp [lookupT]
    | leaf v => exact ht.trans (by omega)
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | empty => simp [lookupT]
    | leaf _ => cases ht
    | node l r =>
      unfold lookupT
      split_ifs
      · exact ih (k / 2) l ht.1
      · exact ih (k / 2) r ht.2

theorem lookupT_relaxT_self (cost d k : Nat) (t : TrieMap) (ht : WellFormedT d t) :
    lookupT d k (relaxT cost d k t) ≤ min cost (lookupT d k t) := by
  induction d generalizing k t with
  | zero =>
    cases t with
    | empty =>
      unfold relaxT lookupT
      split_ifs <;> simp <;> omega
    | leaf v =>
      simp only [relaxT, lookupT]
      omega
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | empty =>
      unfold relaxT
      by_cases hc : cost ≤ 4
      · by_cases hb : (k % 2 == 0) = true
        · simp only [hc, ↓reduceIte, hb, lookupT]
          have := ih (k / 2) .empty (wellFormedT_empty d)
          simpa [lookupT] using this
        · simp only [hc, ↓reduceIte, hb, Bool.false_eq_true, lookupT]
          have := ih (k / 2) .empty (wellFormedT_empty d)
          simpa [lookupT] using this
      · simp [hc, lookupT]; omega
    | leaf _ => cases ht
    | node l r =>
      unfold relaxT
      by_cases hb : (k % 2 == 0) = true
      · simp only [hb, ↓reduceIte, lookupT]
        exact ih (k / 2) l ht.1
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, lookupT]
        exact ih (k / 2) r ht.2

theorem lookupT_relaxT_le (cost d k k' : Nat) (t : TrieMap) (ht : WellFormedT d t) :
    lookupT d k' (relaxT cost d k t) ≤ lookupT d k' t := by
  induction d generalizing k k' t with
  | zero =>
    cases t with
    | empty =>
      unfold relaxT lookupT
      split_ifs <;> simp; omega
    | leaf v =>
      simp [relaxT, lookupT]
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | empty =>
      simp [lookupT]
      exact lookupT_le_five (d + 1) k' (relaxT cost (d + 1) k .empty)
        (WellFormedT_relaxT cost (d + 1) k .empty trivial)
    | leaf _ => cases ht
    | node l r =>
      unfold relaxT
      by_cases hb : (k % 2 == 0) = true <;> by_cases hb' : (k' % 2 == 0) = true <;>
        simp only [hb, hb', ↓reduceIte, Bool.false_eq_true, lookupT]
      · exact ih (k / 2) (k' / 2) l ht.1
      · exact le_rfl
      · exact le_rfl
      · exact ih (k / 2) (k' / 2) r ht.2

def toListT : TrieMap → Nat → Nat → Nat → List (Nat × Nat)
  | .empty, _, _, _ => []
  | .leaf v, _, prefixK, _ => [(prefixK, v)]
  | .node l r, d + 1, prefixK, mul =>
    toListT l d prefixK (mul * 2) ++ toListT r d (prefixK + mul) (mul * 2)
  | .node _ _, 0, _, _ => []

private theorem toListT_mem_aux (d prefixK mul : Nat) (hmul : 0 < mul) (t : TrieMap)
    (ht : WellFormedT d t) (j v : Nat) (hj : j < 2 ^ d) (hv : v ≤ 4) :
    (prefixK + j * mul, v) ∈ toListT t d prefixK mul ↔ lookupT d j t = v := by
  induction d generalizing prefixK mul t j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    cases t with
    | empty => simp [toListT, lookupT]; omega
    | leaf w => simp [toListT, lookupT, eq_comm]
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | empty => simp [toListT, lookupT]; omega
    | leaf _ => cases ht
    | node l r =>
      unfold toListT lookupT
      rw [List.mem_append]
      have hj2 : j / 2 < 2 ^ d := by
        rw [Nat.pow_succ] at hj; omega
      by_cases hb : (j % 2 == 0) = true
      · have hjmod : j = 2 * (j / 2) := by
          have : j % 2 = 0 := Nat.beq_eq.mp hb
          omega
        have hleft : prefixK + j * mul = prefixK + (j / 2) * (mul * 2) := by
          conv_lhs => rw [hjmod]
          ring
        have hnotR : ∀ p ∈ toListT r d (prefixK + mul) (mul * 2),
            p.1 ≠ prefixK + j * mul := by
          clear ih hb
          have : ∀ (d' pK m' : Nat) (t' : TrieMap), WellFormedT d' t' →
              ∀ q ∈ toListT t' d' pK m', ∃ q0, q.1 = pK + q0 * m' := by
            intro d'
            induction d' with
            | zero =>
              intro pK m' t' ht' q hq
              cases t' with
              | empty => cases hq
              | leaf w => simp [toListT] at hq; rw [hq]; exact ⟨0, by ring⟩
              | node _ _ => cases ht'
            | succ d' ih' =>
              intro pK m' t' ht' q hq
              cases t' with
              | empty => cases hq
              | leaf _ => cases ht'
              | node ll rr =>
                unfold toListT at hq
                rw [List.mem_append] at hq
                rcases hq with hl | hr
                · obtain ⟨q0, hq0⟩ := ih' pK (m' * 2) ll ht'.1 q hl
                  exact ⟨2 * q0, by rw [hq0]; ring⟩
                · obtain ⟨q0, hq0⟩ := ih' (pK + m') (m' * 2) rr ht'.2 q hr
                  exact ⟨2 * q0 + 1, by rw [hq0]; ring⟩
          intro p hp heq
          obtain ⟨q0, hq0⟩ := this d (prefixK + mul) (mul * 2) r ht.2 p hp
          rw [heq] at hq0
          have hrem : (j * mul) = mul + q0 * (mul * 2) := by omega
          have hdiv : j = 1 + q0 * 2 := by
            have := congrArg (· / mul) hrem
            simpa [Nat.mul_div_cancel _ hmul, show mul + q0 * (mul * 2) = (1 + q0 * 2) * mul by ring,
              Nat.mul_div_cancel _ hmul] using this
          omega
        simp only [hb, ↓reduceIte]
        constructor
        · rintro (hl | hr)
          · rw [hleft] at hl
            exact (ih prefixK (mul * 2) (by omega) l ht.1 (j / 2) hj2).mp hl
          · exact absurd rfl (hnotR (prefixK + j * mul, v) hr)
        · intro hlu
          left
          rw [hleft]
          exact (ih prefixK (mul * 2) (by omega) l ht.1 (j / 2) hj2).mpr hlu
      · have hjmod : j = 2 * (j / 2) + 1 := by
          have : j % 2 ≠ 0 := fun h0 => hb (Nat.beq_eq.mpr h0)
          omega
        have hright : prefixK + j * mul = (prefixK + mul) + (j / 2) * (mul * 2) := by
          conv_lhs => rw [hjmod]
          ring
        have hnotL : ∀ p ∈ toListT l d prefixK (mul * 2),
            p.1 ≠ prefixK + j * mul := by
          clear ih hb
          have : ∀ (d' pK m' : Nat) (t' : TrieMap), WellFormedT d' t' →
              ∀ q ∈ toListT t' d' pK m', ∃ q0, q.1 = pK + q0 * m' := by
            intro d'
            induction d' with
            | zero =>
              intro pK m' t' ht' q hq
              cases t' with
              | empty => cases hq
              | leaf w => simp [toListT] at hq; rw [hq]; exact ⟨0, by ring⟩
              | node _ _ => cases ht'
            | succ d' ih' =>
              intro pK m' t' ht' q hq
              cases t' with
              | empty => cases hq
              | leaf _ => cases ht'
              | node ll rr =>
                unfold toListT at hq
                rw [List.mem_append] at hq
                rcases hq with hl | hr
                · obtain ⟨q0, hq0⟩ := ih' pK (m' * 2) ll ht'.1 q hl
                  exact ⟨2 * q0, by rw [hq0]; ring⟩
                · obtain ⟨q0, hq0⟩ := ih' (pK + m') (m' * 2) rr ht'.2 q hr
                  exact ⟨2 * q0 + 1, by rw [hq0]; ring⟩
          intro p hp heq
          obtain ⟨q0, hq0⟩ := this d prefixK (mul * 2) l ht.1 p hp
          rw [heq] at hq0
          have hrem : (j * mul) = q0 * (mul * 2) := by omega
          have hdiv : j = q0 * 2 := by
            have := congrArg (· / mul) hrem
            simpa [Nat.mul_div_cancel _ hmul, show q0 * (mul * 2) = (q0 * 2) * mul by ring,
              Nat.mul_div_cancel _ hmul] using this
          omega
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (hl | hr)
          · exact absurd rfl (hnotL (prefixK + j * mul, v) hl)
          · rw [hright] at hr
            exact (ih (prefixK + mul) (mul * 2) (by omega) r ht.2 (j / 2) hj2).mp hr
        · intro hlu
          right
          rw [hright]
          exact (ih (prefixK + mul) (mul * 2) (by omega) r ht.2 (j / 2) hj2).mpr hlu

theorem mem_toListT_iff (d : Nat) (t : TrieMap) (ht : WellFormedT d t) (k v : Nat)
    (hk : k < 2 ^ d) (hv : v ≤ 4) :
    (k, v) ∈ toListT t d 0 1 ↔ lookupT d k t = v := by
  simpa using toListT_mem_aux d 0 1 one_pos t ht k v hk hv

private theorem toListT_bound (d prefixK mul : Nat) (t : TrieMap) (ht : WellFormedT d t) :
    ∀ p ∈ toListT t d prefixK mul, (∃ j < 2 ^ d, p.1 = prefixK + j * mul) ∧ p.2 ≤ 4 := by
  induction d generalizing prefixK mul t with
  | zero =>
    intro p hp
    cases t with
    | empty => cases hp
    | leaf v =>
      simp only [toListT, List.mem_singleton] at hp
      rw [hp]
      exact ⟨⟨0, by simp, by simp⟩, ht⟩
    | node _ _ => cases ht
  | succ d ih =>
    intro p hp
    cases t with
    | empty => cases hp
    | leaf _ => cases ht
    | node l r =>
      unfold toListT at hp
      rw [List.mem_append] at hp
      rcases hp with hl | hr
      · obtain ⟨⟨j, hj, hpeq⟩, hp2⟩ := ih prefixK (mul * 2) l ht.1 p hl
        exact ⟨⟨2 * j, by rw [Nat.pow_succ]; omega, by rw [hpeq]; ring⟩, hp2⟩
      · obtain ⟨⟨j, hj, hpeq⟩, hp2⟩ := ih (prefixK + mul) (mul * 2) r ht.2 p hr
        exact ⟨⟨2 * j + 1, by rw [Nat.pow_succ]; omega, by rw [hpeq]; ring⟩, hp2⟩

private theorem toListT_mem_lt (d : Nat) (t : TrieMap) (ht : WellFormedT d t)
    (p : Nat × Nat) (hp : p ∈ toListT t d 0 1) : p.1 < 2 ^ d ∧ p.2 ≤ 4 := by
  obtain ⟨⟨j, hj, hpeq⟩, hp2⟩ := toListT_bound d 0 1 t ht p hp
  rw [zero_add, mul_one] at hpeq
  exact ⟨hpeq ▸ hj, hp2⟩

private theorem lookupT_foldl_step_mono {α : Type} (d : Nat) (xs : List α)
    (g : TrieMap → α → TrieMap)
    (hwf : ∀ s y, WellFormedT d s → WellFormedT d (g s y))
    (hmono : ∀ s y k, WellFormedT d s → lookupT d k (g s y) ≤ lookupT d k s)
    (init : TrieMap) (hinit : WellFormedT d init) (k : Nat) :
    lookupT d k (xs.foldl g init) ≤ lookupT d k init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons hd tl ih =>
    rw [List.foldl_cons]
    exact (ih _ (hwf init hd hinit)).trans (hmono init hd k hinit)

private theorem lookupT_foldl_step_le {α : Type} (d : Nat) (xs : List α)
    (g : TrieMap → α → TrieMap)
    (hwf : ∀ s y, WellFormedT d s → WellFormedT d (g s y))
    (hmono : ∀ s y k, WellFormedT d s → lookupT d k (g s y) ≤ lookupT d k s)
    (init : TrieMap) (hinit : WellFormedT d init)
    (a : α) (ha : a ∈ xs) (k c : Nat)
    (hstep : ∀ s, WellFormedT d s → lookupT d k (g s a) ≤ c) :
    lookupT d k (xs.foldl g init) ≤ c := by
  induction xs generalizing init with
  | nil => cases ha
  | cons hd tl ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | htl
    · exact (lookupT_foldl_step_mono d tl g hwf hmono _ (hwf init a hinit) k).trans (hstep init hinit)
    · exact ih _ (hwf init hd hinit) htl

private theorem foldl_relaxT_wellFormed {α : Type} (d : Nat) (f : TrieMap → α → TrieMap)
    (hf : ∀ acc a, WellFormedT d acc → WellFormedT d (f acc a))
    (l : List α) (init : TrieMap) (hinit : WellFormedT d init) :
    WellFormedT d (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons hd tl ih => rw [List.foldl_cons]; exact ih _ (hf init hd hinit)

private theorem lookupT_foldl2_mono {α β : Type} (d : Nat)
    (l1 : List α) (l2 : List β) (cond : α → β → Bool) (keyFn costFn : α → β → Nat)
    (init : TrieMap) (hinit : WellFormedT d init) (k : Nat) :
    lookupT d k (l1.foldl (fun acc a => l2.foldl (fun acc2 b =>
      if cond a b then relaxT (costFn a b) d (keyFn a b) acc2 else acc2) acc) init) ≤
      lookupT d k init := by
  have hinner : ∀ (xs : List β) (a : α) (acc : TrieMap), WellFormedT d acc →
      lookupT d k (xs.foldl (fun s b =>
        if cond a b then relaxT (costFn a b) d (keyFn a b) s else s) acc) ≤
        lookupT d k acc := by
    intro xs a
    induction xs with
    | nil => intro _ _; exact le_rfl
    | cons hd tl ih =>
      intro acc hacc
      rw [List.foldl_cons]
      have hnext : WellFormedT d (if cond a hd then relaxT (costFn a hd) d (keyFn a hd) acc else acc) := by
        split_ifs
        · exact WellFormedT_relaxT _ d _ acc hacc
        · exact hacc
      refine (ih _ hnext).trans ?_
      split_ifs
      · exact lookupT_relaxT_le _ d _ k acc hacc
      · exact le_rfl
  induction l1 generalizing init with
  | nil => exact le_rfl
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hnext : WellFormedT d (l2.foldl (fun acc2 b =>
        if cond hd b then relaxT (costFn hd b) d (keyFn hd b) acc2 else acc2) init) := by
      refine foldl_relaxT_wellFormed d _ (fun s y hs => ?_) l2 init hinit
      split_ifs
      · exact WellFormedT_relaxT _ d _ s hs
      · exact hs
    exact (ih _ hnext).trans (hinner l2 hd init hinit)

private theorem lookupT_foldl2_relax_le {α β : Type} (d : Nat)
    (l1 : List α) (l2 : List β) (cond : α → β → Bool) (keyFn costFn : α → β → Nat)
    (init : TrieMap) (hinit : WellFormedT d init) (a : α) (ha : a ∈ l1) (b : β) (hb : b ∈ l2)
    (hc : cond a b = true) :
    lookupT d (keyFn a b) (l1.foldl (fun acc x => l2.foldl (fun acc2 y =>
      if cond x y then relaxT (costFn x y) d (keyFn x y) acc2 else acc2) acc) init) ≤
      costFn a b := by
  have hinner : ∀ (xs : List β) (x : α) (acc : TrieMap), WellFormedT d acc →
      b ∈ xs → cond x b = true →
      lookupT d (keyFn x b) (xs.foldl (fun s y =>
        if cond x y then relaxT (costFn x y) d (keyFn x y) s else s) acc) ≤
        costFn x b := by
    intro xs x
    induction xs with
    | nil => intro _ _ hmem _; cases hmem
    | cons hd tl ih =>
      intro acc hacc hmem hcb
      rw [List.foldl_cons]
      have hnext : WellFormedT d (if cond x hd then relaxT (costFn x hd) d (keyFn x hd) acc else acc) := by
        split_ifs
        · exact WellFormedT_relaxT _ d _ acc hacc
        · exact hacc
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hmono : ∀ (zs : List β) (s : TrieMap), WellFormedT d s →
            lookupT d (keyFn x b) (zs.foldl (fun r y =>
              if cond x y then relaxT (costFn x y) d (keyFn x y) r else r) s) ≤
              lookupT d (keyFn x b) s := by
          intro zs
          induction zs with
          | nil => intro _ _; exact le_rfl
          | cons z zs' ihz =>
            intro s hs
            rw [List.foldl_cons]
            have hs' : WellFormedT d (if cond x z then relaxT (costFn x z) d (keyFn x z) s else s) := by
              split_ifs
              · exact WellFormedT_relaxT _ d _ s hs
              · exact hs
            refine (ihz _ hs').trans ?_
            split_ifs
            · exact lookupT_relaxT_le _ d _ _ s hs
            · exact le_rfl
        refine (hmono tl _ hnext).trans ?_
        simp only [hcb, ↓reduceIte]
        exact (lookupT_relaxT_self _ d _ acc hacc).trans (min_le_left _ _)
      · exact ih _ hnext htl hcb
  induction l1 generalizing init with
  | nil => cases ha
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hnext : WellFormedT d (l2.foldl (fun acc2 b' =>
        if cond hd b' then relaxT (costFn hd b') d (keyFn hd b') acc2 else acc2) init) := by
      refine foldl_relaxT_wellFormed d _ (fun s y hs => ?_) l2 init hinit
      split_ifs
      · exact WellFormedT_relaxT _ d _ s hs
      · exact hs
    rcases List.mem_cons.mp ha with rfl | htl
    · exact (lookupT_foldl2_mono d tl l2 cond keyFn costFn _ hnext _).trans
        (hinner l2 a init hinit hb hc)
    · exact ih _ hnext htl

private theorem lookupT_foldl2_pick_mono {α β : Type} (d : Nat)
    (l1 : List α) (pick : α → List β) (cond : α → β → Bool) (keyFn costFn : α → β → Nat)
    (init : TrieMap) (hinit : WellFormedT d init) (k : Nat) :
    lookupT d k (l1.foldl (fun acc a => (pick a).foldl (fun acc2 b =>
      if cond a b then relaxT (costFn a b) d (keyFn a b) acc2 else acc2) acc) init) ≤
      lookupT d k init := by
  have hinner : ∀ (xs : List β) (a : α) (acc : TrieMap), WellFormedT d acc →
      lookupT d k (xs.foldl (fun s b =>
        if cond a b then relaxT (costFn a b) d (keyFn a b) s else s) acc) ≤
        lookupT d k acc := by
    intro xs a
    induction xs with
    | nil => intro _ _; exact le_rfl
    | cons hd tl ih =>
      intro acc hacc
      rw [List.foldl_cons]
      have hnext : WellFormedT d (if cond a hd then relaxT (costFn a hd) d (keyFn a hd) acc else acc) := by
        split_ifs
        · exact WellFormedT_relaxT _ d _ acc hacc
        · exact hacc
      refine (ih _ hnext).trans ?_
      split_ifs
      · exact lookupT_relaxT_le _ d _ k acc hacc
      · exact le_rfl
  induction l1 generalizing init with
  | nil => exact le_rfl
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hnext : WellFormedT d ((pick hd).foldl (fun acc2 b =>
        if cond hd b then relaxT (costFn hd b) d (keyFn hd b) acc2 else acc2) init) := by
      refine foldl_relaxT_wellFormed d _ (fun s y hs => ?_) (pick hd) init hinit
      split_ifs
      · exact WellFormedT_relaxT _ d _ s hs
      · exact hs
    exact (ih _ hnext).trans (hinner (pick hd) hd init hinit)

private theorem lookupT_foldl2_pick_relax_le {α β : Type} (d : Nat)
    (l1 : List α) (pick : α → List β) (cond : α → β → Bool) (keyFn costFn : α → β → Nat)
    (init : TrieMap) (hinit : WellFormedT d init) (a : α) (ha : a ∈ l1) (b : β) (hb : b ∈ pick a)
    (hc : cond a b = true) :
    lookupT d (keyFn a b) (l1.foldl (fun acc x => (pick x).foldl (fun acc2 y =>
      if cond x y then relaxT (costFn x y) d (keyFn x y) acc2 else acc2) acc) init) ≤
      costFn a b := by
  have hinner : ∀ (xs : List β) (x : α) (acc : TrieMap), WellFormedT d acc →
      b ∈ xs → cond x b = true →
      lookupT d (keyFn x b) (xs.foldl (fun s y =>
        if cond x y then relaxT (costFn x y) d (keyFn x y) s else s) acc) ≤
        costFn x b := by
    intro xs x
    induction xs with
    | nil => intro _ _ hmem _; cases hmem
    | cons hd tl ih =>
      intro acc hacc hmem hcb
      rw [List.foldl_cons]
      have hnext : WellFormedT d (if cond x hd then relaxT (costFn x hd) d (keyFn x hd) acc else acc) := by
        split_ifs
        · exact WellFormedT_relaxT _ d _ acc hacc
        · exact hacc
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hmono : ∀ (zs : List β) (s : TrieMap), WellFormedT d s →
            lookupT d (keyFn x b) (zs.foldl (fun r y =>
              if cond x y then relaxT (costFn x y) d (keyFn x y) r else r) s) ≤
              lookupT d (keyFn x b) s := by
          intro zs
          induction zs with
          | nil => intro _ _; exact le_rfl
          | cons z zs' ihz =>
            intro s hs
            rw [List.foldl_cons]
            have hs' : WellFormedT d (if cond x z then relaxT (costFn x z) d (keyFn x z) s else s) := by
              split_ifs
              · exact WellFormedT_relaxT _ d _ s hs
              · exact hs
            refine (ihz _ hs').trans ?_
            split_ifs
            · exact lookupT_relaxT_le _ d _ _ s hs
            · exact le_rfl
        refine (hmono tl _ hnext).trans ?_
        simp only [hcb, ↓reduceIte]
        exact (lookupT_relaxT_self _ d _ acc hacc).trans (min_le_left _ _)
      · exact ih _ hnext htl hcb
  induction l1 generalizing init with
  | nil => cases ha
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hnext : WellFormedT d ((pick hd).foldl (fun acc2 b' =>
        if cond hd b' then relaxT (costFn hd b') d (keyFn hd b') acc2 else acc2) init) := by
      refine foldl_relaxT_wellFormed d _ (fun s y hs => ?_) (pick hd) init hinit
      split_ifs
      · exact WellFormedT_relaxT _ d _ s hs
      · exact hs
    rcases List.mem_cons.mp ha with rfl | htl
    · exact (lookupT_foldl2_pick_mono d tl pick cond keyFn costFn _ hnext _).trans
        (hinner (pick a) a init hinit hb hc)
    · exact ih _ hnext htl

private theorem lookupT_foldl_relax_le {α : Type} (d : Nat) (keyFn costFn : α → Nat)
    (l : List α) (init : TrieMap) (hinit : WellFormedT d init) (x : α) (hx : x ∈ l) :
    lookupT d (keyFn x) (l.foldl (fun acc a => relaxT (costFn a) d (keyFn a) acc) init) ≤ costFn x := by
  refine lookupT_foldl_step_le d l (fun acc a => relaxT (costFn a) d (keyFn a) acc)
    (fun s y hs => WellFormedT_relaxT _ d _ s hs)
    (fun s y k hs => lookupT_relaxT_le _ d _ k s hs)
    init hinit x hx _ _ fun s hs => (lookupT_relaxT_self _ d _ s hs).trans (min_le_left _ _)

def pow2Fast : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | _ => 512

private theorem pow2Fast_eq (i : Nat) (hi : i < 10) : pow2Fast i = 2 ^ i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem bitsBit_testBit_lt1024 (k i : Nat) (_hk : k < 1024) (hi : i < 10) :
    bitsBit (k.testBit i) = (k / pow2Fast i) % 2 := by
  rw [pow2Fast_eq i hi]
  induction i generalizing k with
  | zero =>
    rw [Nat.pow_zero, Nat.div_one, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, bitsBit]
  | succ j ih =>
    rw [← Nat.testBit_div_two, ih (k / 2) (by omega) (by omega), Nat.pow_succ', ← Nat.div_div_eq_div_mul]

private theorem testBit_eq_beq_lt1024 (k i : Nat) (hk : k < 1024) (hi : i < 10) :
    k.testBit i = ((k / pow2Fast i) % 2 == 1) := by
  have h := bitsBit_testBit_lt1024 k i hk hi
  cases htb : k.testBit i <;> simp [htb, bitsBit] at h <;> simp [← h]

def crossIdxFast (es : List (Nat × Nat)) (k : Nat) : Nat :=
  es.countP fun e => ((k / pow2Fast e.1) % 2 == 1) != ((k / pow2Fast e.2) % 2 == 1)

def popCntFast (n k : Nat) : Nat :=
  (List.range n).countP fun i => (k / pow2Fast i) % 2 == 1

private theorem list_countP_not_eq {α : Type} (l : List α) (p : α → Bool) :
    l.countP (fun v => !p v) = l.length - l.countP p := by
  have hsum : l.countP p + l.countP (fun v => !p v) = l.length := by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.countP_cons, List.length_cons]
      cases p hd <;> simp <;> omega
  omega

private theorem extractBits_cross_eq (vs : List Nat) (esIdx es : List (Nat × Nat)) (m : Nat)
    (hlen : vs.length ≤ 10)
    (hb : ∀ e ∈ esIdx, e.1 < vs.length ∧ e.2 < vs.length)
    (hm : esIdx.map (fun e => (vs.getD e.1 0, vs.getD e.2 0)) = es) :
    crossIdxFast esIdx (extractBits vs m) = crossEdgesCount es m := by
  have hk_lt : extractBits vs m < 1024 :=
    (extractBits_lt vs m).trans_le (Nat.pow_le_pow_right (by omega) hlen)
  unfold crossIdxFast crossEdgesCount
  rw [← hm, List.countP_map, List.countP_eq_length_filter, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro e he
  obtain ⟨h1, h2⟩ := hb e he
  simp only [Function.comp_def, ← testBit_eq_beq_lt1024 _ _ hk_lt (h1.trans_le hlen),
    ← testBit_eq_beq_lt1024 _ _ hk_lt (h2.trans_le hlen),
    testBit_extractBits vs m _ h1, testBit_extractBits vs m _ h2]

private theorem extractBits_popCnt_eq (vs : List Nat) (m : Nat) (hlen : vs.length ≤ 10) :
    popCntFast vs.length (extractBits vs m) = (vs.countP fun v => m.testBit v) ∧
    (vs.length - popCntFast vs.length (extractBits vs m)) = (vs.countP fun v => !m.testBit v) := by
  have hk_lt : extractBits vs m < 1024 :=
    (extractBits_lt vs m).trans_le (Nat.pow_le_pow_right (by omega) hlen)
  have hmap : (List.range vs.length).map (fun i => vs.getD i 0) = vs := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  have h1 : popCntFast vs.length (extractBits vs m) = (vs.countP fun v => m.testBit v) := by
    unfold popCntFast
    conv_rhs => rw [← hmap]
    rw [List.countP_map, List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro i hi
    have hilt := List.mem_range.mp hi
    simp only [Function.comp_def, ← testBit_eq_beq_lt1024 _ _ hk_lt (hilt.trans_le hlen),
      testBit_extractBits vs m _ hilt]
  refine ⟨h1, ?_⟩
  rw [h1, list_countP_not_eq]

def pIdxEdgesA : List (Nat × Nat) :=
  [(0, 1), (0, 6), (1, 2), (2, 4), (2, 7), (3, 4), (3, 6), (4, 5), (6, 7)]

def pIdxEdgesB : List (Nat × Nat) :=
  [(0, 4), (1, 3), (1, 8), (2, 4), (2, 5), (3, 6), (4, 9), (5, 7), (5, 8), (6, 7), (6, 9), (8, 9)]

def pIdxEdgesC : List (Nat × Nat) :=
  [(0, 1), (0, 2), (2, 3), (2, 8), (3, 4), (4, 5), (4, 7), (5, 6), (6, 8), (7, 8)]

private theorem pIdxEdges_ok :
    (pIdxEdgesA.map (fun e => (pVertsA.getD e.1 0, pVertsA.getD e.2 0)) = pEdgesA ∧
      ∀ e ∈ pIdxEdgesA, e.1 < pVertsA.length ∧ e.2 < pVertsA.length) ∧
    (pIdxEdgesB.map (fun e => (pVertsB.getD e.1 0, pVertsB.getD e.2 0)) = pEdgesB ∧
      ∀ e ∈ pIdxEdgesB, e.1 < pVertsB.length ∧ e.2 < pVertsB.length) ∧
    (pIdxEdgesC.map (fun e => (pVertsC.getD e.1 0, pVertsC.getD e.2 0)) = pEdgesC ∧
      ∀ e ∈ pIdxEdgesC, e.1 < pVertsC.length ∧ e.2 < pVertsC.length) := by
  decide +kernel

def colKey (l4 r4 cS cC : Nat) : Nat :=
  ((l4 * 16 + r4) * 4 + cS) * 4 + cC

def twist4 (x : Nat) : Nat :=
  ((x &&& 3) <<< 2) + ((x >>> 2) &&& 3)

private theorem twist4Fast_eq (x : Nat) (hx : x < 16) :
    twist4Fast x = twist4 x := by
  have hall : (List.range 16).all (fun k => decide (twist4Fast k = twist4 k)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall x (List.mem_range.mpr hx))

private theorem twist4Fast_lt (x : Nat) (hx : x < 16) : twist4Fast x < 16 := by
  have hall : (List.range 16).all (fun k => decide (twist4Fast k < 16)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall x (List.mem_range.mpr hx))

inductive GrpTrie
  | empty
  | leaf (minW : Nat) (caps : List (Nat × Nat × Nat))
  | node (l r : GrpTrie)

def lookupG : Nat → Nat → GrpTrie → Nat × List (Nat × Nat × Nat)
  | _, _, .empty => (5, [])
  | 0, _, .leaf m cs => (m, cs)
  | 0, _, .node _ _ => (5, [])
  | _ + 1, _, .leaf _ _ => (5, [])
  | d + 1, k, .node l r =>
    if k % 2 == 0 then lookupG d (k / 2) l else lookupG d (k / 2) r

def capDom (a b : Nat × Nat × Nat) : Bool :=
  a.2.2 ≤ b.2.2 && b.1 ≤ a.1 && b.2.1 ≤ a.2.1

def insertCap (cS cC w m : Nat) (cs : List (Nat × Nat × Nat)) : Nat × List (Nat × Nat × Nat) :=
  if w ≤ 4 then
    if cs.any (fun a => capDom a (cS, cC, w)) then (m, cs)
    else (min m w, (cS, cC, w) :: cs.filter (fun b => !capDom (cS, cC, w) b))
  else (m, cs)

def relaxCaps (caps : List (Nat × Nat × Nat)) (m0 : Nat) (cs0 : List (Nat × Nat × Nat)) :
    Nat × List (Nat × Nat × Nat) :=
  caps.foldl (fun acc c => insertCap c.1 c.2.1 c.2.2 acc.1 acc.2) (m0, cs0)

def relaxGrpAux (caps : List (Nat × Nat × Nat)) : Nat → Nat → GrpTrie → GrpTrie
  | 0, _, .empty =>
    let res := relaxCaps caps 5 []
    if res.1 ≤ 4 then .leaf res.1 res.2 else .empty
  | 0, _, .leaf m cs =>
    let res := relaxCaps caps m cs
    .leaf res.1 res.2
  | 0, _, .node l r => .node l r
  | d + 1, k, .empty =>
    if k % 2 == 0 then .node (relaxGrpAux caps d (k / 2) .empty) .empty
    else .node .empty (relaxGrpAux caps d (k / 2) .empty)
  | _ + 1, _, .leaf m cs => .leaf m cs
  | d + 1, k, .node l r =>
    if k % 2 == 0 then .node (relaxGrpAux caps d (k / 2) l) r
    else .node l (relaxGrpAux caps d (k / 2) r)

def relaxGrp (d k : Nat) (caps : List (Nat × Nat × Nat)) (t : GrpTrie) : GrpTrie :=
  if caps.isEmpty then t else relaxGrpAux caps d k t

def toListG : GrpTrie → Nat → Nat → Nat → List (Nat × Nat × List (Nat × Nat × Nat))
  | .empty, _, _, _ => []
  | .leaf m cs, _, prefixK, _ => [(prefixK, m, cs)]
  | .node l r, d + 1, prefixK, mul =>
    toListG l d prefixK (mul * 2) ++ toListG r d (prefixK + mul) (mul * 2)
  | .node _ _, 0, _, _ => []

def mergeCaps (delta : Nat) (xs ys : List (Nat × Nat × Nat)) : Nat × List (Nat × Nat × Nat) :=
  xs.foldl (fun acc x =>
    ys.foldl (fun acc2 y =>
      let cost := x.2.2 + y.2.2 + delta
      if cost ≤ 4 then
        insertCap (min 3 (x.1 + y.1)) (min 3 (x.2.1 + y.2.1)) cost acc2.1 acc2.2
      else acc2) acc) (5, [])

def ValidCaps (g : Nat × List (Nat × Nat × Nat)) : Prop :=
  g.1 ≤ 5 ∧ ∀ p ∈ g.2, g.1 ≤ p.2.2 ∧ p.2.2 ≤ 4

def CapsCovers (g : Nat × List (Nat × Nat × Nat)) (cS cC v : Nat) : Prop :=
  g.1 ≤ v ∧ ∃ p ∈ g.2, p.2.2 ≤ v ∧ cS ≤ p.1 ∧ cC ≤ p.2.1

def WellFormedG : Nat → GrpTrie → Prop
  | _, .empty => True
  | 0, .leaf m cs => m ≤ 4 ∧ ∀ p ∈ cs, m ≤ p.2.2 ∧ p.2.2 ≤ 4
  | 0, .node _ _ => False
  | _ + 1, .leaf _ _ => False
  | d + 1, .node l r => WellFormedG d l ∧ WellFormedG d r

private theorem wellFormedG_empty (d : Nat) : WellFormedG d .empty := by
  cases d <;> trivial

private theorem capDom_props {a b : Nat × Nat × Nat} (h : capDom a b = true) :
    a.2.2 ≤ b.2.2 ∧ b.1 ≤ a.1 ∧ b.2.1 ≤ a.2.1 := by
  unfold capDom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem insertCap_fst_le (cS cC w m : Nat) (cs : List (Nat × Nat × Nat)) :
    (insertCap cS cC w m cs).1 ≤ m := by
  unfold insertCap; split_ifs <;> omega

private theorem validCaps_insertCap (cS cC w m : Nat) (cs : List (Nat × Nat × Nat))
    (hm : ValidCaps (m, cs)) : ValidCaps (insertCap cS cC w m cs) := by
  unfold ValidCaps insertCap at *
  split_ifs with hw hany
  · exact hm
  · refine ⟨by omega, fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_filter] at hp
    rcases hp with rfl | ⟨hp_mem, _⟩
    · exact ⟨Nat.min_le_right _ _, hw⟩
    · have hpm := hm.2 p hp_mem
      exact ⟨(Nat.min_le_left _ _).trans hpm.1, hpm.2⟩
  · exact hm

private theorem capsCovers_insertCap_mono (cS0 cC0 w m : Nat) (cs : List (Nat × Nat × Nat))
    (_hm : ValidCaps (m, cs)) {cS cC v : Nat}
    (hc : CapsCovers (m, cs) cS cC v) :
    CapsCovers (insertCap cS0 cC0 w m cs) cS cC v := by
  unfold insertCap
  split_ifs with hw hany
  · exact hc
  · obtain ⟨hmv, p, hp_mem, hpv, hS, hC⟩ := hc
    refine ⟨(Nat.min_le_left _ _).trans hmv, ?_⟩
    by_cases hdom : capDom (cS0, cC0, w) p = true
    · obtain ⟨hdw, hdcS, hdcC⟩ := capDom_props hdom
      exact ⟨(cS0, cC0, w), List.mem_cons_self, hdw.trans hpv, hS.trans hdcS, hC.trans hdcC⟩
    · refine ⟨p, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hp_mem, ?_⟩), hpv, hS, hC⟩
      simp [hdom]
  · exact hc

private theorem capsCovers_insertCap_self (cS0 cC0 w m : Nat) (cs : List (Nat × Nat × Nat))
    (hm : ValidCaps (m, cs)) (hw4 : w ≤ 4)
    {cS cC v : Nat} (hwv : w ≤ v) (hS : cS ≤ cS0) (hC : cC ≤ cC0) :
    CapsCovers (insertCap cS0 cC0 w m cs) cS cC v := by
  unfold insertCap
  simp only [hw4, ↓reduceIte]
  split_ifs with hany
  · obtain ⟨a, ha_mem, ha_dom⟩ := List.any_eq_true.mp hany
    obtain ⟨hdw, hdcS, hdcC⟩ := capDom_props ha_dom
    exact ⟨(hm.2 a ha_mem).1.trans (hdw.trans hwv),
      a, ha_mem, hdw.trans hwv, hS.trans hdcS, hC.trans hdcC⟩
  · exact ⟨(Nat.min_le_right _ _).trans hwv, (cS0, cC0, w), List.mem_cons_self, hwv, hS, hC⟩

private theorem relaxCaps_fst_le (caps : List (Nat × Nat × Nat)) (m0 : Nat) (cs0 : List (Nat × Nat × Nat)) :
    (relaxCaps caps m0 cs0).1 ≤ m0 := by
  unfold relaxCaps
  induction caps generalizing m0 cs0 with
  | nil => exact le_rfl
  | cons hd tl ih =>
    rw [List.foldl_cons]
    exact (ih _ _).trans (insertCap_fst_le hd.1 hd.2.1 hd.2.2 m0 cs0)

private theorem validCaps_relaxCaps (caps : List (Nat × Nat × Nat)) (m0 : Nat) (cs0 : List (Nat × Nat × Nat))
    (hm : ValidCaps (m0, cs0)) : ValidCaps (relaxCaps caps m0 cs0) := by
  unfold relaxCaps
  induction caps generalizing m0 cs0 with
  | nil => exact hm
  | cons hd tl ih =>
    rw [List.foldl_cons]
    exact ih _ _ (validCaps_insertCap hd.1 hd.2.1 hd.2.2 m0 cs0 hm)

private theorem capsCovers_relaxCaps_mono (caps : List (Nat × Nat × Nat)) (m0 : Nat) (cs0 : List (Nat × Nat × Nat))
    (hm : ValidCaps (m0, cs0)) {cS cC v : Nat} (hc : CapsCovers (m0, cs0) cS cC v) :
    CapsCovers (relaxCaps caps m0 cs0) cS cC v := by
  unfold relaxCaps
  induction caps generalizing m0 cs0 with
  | nil => exact hc
  | cons hd tl ih =>
    rw [List.foldl_cons]
    exact ih _ _ (validCaps_insertCap hd.1 hd.2.1 hd.2.2 m0 cs0 hm)
      (capsCovers_insertCap_mono hd.1 hd.2.1 hd.2.2 m0 cs0 hm hc)

private theorem capsCovers_relaxCaps_mem (caps : List (Nat × Nat × Nat)) (m0 : Nat) (cs0 : List (Nat × Nat × Nat))
    (hm : ValidCaps (m0, cs0)) (p : Nat × Nat × Nat) (hp : p ∈ caps) (hp4 : p.2.2 ≤ 4)
    {cS cC v : Nat} (hpv : p.2.2 ≤ v) (hS : cS ≤ p.1) (hC : cC ≤ p.2.1) :
    CapsCovers (relaxCaps caps m0 cs0) cS cC v := by
  unfold relaxCaps
  induction caps generalizing m0 cs0 with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hm' := validCaps_insertCap hd.1 hd.2.1 hd.2.2 m0 cs0 hm
    rcases List.mem_cons.mp hp with rfl | htl
    · exact capsCovers_relaxCaps_mono tl _ _ hm'
        (capsCovers_insertCap_self p.1 p.2.1 p.2.2 m0 cs0 hm hp4 hpv hS hC)
    · exact ih _ _ hm' htl

private theorem wellFormedG_relaxGrpAux (caps : List (Nat × Nat × Nat)) (d k : Nat) (t : GrpTrie)
    (ht : WellFormedG d t) : WellFormedG d (relaxGrpAux caps d k t) := by
  induction d generalizing k t with
  | zero =>
    cases t with
    | empty =>
      unfold relaxGrpAux
      by_cases h4 : (relaxCaps caps 5 []).1 ≤ 4
      · simp only [h4, ↓reduceIte]
        exact ⟨h4, (validCaps_relaxCaps caps 5 [] ⟨by decide, fun _ h => by cases h⟩).2⟩
      · simp only [h4, ↓reduceIte]; exact wellFormedG_empty 0
    | leaf m cs =>
      unfold relaxGrpAux
      have hvc : ValidCaps (m, cs) := ⟨ht.1.trans (by omega), ht.2⟩
      have hle := (relaxCaps_fst_le caps m cs).trans ht.1
      exact ⟨hle, (validCaps_relaxCaps caps m cs hvc).2⟩
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | empty =>
      unfold relaxGrpAux
      split_ifs
      · exact ⟨ih (k / 2) .empty (wellFormedG_empty d), wellFormedG_empty d⟩
      · exact ⟨wellFormedG_empty d, ih (k / 2) .empty (wellFormedG_empty d)⟩
    | leaf _ _ => cases ht
    | node l r =>
      unfold relaxGrpAux
      split_ifs
      · exact ⟨ih (k / 2) l ht.1, ht.2⟩
      · exact ⟨ht.1, ih (k / 2) r ht.2⟩

private theorem wellFormedG_relaxGrp (d k : Nat) (caps : List (Nat × Nat × Nat)) (t : GrpTrie)
    (ht : WellFormedG d t) : WellFormedG d (relaxGrp d k caps t) := by
  unfold relaxGrp
  split_ifs
  · exact ht
  · exact wellFormedG_relaxGrpAux caps d k t ht

private theorem lookupG_validCaps (d k : Nat) (t : GrpTrie) (ht : WellFormedG d t) :
    ValidCaps (lookupG d k t) := by
  induction d generalizing k t with
  | zero =>
    cases t with
    | empty => exact ⟨le_rfl, fun _ h => by cases h⟩
    | leaf m cs => exact ⟨ht.1.trans (by omega), ht.2⟩
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | empty => exact ⟨le_rfl, fun _ h => by cases h⟩
    | leaf _ _ => cases ht
    | node l r =>
      unfold lookupG
      split_ifs
      · exact ih (k / 2) l ht.1
      · exact ih (k / 2) r ht.2

private theorem capsCovers_relaxGrp_mono (d k k' : Nat) (caps : List (Nat × Nat × Nat)) (t : GrpTrie)
    (ht : WellFormedG d t) {cS cC v : Nat} (hc : CapsCovers (lookupG d k' t) cS cC v) :
    CapsCovers (lookupG d k' (relaxGrp d k caps t)) cS cC v := by
  unfold relaxGrp
  split_ifs with he
  · exact hc
  · induction d generalizing k k' t with
    | zero =>
      cases t with
      | empty => simp [lookupG, CapsCovers] at hc
      | leaf m cs =>
        simp only [relaxGrpAux, lookupG] at hc ⊢
        exact capsCovers_relaxCaps_mono caps m cs ⟨ht.1.trans (by omega), ht.2⟩ hc
      | node _ _ => cases ht
    | succ d ih =>
      cases t with
      | empty => simp [lookupG, CapsCovers] at hc
      | leaf _ _ => cases ht
      | node l r =>
        unfold lookupG at hc ⊢
        unfold relaxGrpAux
        by_cases hb : (k % 2 == 0) = true <;> by_cases hb' : (k' % 2 == 0) = true <;>
          simp only [hb, hb', ↓reduceIte, Bool.false_eq_true] at hc ⊢
        · exact ih (k / 2) (k' / 2) l ht.1 hc
        · exact hc
        · exact hc
        · exact ih (k / 2) (k' / 2) r ht.2 hc

private theorem capsCovers_relaxGrp_mem (d k : Nat) (caps : List (Nat × Nat × Nat)) (t : GrpTrie)
    (ht : WellFormedG d t) (p : Nat × Nat × Nat) (hp : p ∈ caps) (hp4 : p.2.2 ≤ 4)
    {cS cC v : Nat} (hpv : p.2.2 ≤ v) (hS : cS ≤ p.1) (hC : cC ≤ p.2.1) :
    CapsCovers (lookupG d k (relaxGrp d k caps t)) cS cC v := by
  unfold relaxGrp
  have hne : caps.isEmpty = false := by cases caps <;> simp_all
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  induction d generalizing k t with
  | zero =>
    cases t with
    | empty =>
      unfold relaxGrpAux
      have hcov := capsCovers_relaxCaps_mem caps 5 [] ⟨by decide, fun _ h => by cases h⟩
        p hp hp4 hpv hS hC
      have hle4 : (relaxCaps caps 5 []).1 ≤ 4 :=
        (capsCovers_relaxCaps_mem caps 5 [] ⟨by decide, fun _ h => by cases h⟩
          p hp hp4 (le_refl p.2.2) (le_refl _) (le_refl _)).1.trans hp4
      rw [ite_eq_left_iff.mpr fun h => absurd hle4 h]
      exact hcov
    | leaf m cs =>
      simp only [relaxGrpAux, lookupG]
      exact capsCovers_relaxCaps_mem caps m cs ⟨ht.1.trans (by omega), ht.2⟩ p hp hp4 hpv hS hC
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | empty =>
      unfold relaxGrpAux
      by_cases hb : (k % 2 == 0) = true <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, lookupG]
      · exact ih (k / 2) .empty (wellFormedG_empty d)
      · exact ih (k / 2) .empty (wellFormedG_empty d)
    | leaf _ _ => cases ht
    | node l r =>
      unfold relaxGrpAux
      by_cases hb : (k % 2 == 0) = true <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, lookupG]
      · exact ih (k / 2) l ht.1
      · exact ih (k / 2) r ht.2

private theorem wellFormedG_foldl {α : Type} (d : Nat) (l : List α)
    (step : GrpTrie → α → GrpTrie)
    (hwf : ∀ acc a, WellFormedG d acc → WellFormedG d (step acc a))
    (init : GrpTrie) (hinit : WellFormedG d init) :
    WellFormedG d (l.foldl step init) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
    rw [List.foldl_cons]
    exact ih _ (hwf init hd hinit)

private theorem capsCovers_foldl_mono {α : Type} (d : Nat) (l : List α)
    (step : GrpTrie → α → GrpTrie)
    (hwf : ∀ acc a, WellFormedG d acc → WellFormedG d (step acc a))
    (hmono : ∀ acc a k cS cC v, WellFormedG d acc →
      CapsCovers (lookupG d k acc) cS cC v → CapsCovers (lookupG d k (step acc a)) cS cC v)
    (init : GrpTrie) (hinit : WellFormedG d init) {k cS cC v : Nat}
    (hc : CapsCovers (lookupG d k init) cS cC v) :
    CapsCovers (lookupG d k (l.foldl step init)) cS cC v := by
  induction l generalizing init with
  | nil => exact hc
  | cons hd tl ih =>
    rw [List.foldl_cons]
    exact ih _ (hwf init hd hinit) (hmono init hd k cS cC v hinit hc)

private theorem capsCovers_foldl_step {α : Type} (d : Nat) (l : List α)
    (step : GrpTrie → α → GrpTrie)
    (hwf : ∀ acc a, WellFormedG d acc → WellFormedG d (step acc a))
    (hmono : ∀ acc a k cS cC v, WellFormedG d acc →
      CapsCovers (lookupG d k acc) cS cC v → CapsCovers (lookupG d k (step acc a)) cS cC v)
    (init : GrpTrie) (hinit : WellFormedG d init) (a : α) (ha : a ∈ l)
    (k cS cC v : Nat)
    (hstep : ∀ acc, WellFormedG d acc → CapsCovers (lookupG d k (step acc a)) cS cC v) :
    CapsCovers (lookupG d k (l.foldl step init)) cS cC v := by
  induction l generalizing init with
  | nil => cases ha
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hnext := hwf init hd hinit
    rcases List.mem_cons.mp ha with rfl | htl
    · exact capsCovers_foldl_mono d tl step hwf hmono _ (hwf init a hinit) (hstep init hinit)
    · exact ih _ (hwf init hd hinit) htl

private theorem toListG_mem_wf_aux (d prefixK mul : Nat) (t : GrpTrie) (ht : WellFormedG d t) :
    ∀ g ∈ toListG t d prefixK mul,
      ∃ j < 2 ^ d, g.1 = prefixK + j * mul ∧ g.2.1 ≤ 4 ∧ ∀ p ∈ g.2.2, g.2.1 ≤ p.2.2 ∧ p.2.2 ≤ 4 := by
  induction d generalizing prefixK mul t with
  | zero =>
    intro g hg
    cases t with
    | empty => cases hg
    | leaf m cs =>
      simp only [toListG, List.mem_singleton] at hg
      rw [hg]
      exact ⟨0, by decide, by ring, ht.1, ht.2⟩
    | node _ _ => cases ht
  | succ d ih =>
    intro g hg
    cases t with
    | empty => cases hg
    | leaf _ _ => cases ht
    | node l r =>
      unfold toListG at hg
      rw [List.mem_append] at hg
      rcases hg with hl | hr
      · obtain ⟨j, hj, h1, h2⟩ := ih prefixK (mul * 2) l ht.1 g hl
        refine ⟨2 * j, ?_, ?_, h2⟩
        · rw [Nat.pow_succ]; omega
        · rw [h1]; ring
      · obtain ⟨j, hj, h1, h2⟩ := ih (prefixK + mul) (mul * 2) r ht.2 g hr
        refine ⟨2 * j + 1, ?_, ?_, h2⟩
        · rw [Nat.pow_succ]; omega
        · rw [h1]; ring

private theorem toListG_mem_wf (d : Nat) (t : GrpTrie) (ht : WellFormedG d t) :
    ∀ g ∈ toListG t d 0 1, g.1 < 2 ^ d ∧ g.2.1 ≤ 4 ∧ ValidCaps g.2 := by
  intro g hg
  obtain ⟨j, hj, h1, hm, hcs⟩ := toListG_mem_wf_aux d 0 1 t ht g hg
  have h1' : g.1 = j := by omega
  exact ⟨h1' ▸ hj, hm, hm.trans (by omega), hcs⟩

private theorem toListG_mem_aux (d prefixK mul : Nat) (hmul : 0 < mul) (t : GrpTrie)
    (ht : WellFormedG d t) (j m : Nat) (cs : List (Nat × Nat × Nat)) (hj : j < 2 ^ d) (hm : m ≤ 4) :
    (prefixK + j * mul, m, cs) ∈ toListG t d prefixK mul ↔ lookupG d j t = (m, cs) := by
  induction d generalizing prefixK mul t j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    cases t with
    | empty =>
      simp only [toListG, lookupG, List.not_mem_nil, Prod.mk.injEq, false_iff, not_and]
      intro h; omega
    | leaf w ys => simp [toListG, lookupG, eq_comm]
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | empty =>
      simp only [toListG, lookupG, List.not_mem_nil, Prod.mk.injEq, false_iff, not_and]
      intro h; omega
    | leaf _ _ => cases ht
    | node l r =>
      unfold toListG lookupG
      rw [List.mem_append]
      have hj2 : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
      by_cases hb : (j % 2 == 0) = true
      · have hjmod : j = 2 * (j / 2) := by
          have : j % 2 = 0 := Nat.beq_eq.mp hb
          omega
        have hleft : prefixK + j * mul = prefixK + (j / 2) * (mul * 2) := by
          conv_lhs => rw [hjmod]
          ring
        have hnotR : ∀ g ∈ toListG r d (prefixK + mul) (mul * 2),
            g.1 ≠ prefixK + j * mul := by
          intro g hg heq
          obtain ⟨q0, _, hq0, _⟩ := toListG_mem_wf_aux d (prefixK + mul) (mul * 2) r ht.2 g hg
          rw [heq] at hq0
          have hrem : j * mul = mul + q0 * (mul * 2) := by omega
          have hdiv : j = 1 + q0 * 2 := by
            have := congrArg (· / mul) hrem
            simpa [Nat.mul_div_cancel _ hmul, show mul + q0 * (mul * 2) = (1 + q0 * 2) * mul by ring,
              Nat.mul_div_cancel _ hmul] using this
          omega
        simp only [hb, ↓reduceIte]
        constructor
        · rintro (hl | hr)
          · rw [hleft] at hl
            exact (ih prefixK (mul * 2) (by omega) l ht.1 (j / 2) hj2).mp hl
          · exact absurd rfl (hnotR (prefixK + j * mul, m, cs) hr)
        · intro hlu
          left; rw [hleft]
          exact (ih prefixK (mul * 2) (by omega) l ht.1 (j / 2) hj2).mpr hlu
      · have hjmod : j = 2 * (j / 2) + 1 := by
          have : j % 2 ≠ 0 := fun h0 => hb (Nat.beq_eq.mpr h0)
          omega
        have hright : prefixK + j * mul = (prefixK + mul) + (j / 2) * (mul * 2) := by
          conv_lhs => rw [hjmod]
          ring
        have hnotL : ∀ g ∈ toListG l d prefixK (mul * 2),
            g.1 ≠ prefixK + j * mul := by
          intro g hg heq
          obtain ⟨q0, _, hq0, _⟩ := toListG_mem_wf_aux d prefixK (mul * 2) l ht.1 g hg
          rw [heq] at hq0
          have hrem : j * mul = q0 * (mul * 2) := by omega
          have hdiv : j = q0 * 2 := by
            have := congrArg (· / mul) hrem
            simpa [Nat.mul_div_cancel _ hmul, show q0 * (mul * 2) = (q0 * 2) * mul by ring,
              Nat.mul_div_cancel _ hmul] using this
          omega
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (hl | hr)
          · exact absurd rfl (hnotL (prefixK + j * mul, m, cs) hl)
          · rw [hright] at hr
            exact (ih (prefixK + mul) (mul * 2) (by omega) r ht.2 (j / 2) hj2).mp hr
        · intro hlu
          right; rw [hright]
          exact (ih (prefixK + mul) (mul * 2) (by omega) r ht.2 (j / 2) hj2).mpr hlu

private theorem mem_toListG_iff (d : Nat) (t : GrpTrie) (ht : WellFormedG d t)
    (k m : Nat) (cs : List (Nat × Nat × Nat)) (hk : k < 2 ^ d) (hm : m ≤ 4) :
    (k, m, cs) ∈ toListG t d 0 1 ↔ lookupG d k t = (m, cs) := by
  simpa using toListG_mem_aux d 0 1 (by decide) t ht k m cs hk hm

private theorem capsCovers_mem_toListG (d : Nat) (t : GrpTrie) (ht : WellFormedG d t)
    (k cS cC v : Nat) (hk : k < 2 ^ d) (hv : v ≤ 4)
    (hc : CapsCovers (lookupG d k t) cS cC v) :
    ∃ g ∈ toListG t d 0 1, g.1 = k ∧ ValidCaps g.2 ∧ CapsCovers g.2 cS cC v := by
  let res := lookupG d k t
  have hm4 : res.1 ≤ 4 := hc.1.trans hv
  refine ⟨(k, res.1, res.2), (mem_toListG_iff d t ht k res.1 res.2 hk hm4).mpr rfl,
    rfl, lookupG_validCaps d k t ht, hc⟩

private theorem validCaps_mergeCaps (delta : Nat) (xs ys : List (Nat × Nat × Nat)) :
    ValidCaps (mergeCaps delta xs ys) := by
  unfold mergeCaps
  have hinner : ∀ (ybs : List (Nat × Nat × Nat)) (x : Nat × Nat × Nat) (acc : Nat × List (Nat × Nat × Nat)),
      ValidCaps acc → ValidCaps (ybs.foldl (fun acc2 y =>
        let cost := x.2.2 + y.2.2 + delta
        if cost ≤ 4 then
          insertCap (min 3 (x.1 + y.1)) (min 3 (x.2.1 + y.2.1)) cost acc2.1 acc2.2
        else acc2) acc) := by
    intro ybs x
    induction ybs with
    | nil => intro _ hacc; exact hacc
    | cons hd tl ih =>
      intro acc hacc
      rw [List.foldl_cons]
      apply ih
      dsimp only
      split_ifs
      · exact validCaps_insertCap _ _ _ acc.1 acc.2 hacc
      · exact hacc
  have houter : ∀ (xas : List (Nat × Nat × Nat)) (acc : Nat × List (Nat × Nat × Nat)),
      ValidCaps acc → ValidCaps (xas.foldl (fun acc x =>
        ys.foldl (fun acc2 y =>
          let cost := x.2.2 + y.2.2 + delta
          if cost ≤ 4 then
            insertCap (min 3 (x.1 + y.1)) (min 3 (x.2.1 + y.2.1)) cost acc2.1 acc2.2
          else acc2) acc) acc) := by
    intro xas
    induction xas with
    | nil => intro _ hacc; exact hacc
    | cons hd tl ih =>
      intro acc hacc
      rw [List.foldl_cons]
      exact ih _ (hinner ys hd acc hacc)
  exact houter xs (5, []) ⟨le_rfl, fun _ h => by cases h⟩

private theorem capsCovers_mergeCaps (delta m1 m2 : Nat) (xs ys : List (Nat × Nat × Nat))
    {cS1 cC1 v1 cS2 cC2 v2 : Nat}
    (h1 : CapsCovers (m1, xs) cS1 cC1 v1)
    (h2 : CapsCovers (m2, ys) cS2 cC2 v2)
    (h4 : v1 + v2 + delta ≤ 4) :
    CapsCovers (mergeCaps delta xs ys) (min 3 (cS1 + cS2)) (min 3 (cC1 + cC2)) (v1 + v2 + delta) := by
  obtain ⟨_, x, hx, hxv, hxS, hxC⟩ := h1
  obtain ⟨_, y, hy, hyv, hyS, hyC⟩ := h2
  let stepY : Nat × Nat × Nat → Nat × List (Nat × Nat × Nat) → Nat × Nat × Nat → Nat × List (Nat × Nat × Nat) :=
    fun x0 acc2 y0 =>
      let cost := x0.2.2 + y0.2.2 + delta
      if cost ≤ 4 then
        insertCap (min 3 (x0.1 + y0.1)) (min 3 (x0.2.1 + y0.2.1)) cost acc2.1 acc2.2
      else acc2
  have hY_vc : ∀ x0 (ybs : List (Nat × Nat × Nat)) acc,
      ValidCaps acc → ValidCaps (ybs.foldl (stepY x0) acc) := by
    intro x0 ybs
    induction ybs with
    | nil => intro _ h; exact h
    | cons hd tl ih =>
      intro acc h; rw [List.foldl_cons]; apply ih; dsimp only [stepY]; split_ifs
      · exact validCaps_insertCap _ _ _ acc.1 acc.2 h
      · exact h
  have hY_mono : ∀ x0 (ybs : List (Nat × Nat × Nat)) acc cS cC v,
      ValidCaps acc → CapsCovers acc cS cC v → CapsCovers (ybs.foldl (stepY x0) acc) cS cC v := by
    intro x0 ybs
    induction ybs with
    | nil => intro _ _ _ _ _ h; exact h
    | cons hd tl ih =>
      intro acc cS cC v hvc hcov
      rw [List.foldl_cons]
      have h1_vc : ValidCaps (stepY x0 acc hd) := by
        dsimp only [stepY]; split_ifs
        · exact validCaps_insertCap _ _ _ acc.1 acc.2 hvc
        · exact hvc
      have h1_cov : CapsCovers (stepY x0 acc hd) cS cC v := by
        dsimp only [stepY]; split_ifs
        · exact capsCovers_insertCap_mono _ _ _ acc.1 acc.2 hvc hcov
        · exact hcov
      exact ih _ cS cC v h1_vc h1_cov
  have hX_mono : ∀ (xas : List (Nat × Nat × Nat)) acc cS cC v,
      ValidCaps acc → CapsCovers acc cS cC v →
      CapsCovers (xas.foldl (fun s x0 => ys.foldl (stepY x0) s) acc) cS cC v := by
    intro xas
    induction xas with
    | nil => intro _ _ _ _ _ h; exact h
    | cons hd tl ih =>
      intro acc cS cC v hvc hcov
      rw [List.foldl_cons]
      exact ih _ cS cC v (hY_vc hd ys acc hvc) (hY_mono hd ys acc cS cC v hvc hcov)
  have hY_hit : ∀ (ybs : List (Nat × Nat × Nat)) acc,
      ValidCaps acc → y ∈ ybs →
      CapsCovers (ybs.foldl (stepY x) acc)
        (min 3 (cS1 + cS2)) (min 3 (cC1 + cC2)) (v1 + v2 + delta) := by
    intro ybs
    induction ybs with
    | nil => intro _ _ hyb; cases hyb
    | cons hd tl ih =>
      intro acc hvc hyb
      rw [List.foldl_cons]
      have h1_vc : ValidCaps (stepY x acc hd) := by
        dsimp only [stepY]; split_ifs
        · exact validCaps_insertCap _ _ _ acc.1 acc.2 hvc
        · exact hvc
      rcases List.mem_cons.mp hyb with rfl | htl
      · refine hY_mono x tl _ _ _ _ h1_vc ?_
        dsimp only [stepY]
        have hcost4 : x.2.2 + y.2.2 + delta ≤ 4 := by omega
        simp only [hcost4, ↓reduceIte]
        refine capsCovers_insertCap_self (min 3 (x.1 + y.1)) (min 3 (x.2.1 + y.2.1))
          (x.2.2 + y.2.2 + delta) acc.1 acc.2 hvc hcost4 (by omega) (by omega) (by omega)
      · exact ih _ h1_vc htl
  have hX_hit : ∀ (xas : List (Nat × Nat × Nat)) acc,
      ValidCaps acc → x ∈ xas →
      CapsCovers (xas.foldl (fun s x0 => ys.foldl (stepY x0) s) acc)
        (min 3 (cS1 + cS2)) (min 3 (cC1 + cC2)) (v1 + v2 + delta) := by
    intro xas
    induction xas with
    | nil => intro _ _ hxa; cases hxa
    | cons hd tl ih =>
      intro acc hvc hxa
      rw [List.foldl_cons]
      have h1_vc := hY_vc hd ys acc hvc
      rcases List.mem_cons.mp hxa with rfl | htl
      · exact hX_mono tl _ _ _ _ h1_vc (hY_hit ys acc hvc hy)
      · exact ih _ h1_vc htl
  exact hX_hit xs (5, []) ⟨le_rfl, fun _ h => by cases h⟩ hx

def splitParityAux (l r : List (Nat × List (Nat × Nat × Nat))) :
    List (Nat × List (Nat × Nat × Nat)) →
    List (Nat × List (Nat × Nat × Nat)) × List (Nat × List (Nat × Nat × Nat))
  | [] => (l, r)
  | (k, cs) :: rest =>
    if k % 2 == 0 then splitParityAux ((k / 2, cs) :: l) r rest
    else splitParityAux l ((k / 2, cs) :: r) rest

def buildGrpTrie : Nat → List (Nat × List (Nat × Nat × Nat)) → GrpTrie
  | _, [] => .empty
  | 0, items =>
    let res := items.foldl (fun acc it => relaxCaps it.2 acc.1 acc.2) (5, [])
    if res.1 ≤ 4 then .leaf res.1 res.2 else .empty
  | d + 1, items =>
    let lr := splitParityAux [] [] items
    .node (buildGrpTrie d lr.1) (buildGrpTrie d lr.2)

private theorem validCaps_foldl_relaxCaps (xs : List (Nat × List (Nat × Nat × Nat)))
    (m0 : Nat) (cs0 : List (Nat × Nat × Nat)) (hm : ValidCaps (m0, cs0)) :
    ValidCaps (xs.foldl (fun acc it => relaxCaps it.2 acc.1 acc.2) (m0, cs0)) := by
  induction xs generalizing m0 cs0 with
  | nil => exact hm
  | cons hd tl ih =>
    rw [List.foldl_cons]
    exact ih _ _ (validCaps_relaxCaps hd.2 m0 cs0 hm)

private theorem capsCovers_foldl_relaxCaps_mono (xs : List (Nat × List (Nat × Nat × Nat)))
    (m0 : Nat) (cs0 : List (Nat × Nat × Nat)) (hm : ValidCaps (m0, cs0))
    {cS cC v : Nat} (hc : CapsCovers (m0, cs0) cS cC v) :
    CapsCovers (xs.foldl (fun acc it => relaxCaps it.2 acc.1 acc.2) (m0, cs0)) cS cC v := by
  induction xs generalizing m0 cs0 with
  | nil => exact hc
  | cons hd tl ih =>
    rw [List.foldl_cons]
    exact ih _ _ (validCaps_relaxCaps hd.2 m0 cs0 hm)
      (capsCovers_relaxCaps_mono hd.2 m0 cs0 hm hc)

private theorem capsCovers_foldl_relaxCaps_mem (xs : List (Nat × List (Nat × Nat × Nat)))
    (m0 : Nat) (cs0 : List (Nat × Nat × Nat)) (hm : ValidCaps (m0, cs0))
    (it : Nat × List (Nat × Nat × Nat)) (hit : it ∈ xs)
    (p : Nat × Nat × Nat) (hp : p ∈ it.2) (hp4 : p.2.2 ≤ 4)
    {cS cC v : Nat} (hpv : p.2.2 ≤ v) (hS : cS ≤ p.1) (hC : cC ≤ p.2.1) :
    CapsCovers (xs.foldl (fun acc x => relaxCaps x.2 acc.1 acc.2) (m0, cs0)) cS cC v := by
  induction xs generalizing m0 cs0 with
  | nil => cases hit
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hm' := validCaps_relaxCaps hd.2 m0 cs0 hm
    rcases List.mem_cons.mp hit with rfl | htl
    · exact capsCovers_foldl_relaxCaps_mono tl _ _ hm'
        (capsCovers_relaxCaps_mem it.2 m0 cs0 hm p hp hp4 hpv hS hC)
    · exact ih _ _ hm' htl

private theorem mem_splitParityAux_acc (l r rest : List (Nat × List (Nat × Nat × Nat)))
    (q : Nat) (caps : List (Nat × Nat × Nat)) :
    ((q, caps) ∈ l → (q, caps) ∈ (splitParityAux l r rest).1) ∧
    ((q, caps) ∈ r → (q, caps) ∈ (splitParityAux l r rest).2) := by
  induction rest generalizing l r with
  | nil => exact ⟨fun h => h, fun h => h⟩
  | cons hd tl ih =>
    rcases hd with ⟨k0, cs0⟩
    by_cases hb0 : (k0 % 2 == 0) = true
    · simp only [splitParityAux, hb0, ↓reduceIte]
      have hrec := ih ((k0 / 2, cs0) :: l) r
      exact ⟨fun hl => hrec.1 (List.mem_cons_of_mem _ hl), hrec.2⟩
    · have hb0' : (k0 % 2 == 0) = false := by revert hb0; cases (k0 % 2 == 0) <;> simp
      simp only [splitParityAux, hb0', Bool.false_eq_true, ↓reduceIte]
      have hrec := ih l ((k0 / 2, cs0) :: r)
      exact ⟨hrec.1, fun hr => hrec.2 (List.mem_cons_of_mem _ hr)⟩

private theorem mem_splitParityAux (l r rest : List (Nat × List (Nat × Nat × Nat)))
    (k : Nat) (caps : List (Nat × Nat × Nat)) :
    ((k, caps) ∈ rest →
      ((k % 2 == 0) = true → (k / 2, caps) ∈ (splitParityAux l r rest).1) ∧
      ((k % 2 == 0) = false → (k / 2, caps) ∈ (splitParityAux l r rest).2)) ∧
    ((k, caps) ∈ l → (k, caps) ∈ (splitParityAux l r rest).1) ∧
    ((k, caps) ∈ r → (k, caps) ∈ (splitParityAux l r rest).2) := by
  refine ⟨?_, mem_splitParityAux_acc l r rest k caps⟩
  induction rest generalizing l r with
  | nil => intro h; cases h
  | cons hd tl ih =>
    rcases hd with ⟨k0, cs0⟩
    by_cases hb0 : (k0 % 2 == 0) = true
    · simp only [splitParityAux, hb0, ↓reduceIte]
      intro hmem
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq
        exact ⟨fun _ => (mem_splitParityAux_acc ((k / 2, caps) :: l) r tl (k / 2) caps).1 List.mem_cons_self,
          fun hf => absurd hb0 (by simp [hf])⟩
      · exact ih ((k0 / 2, cs0) :: l) r htl
    · have hb0' : (k0 % 2 == 0) = false := by revert hb0; cases (k0 % 2 == 0) <;> simp
      simp only [splitParityAux, hb0', Bool.false_eq_true, ↓reduceIte]
      intro hmem
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq
        exact ⟨fun ht => absurd ht hb0,
          fun _ => (mem_splitParityAux_acc l ((k / 2, caps) :: r) tl (k / 2) caps).2 List.mem_cons_self⟩
      · exact ih l ((k0 / 2, cs0) :: r) htl

private theorem wellFormedG_buildGrpTrie (d : Nat) (items : List (Nat × List (Nat × Nat × Nat))) :
    WellFormedG d (buildGrpTrie d items) := by
  induction d generalizing items with
  | zero =>
    cases items with
    | nil => exact wellFormedG_empty 0
    | cons hd tl =>
      unfold buildGrpTrie
      by_cases h4 : (List.foldl (fun acc it => relaxCaps it.2 acc.1 acc.2) (5, []) (hd :: tl)).1 ≤ 4
      · simp only [h4, ↓reduceIte]
        exact ⟨h4, (validCaps_foldl_relaxCaps (hd :: tl) 5 [] ⟨by decide, fun _ h => by cases h⟩).2⟩
      · simp only [h4, ↓reduceIte]; exact wellFormedG_empty 0
  | succ d ih =>
    cases items with
    | nil => exact wellFormedG_empty (d + 1)
    | cons hd tl =>
      exact ⟨ih _, ih _⟩

private theorem capsCovers_buildGrpTrie_mem (d k : Nat) (items : List (Nat × List (Nat × Nat × Nat)))
    (caps : List (Nat × Nat × Nat)) (hmem : (k, caps) ∈ items)
    (p : Nat × Nat × Nat) (hp : p ∈ caps) (hp4 : p.2.2 ≤ 4)
    {cS cC v : Nat} (hpv : p.2.2 ≤ v) (hS : cS ≤ p.1) (hC : cC ≤ p.2.1) :
    CapsCovers (lookupG d k (buildGrpTrie d items)) cS cC v := by
  induction d generalizing k items with
  | zero =>
    cases items with
    | nil => cases hmem
    | cons hd tl =>
      unfold buildGrpTrie
      have hcov := capsCovers_foldl_relaxCaps_mem (hd :: tl) 5 []
        ⟨by decide, fun _ h => by cases h⟩ (k, caps) hmem p hp hp4 hpv hS hC
      have hle4 : ((hd :: tl).foldl (fun acc x => relaxCaps x.2 acc.1 acc.2) (5, [])).1 ≤ 4 :=
        (capsCovers_foldl_relaxCaps_mem (hd :: tl) 5 [] ⟨by decide, fun _ h => by cases h⟩
          (k, caps) hmem p hp hp4 (le_refl p.2.2) (le_refl _) (le_refl _)).1.trans hp4
      simp only [hle4, ↓reduceIte]
      exact hcov
  | succ d ih =>
    cases items with
    | nil => cases hmem
    | cons hd tl =>
      unfold buildGrpTrie lookupG
      have hsp := (mem_splitParityAux [] [] (hd :: tl) k caps).1 hmem
      by_cases hb : (k % 2 == 0) = true
      · simp only [hb, ↓reduceIte]
        exact ih (k / 2) _ (hsp.1 hb)
      · have hb' : (k % 2 == 0) = false := by revert hb; cases (k % 2 == 0) <;> simp
        simp only [hb', Bool.false_eq_true, ↓reduceIte]
        exact ih (k / 2) _ (hsp.2 hb')

def itemsOfFilterMap (l : List Nat) (keyFn cSFn cCFn wFn : Nat → Nat) :
    List (Nat × List (Nat × Nat × Nat)) :=
  l.filterMap fun k =>
    let w := wFn k
    if w ≤ 4 then some (keyFn k, [(cSFn k, cCFn k, w)]) else none

def buildFilterMapGrp (d : Nat) (l : List Nat) (keyFn cSFn cCFn wFn : Nat → Nat) : GrpTrie :=
  buildGrpTrie d (itemsOfFilterMap l keyFn cSFn cCFn wFn)

private theorem buildFilterMapGrp_wf (d : Nat) (l : List Nat) (keyFn cSFn cCFn wFn : Nat → Nat) :
    WellFormedG d (buildFilterMapGrp d l keyFn cSFn cCFn wFn) :=
  wellFormedG_buildGrpTrie d _

private theorem buildFilterMapGrp_sound (d : Nat) (l : List Nat) (keyFn cSFn cCFn wFn : Nat → Nat)
    (k : Nat) (hk : k ∈ l) (hw : wFn k ≤ 4) {cS cC : Nat}
    (hS : cS ≤ cSFn k) (hC : cC ≤ cCFn k) :
    CapsCovers (lookupG d (keyFn k) (buildFilterMapGrp d l keyFn cSFn cCFn wFn)) cS cC (wFn k) := by
  have hmem : (keyFn k, [(cSFn k, cCFn k, wFn k)]) ∈ itemsOfFilterMap l keyFn cSFn cCFn wFn :=
    List.mem_filterMap.mpr ⟨k, hk, by simp [hw]⟩
  exact capsCovers_buildGrpTrie_mem d (keyFn k) _ _ hmem
    (cSFn k, cCFn k, wFn k) List.mem_cons_self hw le_rfl hS hC

attribute [irreducible] buildFilterMapGrp

def joinItems (lA lB : List (Nat × Nat × List (Nat × Nat × Nat)))
    (deltaFn keyFn : Nat → Nat → Nat) : List (Nat × List (Nat × Nat × Nat)) :=
  let b0 := lB.filter fun g => decide (g.2.1 = 0)
  let b1 := lB.filter fun g => decide (g.2.1 ≤ 1)
  let b2 := lB.filter fun g => decide (g.2.1 ≤ 2)
  let b3 := lB.filter fun g => decide (g.2.1 ≤ 3)
  let b4 := lB.filter fun g => decide (g.2.1 ≤ 4)
  lA.flatMap fun gA =>
    (bucketByCost4 b0 b1 b2 b3 b4 gA.2.1).filterMap fun gB =>
      let dx := deltaFn gA.1 gB.1
      if gA.2.1 + gB.2.1 + dx ≤ 4 then
        let res := mergeCaps dx gA.2.2 gB.2.2
        if res.1 ≤ 4 then some (keyFn gA.1 gB.1, res.2) else none
      else none

def joinGrpTrie (d : Nat) (lA lB : List (Nat × Nat × List (Nat × Nat × Nat)))
    (deltaFn keyFn : Nat → Nat → Nat) : GrpTrie :=
  buildGrpTrie d (joinItems lA lB deltaFn keyFn)

private theorem joinGrpTrie_wf (d : Nat) (lA lB : List (Nat × Nat × List (Nat × Nat × Nat)))
    (deltaFn keyFn : Nat → Nat → Nat) :
    WellFormedG d (joinGrpTrie d lA lB deltaFn keyFn) :=
  wellFormedG_buildGrpTrie d _

private theorem joinGrpTrie_sound (d : Nat) (lA lB : List (Nat × Nat × List (Nat × Nat × Nat)))
    (deltaFn keyFn : Nat → Nat → Nat)
    (gA gB : Nat × Nat × List (Nat × Nat × Nat)) (hgA : gA ∈ lA) (hgB : gB ∈ lB)
    {cSA cCA vA cSB cCB vB : Nat}
    (hcovA : CapsCovers gA.2 cSA cCA vA) (hcovB : CapsCovers gB.2 cSB cCB vB)
    (h4 : vA + vB + deltaFn gA.1 gB.1 ≤ 4) :
    CapsCovers (lookupG d (keyFn gA.1 gB.1) (joinGrpTrie d lA lB deltaFn keyFn))
      (min 3 (cSA + cSB)) (min 3 (cCA + cCB)) (vA + vB + deltaFn gA.1 gB.1) := by
  have hsum_m : gA.2.1 + gB.2.1 + deltaFn gA.1 gB.1 ≤ 4 := by
    have := hcovA.1; have := hcovB.1; omega
  have hmB_pick := mem_bucketByCost4_fn (fun q : Nat × Nat × List (Nat × Nat × Nat) => q.2.1)
    lB gB hgB gA.2.1 (by omega)
  have hmerge := capsCovers_mergeCaps (deltaFn gA.1 gB.1) gA.2.1 gB.2.1 gA.2.2 gB.2.2 hcovA hcovB h4
  have hres4 : (mergeCaps (deltaFn gA.1 gB.1) gA.2.2 gB.2.2).1 ≤ 4 := hmerge.1.trans h4
  have hmem : (keyFn gA.1 gB.1, (mergeCaps (deltaFn gA.1 gB.1) gA.2.2 gB.2.2).2) ∈
      joinItems lA lB deltaFn keyFn := by
    refine List.mem_flatMap.mpr ⟨gA, hgA, List.mem_filterMap.mpr ⟨gB, hmB_pick, ?_⟩⟩
    dsimp only
    simp [hsum_m, hres4]
  obtain ⟨_, p, hp_mem, hpv, hpS, hpC⟩ := hmerge
  exact capsCovers_buildGrpTrie_mem d (keyFn gA.1 gB.1) _ _ hmem p hp_mem
    (hpv.trans h4) hpv hpS hpC

def grpKeyAFast (k : Nat) : Nat :=
  let b := fun i => (k / pow2Fast i) % 2
  let fAB := b 1 + 2 * b 3 + 4 * b 5
  let fAC := b 0 + 2 * b 5
  let t16 := b 7
  (fAB * 4 + fAC) * 2 + t16

def grpKeyBFast (k : Nat) : Nat :=
  let b := fun i => (k / pow2Fast i) % 2
  let fAB := b 2 + 2 * b 3 + 4 * b 0
  let fBC := b 0 + 2 * b 1
  let t18 := b 7
  (fAB * 4 + fBC) * 2 + t18

def grpKeyCFast (k : Nat) : Nat :=
  let b := fun i => (k / pow2Fast i) % 2
  let fABC := b 3 + 2 * b 6 + 4 * b 7 + 8 * b 1
  let tC := b 0 + 2 * b 5 + 4 * b 1
  fABC * 8 + tC

private def grpKeyAMask (m : Nat) : Nat :=
  let fAB := bitsBit (m.testBit 7) + 2 * bitsBit (m.testBit 11) + 4 * bitsBit (m.testBit 14)
  let fAC := bitsBit (m.testBit 0) + 2 * bitsBit (m.testBit 14)
  let t16 := bitsBit (m.testBit 16)
  (fAB * 4 + fAC) * 2 + t16

private def grpKeyBMask (m : Nat) : Nat :=
  let fAB := bitsBit (m.testBit 3) + 2 * bitsBit (m.testBit 4) + 4 * bitsBit (m.testBit 1)
  let fBC := bitsBit (m.testBit 1) + 2 * bitsBit (m.testBit 2)
  let t18 := bitsBit (m.testBit 18)
  (fAB * 4 + fBC) * 2 + t18

private def grpKeyCMask (m : Nat) : Nat :=
  let fABC := bitsBit (m.testBit 19) + 2 * bitsBit (m.testBit 24) +
    4 * bitsBit (m.testBit 25) + 8 * bitsBit (m.testBit 10)
  let tC := bitsBit (m.testBit 9) + 2 * bitsBit (m.testBit 23) + 4 * bitsBit (m.testBit 10)
  fABC * 8 + tC

@[irreducible] def pTabAG : GrpTrie :=
  buildFilterMapGrp 6 (List.range 256) grpKeyAFast
    (fun k => min 3 (popCntFast 8 k)) (fun k => min 3 (8 - popCntFast 8 k))
    (crossIdxFast pIdxEdgesA)

@[irreducible] def pTabBG : GrpTrie :=
  buildFilterMapGrp 6 (List.range 1024) grpKeyBFast
    (fun k => min 3 (popCntFast 10 k)) (fun k => min 3 (10 - popCntFast 10 k))
    (crossIdxFast pIdxEdgesB)

@[irreducible] def pTabCG : GrpTrie :=
  buildFilterMapGrp 7 (List.range 512) grpKeyCFast
    (fun k => min 3 (popCntFast 9 k)) (fun k => min 3 (9 - popCntFast 9 k))
    (crossIdxFast pIdxEdgesC)

@[irreducible] def pTabABG : GrpTrie :=
  joinGrpTrie 6 (toListG pTabAG 6 0 1) (toListG pTabBG 6 0 1)
    (fun kA kB => pcXor4 (kA / 8) (kB / 8))
    (fun kA kB =>
      let fABC := (kA / 2) % 4 + 4 * ((kB / 2) % 4)
      (fABC * 2 + kA % 2) * 2 + kB % 2)

@[irreducible] def pCutGrpTrie : GrpTrie :=
  joinGrpTrie 5 (toListG pTabABG 6 0 1) (toListG pTabCG 7 0 1)
    (fun kAB kC => pcXor4 (kAB / 4) (kC / 8))
    (fun kAB kC =>
      let tC := kC % 8
      (tC % 4) + 4 * (kAB % 2) + (tC / 4) * 8 + 16 * ((kAB / 2) % 2))

def pCutGrps : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  toListG pCutGrpTrie 5 0 1

@[irreducible] def cCutGrpTrie : GrpTrie :=
  buildFilterMapGrp 5 (List.range 32)
    (fun m => let b := fun i => (m / pow2Fast i) % 2
      b 0 + 2 * b 1 + 4 * b 2 + 8 * b 4 + 16 * b 3)
    (fun m => min 3 (popCntFast 5 m)) (fun m => min 3 (5 - popCntFast 5 m))
    (crossIdxFast cPentagonEdges)

def cCutGrps : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  toListG cCutGrpTrie 5 0 1

@[irreducible] def blockCutGrpTrie : GrpTrie :=
  buildGrpTrie 5 ((pCutGrps.map fun g => (g.1, g.2.2)) ++ (cCutGrps.map fun g => (g.1, g.2.2)))

def blockCutGrps : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  toListG blockCutGrpTrie 5 0 1

private theorem pTabAG_wf : WellFormedG 6 pTabAG := by
  unfold pTabAG; exact buildFilterMapGrp_wf _ _ _ _ _ _
private theorem pTabBG_wf : WellFormedG 6 pTabBG := by
  unfold pTabBG; exact buildFilterMapGrp_wf _ _ _ _ _ _
private theorem pTabCG_wf : WellFormedG 7 pTabCG := by
  unfold pTabCG; exact buildFilterMapGrp_wf _ _ _ _ _ _
private theorem pTabABG_wf : WellFormedG 6 pTabABG := by
  unfold pTabABG; exact joinGrpTrie_wf _ _ _ _ _
theorem pCutGrpTrie_wf : WellFormedG 5 pCutGrpTrie := by
  unfold pCutGrpTrie; exact joinGrpTrie_wf _ _ _ _ _
theorem cCutGrpTrie_wf : WellFormedG 5 cCutGrpTrie := by
  unfold cCutGrpTrie; exact buildFilterMapGrp_wf _ _ _ _ _ _

private theorem pTabAG_sound (S : Finset (Fin 27))
    (ha4 : crossEdgesCount pEdgesA (pVertMask S) ≤ 4) :
    CapsCovers (lookupG 6 (grpKeyAMask (pVertMask S)) pTabAG)
      (min 3 (pVertsA.countP fun v => (pVertMask S).testBit v))
      (min 3 (pVertsA.countP fun v => !(pVertMask S).testBit v))
      (crossEdgesCount pEdgesA (pVertMask S)) := by
  let m := pVertMask S
  let k := extractBits pVertsA m
  have hlt : k < 256 := by simpa [k, pVertsA] using extractBits_lt pVertsA m
  have hmem : k ∈ List.range 256 := List.mem_range.mpr hlt
  have hlen : pVertsA.length ≤ 10 := by simp [pVertsA]
  have hce : crossIdxFast pIdxEdgesA k = crossEdgesCount pEdgesA m :=
    extractBits_cross_eq pVertsA pIdxEdgesA pEdgesA m hlen pIdxEdges_ok.1.2 pIdxEdges_ok.1.1
  have hcnt := extractBits_popCnt_eq pVertsA m hlen
  rw [show pVertsA.length = 8 by decide] at hcnt
  have hb (i : Nat) (hi : i < pVertsA.length) :
      (k / pow2Fast i) % 2 = bitsBit (m.testBit (pVertsA.getD i 0)) := by
    rw [← bitsBit_testBit_lt1024 k i (hlt.trans (by omega)) (hi.trans (by simp [pVertsA])),
      testBit_extractBits pVertsA m i hi]
  have hkeq : grpKeyAFast k = grpKeyAMask m := by
    dsimp only [grpKeyAFast, grpKeyAMask]
    rw [hb 1 (by decide), hb 3 (by decide), hb 5 (by decide), hb 0 (by decide), hb 7 (by decide)]
    rfl
  have hcov := buildFilterMapGrp_sound 6 (List.range 256) grpKeyAFast
    (fun x => min 3 (popCntFast 8 x)) (fun x => min 3 (8 - popCntFast 8 x))
    (crossIdxFast pIdxEdgesA) k hmem (hce ▸ ha4)
    (cS := min 3 (pVertsA.countP fun v => m.testBit v))
    (cC := min 3 (pVertsA.countP fun v => !m.testBit v))
    (by rw [hcnt.1]) (by rw [hcnt.2])
  rw [hkeq, hce] at hcov
  unfold pTabAG; exact hcov

private theorem pTabBG_sound (S : Finset (Fin 27))
    (hb4 : crossEdgesCount pEdgesB (pVertMask S) ≤ 4) :
    CapsCovers (lookupG 6 (grpKeyBMask (pVertMask S)) pTabBG)
      (min 3 (pVertsB.countP fun v => (pVertMask S).testBit v))
      (min 3 (pVertsB.countP fun v => !(pVertMask S).testBit v))
      (crossEdgesCount pEdgesB (pVertMask S)) := by
  let m := pVertMask S
  let k := extractBits pVertsB m
  have hlt : k < 1024 := by simpa [k, pVertsB] using extractBits_lt pVertsB m
  have hmem : k ∈ List.range 1024 := List.mem_range.mpr hlt
  have hlen : pVertsB.length ≤ 10 := by simp [pVertsB]
  have hce : crossIdxFast pIdxEdgesB k = crossEdgesCount pEdgesB m :=
    extractBits_cross_eq pVertsB pIdxEdgesB pEdgesB m hlen pIdxEdges_ok.2.1.2 pIdxEdges_ok.2.1.1
  have hcnt := extractBits_popCnt_eq pVertsB m hlen
  rw [show pVertsB.length = 10 by decide] at hcnt
  have hb (i : Nat) (hi : i < pVertsB.length) :
      (k / pow2Fast i) % 2 = bitsBit (m.testBit (pVertsB.getD i 0)) := by
    rw [← bitsBit_testBit_lt1024 k i hlt (by have : pVertsB.length = 10 := rfl; omega),
      testBit_extractBits pVertsB m i hi]
  have hkeq : grpKeyBFast k = grpKeyBMask m := by
    dsimp only [grpKeyBFast, grpKeyBMask]
    rw [hb 2 (by decide), hb 3 (by decide), hb 0 (by decide), hb 1 (by decide), hb 7 (by decide)]
    rfl
  have hcov := buildFilterMapGrp_sound 6 (List.range 1024) grpKeyBFast
    (fun x => min 3 (popCntFast 10 x)) (fun x => min 3 (10 - popCntFast 10 x))
    (crossIdxFast pIdxEdgesB) k hmem (hce ▸ hb4)
    (cS := min 3 (pVertsB.countP fun v => m.testBit v))
    (cC := min 3 (pVertsB.countP fun v => !m.testBit v))
    (by rw [hcnt.1]) (by rw [hcnt.2])
  rw [hkeq, hce] at hcov
  unfold pTabBG; exact hcov

private theorem pTabCG_sound (S : Finset (Fin 27))
    (hc4 : crossEdgesCount pEdgesC (pVertMask S) ≤ 4) :
    CapsCovers (lookupG 7 (grpKeyCMask (pVertMask S)) pTabCG)
      (min 3 (pVertsC.countP fun v => (pVertMask S).testBit v))
      (min 3 (pVertsC.countP fun v => !(pVertMask S).testBit v))
      (crossEdgesCount pEdgesC (pVertMask S)) := by
  let m := pVertMask S
  let k := extractBits pVertsC m
  have hlt : k < 512 := by simpa [k, pVertsC] using extractBits_lt pVertsC m
  have hmem : k ∈ List.range 512 := List.mem_range.mpr hlt
  have hlen : pVertsC.length ≤ 10 := by simp [pVertsC]
  have hce : crossIdxFast pIdxEdgesC k = crossEdgesCount pEdgesC m :=
    extractBits_cross_eq pVertsC pIdxEdgesC pEdgesC m hlen pIdxEdges_ok.2.2.2 pIdxEdges_ok.2.2.1
  have hcnt := extractBits_popCnt_eq pVertsC m hlen
  rw [show pVertsC.length = 9 by decide] at hcnt
  have hb (i : Nat) (hi : i < pVertsC.length) :
      (k / pow2Fast i) % 2 = bitsBit (m.testBit (pVertsC.getD i 0)) := by
    rw [← bitsBit_testBit_lt1024 k i (hlt.trans (by omega)) (by have : pVertsC.length = 9 := rfl; omega),
      testBit_extractBits pVertsC m i hi]
  have hkeq : grpKeyCFast k = grpKeyCMask m := by
    dsimp only [grpKeyCFast, grpKeyCMask]
    rw [hb 3 (by decide), hb 6 (by decide), hb 7 (by decide), hb 1 (by decide), hb 0 (by decide),
      hb 5 (by decide)]
    rfl
  have hcov := buildFilterMapGrp_sound 7 (List.range 512) grpKeyCFast
    (fun x => min 3 (popCntFast 9 x)) (fun x => min 3 (9 - popCntFast 9 x))
    (crossIdxFast pIdxEdgesC) k hmem (hce ▸ hc4)
    (cS := min 3 (pVertsC.countP fun v => m.testBit v))
    (cC := min 3 (pVertsC.countP fun v => !m.testBit v))
    (by rw [hcnt.1]) (by rw [hcnt.2])
  rw [hkeq, hce] at hcov
  unfold pTabCG; exact hcov

theorem pCutGrpTrie_sound (S : Finset (Fin 27))
    (h4 : (SimpleGraph.edgeBoundary pGraph S).card ≤ 4) :
    CapsCovers (lookupG 5 (pTermMask S) pCutGrpTrie)
      (min 3 S.card) (min 3 (univ \ S).card)
      (SimpleGraph.edgeBoundary pGraph S).card := by
  rw [pBoundary_eq_crossEdges] at h4 ⊢
  set m := pVertMask S
  have hsp := pCross_split m
  have ha4 : crossEdgesCount pEdgesA m ≤ 4 := by omega
  have hb4 : crossEdgesCount pEdgesB m ≤ 4 := by omega
  have hc4 : crossEdgesCount pEdgesC m ≤ 4 := by omega
  have b1 : ∀ b, bitsBit b ≤ 1 := fun b => by unfold bitsBit; split_ifs <;> omega
  have hkA_lt : grpKeyAMask m < 2 ^ 6 := by
    unfold grpKeyAMask; dsimp only
    have := b1 (m.testBit 7); have := b1 (m.testBit 11); have := b1 (m.testBit 14)
    have := b1 (m.testBit 0); have := b1 (m.testBit 16); omega
  have hkB_lt : grpKeyBMask m < 2 ^ 6 := by
    unfold grpKeyBMask; dsimp only
    have := b1 (m.testBit 3); have := b1 (m.testBit 4); have := b1 (m.testBit 1)
    have := b1 (m.testBit 2); have := b1 (m.testBit 18); omega
  have hkC_lt : grpKeyCMask m < 2 ^ 7 := by
    unfold grpKeyCMask; dsimp only
    have := b1 (m.testBit 19); have := b1 (m.testBit 24); have := b1 (m.testBit 25)
    have := b1 (m.testBit 10); have := b1 (m.testBit 9); have := b1 (m.testBit 23); omega
  obtain ⟨gA, hgA_mem, hgA_k, _, hgA_cov⟩ :=
    capsCovers_mem_toListG 6 pTabAG pTabAG_wf _ _ _ _ hkA_lt ha4 (pTabAG_sound S ha4)
  obtain ⟨gB, hgB_mem, hgB_k, _, hgB_cov⟩ :=
    capsCovers_mem_toListG 6 pTabBG pTabBG_wf _ _ _ _ hkB_lt hb4 (pTabBG_sound S hb4)
  obtain ⟨gC, hgC_mem, hgC_k, _, hgC_cov⟩ :=
    capsCovers_mem_toListG 7 pTabCG pTabCG_wf _ _ _ _ hkC_lt hc4 (pTabCG_sound S hc4)
  have hAdec : gA.1 / 8 = bitsBit (m.testBit 7) + 2 * bitsBit (m.testBit 11) + 4 * bitsBit (m.testBit 14) ∧
      (gA.1 / 2) % 4 = bitsBit (m.testBit 0) + 2 * bitsBit (m.testBit 14) ∧
      gA.1 % 2 = bitsBit (m.testBit 16) := by
    rw [hgA_k]; dsimp only [grpKeyAMask]
    have := b1 (m.testBit 7); have := b1 (m.testBit 11); have := b1 (m.testBit 14)
    have := b1 (m.testBit 0); have := b1 (m.testBit 16); refine ⟨by omega, by omega, by omega⟩
  have hBdec : gB.1 / 8 = bitsBit (m.testBit 3) + 2 * bitsBit (m.testBit 4) + 4 * bitsBit (m.testBit 1) ∧
      (gB.1 / 2) % 4 = bitsBit (m.testBit 1) + 2 * bitsBit (m.testBit 2) ∧
      gB.1 % 2 = bitsBit (m.testBit 18) := by
    rw [hgB_k]; dsimp only [grpKeyBMask]
    have := b1 (m.testBit 3); have := b1 (m.testBit 4); have := b1 (m.testBit 1)
    have := b1 (m.testBit 2); have := b1 (m.testBit 18); refine ⟨by omega, by omega, by omega⟩
  have hCdec : gC.1 / 8 = bitsBit (m.testBit 19) + 2 * bitsBit (m.testBit 24) +
        4 * bitsBit (m.testBit 25) + 8 * bitsBit (m.testBit 10) ∧
      gC.1 % 8 = bitsBit (m.testBit 9) + 2 * bitsBit (m.testBit 23) + 4 * bitsBit (m.testBit 10) := by
    rw [hgC_k]; dsimp only [grpKeyCMask]
    have := b1 (m.testBit 19); have := b1 (m.testBit 24); have := b1 (m.testBit 25)
    have := b1 (m.testBit 10); have := b1 (m.testBit 9); have := b1 (m.testBit 23); refine ⟨by omega, by omega⟩
  have hdxAB : pcXor4 (gA.1 / 8) (gB.1 / 8) = crossEdgesCount pEdgesAB m := by
    have hA8 : gA.1 / 8 < 16 := by
      rw [hAdec.1]; have := b1 (m.testBit 7); have := b1 (m.testBit 11); have := b1 (m.testBit 14); omega
    have hB8 : gB.1 / 8 < 16 := by
      rw [hBdec.1]; have := b1 (m.testBit 3); have := b1 (m.testBit 4); have := b1 (m.testBit 1); omega
    rw [pcXor4_eq _ _ hA8 hB8, hAdec.1, hBdec.1, pEdgesAB_cross_eq]
  have hAB4 : crossEdgesCount pEdgesA m + crossEdgesCount pEdgesB m + pcXor4 (gA.1 / 8) (gB.1 / 8) ≤ 4 := by
    omega
  have hAB_cov : CapsCovers (lookupG 6 ((((gA.1 / 2) % 4 + 4 * ((gB.1 / 2) % 4)) * 2 + gA.1 % 2) * 2 + gB.1 % 2) pTabABG)
      (min 3 (min 3 (pVertsA.countP fun v => m.testBit v) + min 3 (pVertsB.countP fun v => m.testBit v)))
      (min 3 (min 3 (pVertsA.countP fun v => !m.testBit v) + min 3 (pVertsB.countP fun v => !m.testBit v)))
      (crossEdgesCount pEdgesA m + crossEdgesCount pEdgesB m + pcXor4 (gA.1 / 8) (gB.1 / 8)) := by
    unfold pTabABG
    exact joinGrpTrie_sound 6 (toListG pTabAG 6 0 1) (toListG pTabBG 6 0 1)
      (fun kA kB => pcXor4 (kA / 8) (kB / 8))
      (fun kA kB => (((kA / 2) % 4 + 4 * ((kB / 2) % 4)) * 2 + kA % 2) * 2 + kB % 2)
      gA gB hgA_mem hgB_mem hgA_cov hgB_cov hAB4
  let keyAB := (((gA.1 / 2) % 4 + 4 * ((gB.1 / 2) % 4)) * 2 + gA.1 % 2) * 2 + gB.1 % 2
  have hkeyAB_lt : keyAB < 2 ^ 6 := by
    dsimp only [keyAB]
    rw [hAdec.2.1, hAdec.2.2, hBdec.2.1, hBdec.2.2]
    have := b1 (m.testBit 0); have := b1 (m.testBit 14); have := b1 (m.testBit 1)
    have := b1 (m.testBit 2); have := b1 (m.testBit 16); have := b1 (m.testBit 18); omega
  obtain ⟨gAB, hgAB_mem, hgAB_k, _, hgAB_cov⟩ :=
    capsCovers_mem_toListG 6 pTabABG pTabABG_wf keyAB _ _ _ hkeyAB_lt hAB4 hAB_cov
  have hABdec : gAB.1 / 4 = (bitsBit (m.testBit 0) + 2 * bitsBit (m.testBit 14)) +
        4 * (bitsBit (m.testBit 1) + 2 * bitsBit (m.testBit 2)) ∧
      (gAB.1 / 2) % 2 = bitsBit (m.testBit 16) ∧
      gAB.1 % 2 = bitsBit (m.testBit 18) := by
    rw [hgAB_k]; dsimp only [keyAB]
    rw [hAdec.2.1, hAdec.2.2, hBdec.2.1, hBdec.2.2]
    have := b1 (m.testBit 0); have := b1 (m.testBit 14); have := b1 (m.testBit 1)
    have := b1 (m.testBit 2); have := b1 (m.testBit 16); have := b1 (m.testBit 18)
    refine ⟨by omega, by omega, by omega⟩
  have hdxABC : pcXor4 (gAB.1 / 4) (gC.1 / 8) = crossEdgesCount pEdgesABC m := by
    have hAB4lt : gAB.1 / 4 < 16 := by
      rw [hABdec.1]; have := b1 (m.testBit 0); have := b1 (m.testBit 14)
      have := b1 (m.testBit 1); have := b1 (m.testBit 2); omega
    have hC8lt : gC.1 / 8 < 16 := by
      rw [hCdec.1]; have := b1 (m.testBit 19); have := b1 (m.testBit 24)
      have := b1 (m.testBit 25); have := b1 (m.testBit 10); omega
    rw [pcXor4_eq _ _ hAB4lt hC8lt, hABdec.1, hCdec.1, pEdgesABC_cross_eq]
  have hAll4 : (crossEdgesCount pEdgesA m + crossEdgesCount pEdgesB m + pcXor4 (gA.1 / 8) (gB.1 / 8)) +
      crossEdgesCount pEdgesC m + pcXor4 (gAB.1 / 4) (gC.1 / 8) ≤ 4 := by
    omega
  have hfin : CapsCovers (lookupG 5 ((gC.1 % 8 % 4) + 4 * (gAB.1 % 2) + (gC.1 % 8 / 4) * 8 + 16 * ((gAB.1 / 2) % 2)) pCutGrpTrie)
      (min 3 (min 3 (min 3 (pVertsA.countP fun v => m.testBit v) +
        min 3 (pVertsB.countP fun v => m.testBit v)) +
        min 3 (pVertsC.countP fun v => m.testBit v)))
      (min 3 (min 3 (min 3 (pVertsA.countP fun v => !m.testBit v) +
        min 3 (pVertsB.countP fun v => !m.testBit v)) +
        min 3 (pVertsC.countP fun v => !m.testBit v)))
      ((crossEdgesCount pEdgesA m + crossEdgesCount pEdgesB m + pcXor4 (gA.1 / 8) (gB.1 / 8)) +
        crossEdgesCount pEdgesC m + pcXor4 (gAB.1 / 4) (gC.1 / 8)) := by
    unfold pCutGrpTrie
    exact joinGrpTrie_sound 5 (toListG pTabABG 6 0 1) (toListG pTabCG 7 0 1)
      (fun kAB kC => pcXor4 (kAB / 4) (kC / 8))
      (fun kAB kC => (kC % 8 % 4) + 4 * (kAB % 2) + (kC % 8 / 4) * 8 + 16 * ((kAB / 2) % 2))
      gAB gC hgAB_mem hgC_mem hgAB_cov hgC_cov hAll4
  have ht5_eq : (gC.1 % 8 % 4) + 4 * (gAB.1 % 2) + (gC.1 % 8 / 4) * 8 + 16 * ((gAB.1 / 2) % 2) =
      pTermMask S := by
    rw [hCdec.2, hABdec.2.1, hABdec.2.2]
    dsimp only [m]
    rw [show (9 : Nat) = (9 : Fin 27).val from rfl,
      show (23 : Nat) = (23 : Fin 27).val from rfl,
      show (10 : Nat) = (10 : Fin 27).val from rfl,
      show (16 : Nat) = (16 : Fin 27).val from rfl,
      show (18 : Nat) = (18 : Fin 27).val from rfl]
    simp only [testBit_pVertMask]
    unfold pTermMask
    have := b1 (decide ((9 : Fin 27) ∈ S)); have := b1 (decide ((23 : Fin 27) ∈ S))
    have := b1 (decide ((10 : Fin 27) ∈ S)); have := b1 (decide ((16 : Fin 27) ∈ S))
    have := b1 (decide ((18 : Fin 27) ∈ S))
    omega
  have hcnt := range27_countP_pVertMask S
  have hcntS : (pVertsA.countP fun v => m.testBit v) +
      (pVertsB.countP fun v => m.testBit v) +
      (pVertsC.countP fun v => m.testBit v) = S.card := by
    have hp := pVerts_disj.countP_eq (fun v => m.testBit v)
    simp only [List.countP_append] at hp; rw [hp]; exact hcnt.1
  have hcntC : (pVertsA.countP fun v => !m.testBit v) +
      (pVertsB.countP fun v => !m.testBit v) +
      (pVertsC.countP fun v => !m.testBit v) = (univ \ S).card := by
    have hp := pVerts_disj.countP_eq (fun v => !m.testBit v)
    simp only [List.countP_append] at hp; rw [hp]; exact hcnt.2
  have hminS : min 3 (min 3 (min 3 (pVertsA.countP fun v => m.testBit v) +
      min 3 (pVertsB.countP fun v => m.testBit v)) +
      min 3 (pVertsC.countP fun v => m.testBit v)) = min 3 S.card := by omega
  have hminC : min 3 (min 3 (min 3 (pVertsA.countP fun v => !m.testBit v) +
      min 3 (pVertsB.countP fun v => !m.testBit v)) +
      min 3 (pVertsC.countP fun v => !m.testBit v)) = min 3 (univ \ S).card := by omega
  have hcost_eq : (crossEdgesCount pEdgesA m + crossEdgesCount pEdgesB m + pcXor4 (gA.1 / 8) (gB.1 / 8)) +
      crossEdgesCount pEdgesC m + pcXor4 (gAB.1 / 4) (gC.1 / 8) = crossEdgesCount pActiveEdges m := by
    omega
  rw [ht5_eq, hminS, hminC, hcost_eq] at hfin
  exact hfin

theorem cCutGrpTrie_sound (S : Finset (Fin 5))
    (h4 : (SimpleGraph.edgeBoundary cGraph S).card ≤ 4) :
    CapsCovers (lookupG 5 (cTermMask S) cCutGrpTrie)
      (min 3 S.card) (min 3 (univ \ S).card)
      (SimpleGraph.edgeBoundary cGraph S).card := by
  rw [cBoundary_eq_crossEdges] at h4 ⊢
  let m := cVertMask S
  have hm_lt : m < 32 := cVertMask_lt S
  have hmem : m ∈ List.range 32 := List.mem_range.mpr hm_lt
  have hm_1024 : m < 1024 := hm_lt.trans (by omega)
  have hb (i : Nat) (hi : i < 5) : (m / pow2Fast i) % 2 = bitsBit (m.testBit i) :=
    (bitsBit_testBit_lt1024 m i hm_1024 (hi.trans (by omega))).symm
  have hpop : popCntFast 5 m = (List.range 5).countP (fun v => m.testBit v) := by
    unfold popCntFast
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 1; apply List.filter_congr; intro i hi
    exact (testBit_eq_beq_lt1024 m i hm_1024 ((List.mem_range.mp hi).trans (by omega))).symm
  have hpopC : 5 - popCntFast 5 m = (List.range 5).countP (fun v => !m.testBit v) := by
    rw [hpop, list_countP_not_eq, List.length_range]
  have hce : crossIdxFast cPentagonEdges m = crossEdgesCount cPentagonEdges m := by
    unfold crossIdxFast crossEdgesCount
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 1; apply List.filter_congr; intro e he
    have he5 : e.1 < 5 ∧ e.2 < 5 := by
      have : ∀ x ∈ cPentagonEdges, x.1 < 5 ∧ x.2 < 5 := by decide +kernel
      exact this e he
    simp only [← testBit_eq_beq_lt1024 m _ hm_1024 (he5.1.trans (by omega)),
      ← testBit_eq_beq_lt1024 m _ hm_1024 (he5.2.trans (by omega))]
  have hcnt := range5_countP_cVertMask S
  have ht5 : (m / pow2Fast 0) % 2 + 2 * ((m / pow2Fast 1) % 2) +
      4 * ((m / pow2Fast 2) % 2) + 8 * ((m / pow2Fast 4) % 2) +
      16 * ((m / pow2Fast 3) % 2) = cTermMask S := by
    rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega)]
    have e0 : m.testBit 0 = decide ((0 : Fin 5) ∈ S) := testBit_cVertMask S 0
    have e1 : m.testBit 1 = decide ((1 : Fin 5) ∈ S) := testBit_cVertMask S 1
    have e2 : m.testBit 2 = decide ((2 : Fin 5) ∈ S) := testBit_cVertMask S 2
    have e3 : m.testBit 3 = decide ((3 : Fin 5) ∈ S) := testBit_cVertMask S 3
    have e4 : m.testBit 4 = decide ((4 : Fin 5) ∈ S) := testBit_cVertMask S 4
    unfold cTermMask
    rw [e0, e1, e2, e3, e4]
  have hcov := buildFilterMapGrp_sound 5 (List.range 32)
    (fun x => let b := fun i => (x / pow2Fast i) % 2
      b 0 + 2 * b 1 + 4 * b 2 + 8 * b 4 + 16 * b 3)
    (fun x => min 3 (popCntFast 5 x)) (fun x => min 3 (5 - popCntFast 5 x))
    (crossIdxFast cPentagonEdges) m hmem (hce ▸ h4)
    (cS := min 3 S.card) (cC := min 3 (univ \ S).card)
    (by rw [hpop, hcnt.1]) (by rw [hpopC, hcnt.2])
  dsimp only at hcov
  rw [ht5, hce] at hcov
  unfold cCutGrpTrie
  exact hcov

def pairedStepItems (t1 t2 : List (Nat × Nat × List (Nat × Nat × Nat))) :
    List (Nat × List (Nat × Nat × Nat)) :=
  let b0 := t2.filter fun g => decide (g.2.1 = 0)
  let b1 := t2.filter fun g => decide (g.2.1 ≤ 1)
  let b2 := t2.filter fun g => decide (g.2.1 ≤ 2)
  let b3 := t2.filter fun g => decide (g.2.1 ≤ 3)
  let b4 := t2.filter fun g => decide (g.2.1 ≤ 4)
  t1.flatMap fun g1 =>
    (bucketByCost4 b0 b1 b2 b3 b4 g1.2.1).filterMap fun g2 =>
      let diag := if (g1.1 / 16) % 2 == (g2.1 / 16) % 2 then 0 else 1
      if g1.2.1 + g2.2.1 + diag ≤ 4 then
        let res := mergeCaps diag g1.2.2 g2.2.2
        if res.1 ≤ 4 then
          let l4 := (g1.1 % 4) + (g2.1 % 4) * 4
          let r4 := ((g1.1 / 4) % 4) + ((g2.1 / 4) % 4) * 4
          some (l4 * 16 + r4, res.2)
        else none
      else none

@[irreducible] def pairedStepG : GrpTrie :=
  let bG := blockCutGrps
  buildGrpTrie 8 (pairedStepItems bG bG)

def bucketLT3 {α : Type} (b0 b1 b2 : List α) : Nat → List α
  | 0 => b2
  | 1 => b1
  | 2 => b0
  | _ => []

inductive BucketTrie (α : Type)
  | empty
  | leaf (xs : List α)
  | node (l r : BucketTrie α)

def btGet {α : Type} : Nat → Nat → BucketTrie α → List α
  | _, _, .empty => []
  | 0, _, .leaf xs => xs
  | 0, _, .node _ _ => []
  | _ + 1, _, .leaf _ => []
  | d + 1, k, .node l r =>
    if k % 2 == 0 then btGet d (k / 2) l else btGet d (k / 2) r

def splitBucketParityAux {α : Type} (l r : List (Nat × α)) :
    List (Nat × α) → List (Nat × α) × List (Nat × α)
  | [] => (l, r)
  | (k, x) :: rest =>
    if k % 2 == 0 then splitBucketParityAux ((k / 2, x) :: l) r rest
    else splitBucketParityAux l ((k / 2, x) :: r) rest

def buildBucketTrie {α : Type} : Nat → List (Nat × α) → BucketTrie α
  | _, [] => .empty
  | 0, xs => .leaf (xs.map Prod.snd)
  | d + 1, xs =>
    let lr := splitBucketParityAux [] [] xs
    .node (buildBucketTrie d lr.1) (buildBucketTrie d lr.2)

def btOfListL4G (xs : List (Nat × Nat × List (Nat × Nat × Nat))) :
    BucketTrie (Nat × Nat × List (Nat × Nat × Nat)) :=
  buildBucketTrie 4 (xs.map fun g => (g.1 / 16, g))

def btOfListLRG (xs : List (Nat × Nat × List (Nat × Nat × Nat))) :
    BucketTrie (Nat × Nat × List (Nat × Nat × Nat)) :=
  buildBucketTrie 8 (xs.map fun g => (g.1, g))

def btOfListR4G (xs : List (Nat × Nat × List (Nat × Nat × Nat))) :
    BucketTrie (Nat × Nat × List (Nat × Nat × Nat)) :=
  buildBucketTrie 4 (xs.map fun g => (g.1 % 16, g))

def composeItems2 (lA lB : List (Nat × Nat × List (Nat × Nat × Nat))) :
    List (Nat × List (Nat × Nat × Nat)) :=
  let a2 := lA.filter fun g => decide (g.2.1 ≤ 2)
  let b0 := lB.filter fun g => decide (g.2.1 = 0)
  let b1 := lB.filter fun g => decide (g.2.1 ≤ 1)
  let b2 := lB.filter fun g => decide (g.2.1 ≤ 2)
  a2.flatMap fun gA =>
    let l4A := gA.1 / 16
    let r4A := gA.1 % 16
    (bucketLT3 b0 b1 b2 gA.2.1).filterMap fun gB =>
      let l4B := gB.1 / 16
      let r4B := gB.1 % 16
      let dx := pcXor4 r4A l4B
      if gA.2.1 + gB.2.1 + dx ≤ 2 then
        let res := mergeCaps dx gA.2.2 gB.2.2
        if res.1 ≤ 2 then some (l4A * 16 + r4B, res.2) else none
      else none

def composeGrps2 (lA lB : List (Nat × Nat × List (Nat × Nat × Nat))) : GrpTrie :=
  buildGrpTrie 8 (composeItems2 lA lB)

@[irreducible] def step2G2 : GrpTrie :=
  let lp := toListG pairedStepG 8 0 1
  composeGrps2 lp lp

def checkCapsPair (extra : Nat) (csA csB : List (Nat × Nat × Nat)) : Bool :=
  csA.all fun x =>
    csB.all fun y =>
      if x.1 + y.1 ≥ 3 && x.2.1 + y.2.1 ≥ 3 then
        decide (5 ≤ x.2.2 + y.2.2 + extra)
      else true

def checkBucketG (mA extra : Nat) (csA : List (Nat × Nat × Nat))
    (bt : BucketTrie (Nat × Nat × List (Nat × Nat × Nat))) (lr : Nat) : Bool :=
  (btGet 8 lr bt).all fun gB =>
    if 5 ≤ mA + gB.2.1 + extra then true
    else checkCapsPair extra csA gB.2.2

def checkClosedPairGrps (lA lB : List (Nat × Nat × List (Nat × Nat × Nat))) : Bool :=
  let b0 := lB.filter fun g => decide (g.2.1 = 0)
  let b1 := lB.filter fun g => decide (g.2.1 ≤ 1)
  let b2 := lB.filter fun g => decide (g.2.1 ≤ 2)
  let t0 := btOfListLRG b0
  let t1 := btOfListLRG (b1.filter fun g => decide (g.2.1 = 1))
  let t2 := btOfListLRG (b2.filter fun g => decide (g.2.1 = 2))
  let t3 := btOfListLRG (lB.filter fun g => decide (g.2.1 = 3))
  let t4 := btOfListLRG (lB.filter fun g => decide (g.2.1 = 4))
  lA.all fun gA =>
    let l4A := gA.1 / 16
    let r4A := gA.1 % 16
    let ltOk := (bucketLT3 b0 b1 b2 gA.2.1).all fun gB =>
      let l4B := gB.1 / 16
      let r4B := gB.1 % 16
      let extra := pcXor4 r4A l4B + pcXor4 (twist4Fast r4B) l4A
      if 5 ≤ gA.2.1 + gB.2.1 + extra then true
      else checkCapsPair extra gA.2.2 gB.2.2
    let twL := twist4Fast l4A
    -- tb3 corrected: budget-3 partner bucket t_{3-c} (was shifted)
    let tb3 := bucketByCost4 t0 t1 t2 t3 t4 (gA.2.1 + 1)
    let tb4 := bucketByCost4 t0 t1 t2 t3 t4 gA.2.1
    let eq0Ok :=
      checkBucketG gA.2.1 0 gA.2.2 tb3 (r4A * 16 + twL) &&
      checkBucketG gA.2.1 0 gA.2.2 tb4 (r4A * 16 + twL)
    let eq1Ok := if gA.2.1 ≤ 3 then
      (List.finRange 4).all fun j =>
        checkBucketG gA.2.1 1 gA.2.2 tb3 (r4A * 16 + twist4Fast (flipBit4 l4A j)) &&
        checkBucketG gA.2.1 1 gA.2.2 tb3 ((flipBit4 r4A j) * 16 + twL)
      else true
    ltOk && eq0Ok && eq1Ok

def checkCapsTriple (extra : Nat) (csC csA csB : List (Nat × Nat × Nat)) : Bool :=
  csC.all fun z =>
    csA.all fun x =>
      if 5 ≤ z.2.2 + x.2.2 + extra then true
      else csB.all fun y =>
        if z.1 + x.1 + y.1 ≥ 3 && z.2.1 + x.2.1 + y.2.1 ≥ 3 then
          decide (5 ≤ z.2.2 + x.2.2 + y.2.2 + extra)
        else true

def checkTripleBuckets (mC deltaEdge : Nat) (csC : List (Nat × Nat × Nat))
    (as_ bs : List (Nat × Nat × List (Nat × Nat × Nat))) : Bool :=
  as_.all fun gA =>
    if 5 ≤ mC + gA.2.1 + deltaEdge then true
    else bs.all fun gB =>
      let dAB := pcXor4 (gA.1 % 16) (gB.1 / 16)
      if 5 ≤ mC + gA.2.1 + gB.2.1 + dAB + deltaEdge then true
      else checkCapsTriple (dAB + deltaEdge) csC gA.2.2 gB.2.2

def checkTripleRing (twCA : Bool) (lSmall lAB : List (Nat × Nat × List (Nat × Nat × Nat))) : Bool :=
  let btLA := btOfListL4G lAB
  let btRB := btOfListR4G lAB
  (lSmall.filter fun g => decide (g.2.1 ≤ 1)).all fun gC =>
    let lC := gC.1 / 16
    let rC := gC.1 % 16
    let wantLA := if twCA then twist4Fast rC else rC
    let wantRB := if twCA then lC else twist4Fast lC
    let bs0 := btGet 4 wantRB btRB
    let as0 := btGet 4 wantLA btLA
    checkTripleBuckets gC.2.1 0 gC.2.2 as0 bs0 &&
    (if gC.2.1 = 0 then
      (List.finRange 4).all fun j =>
        checkTripleBuckets 0 1 gC.2.2 (btGet 4 (flipBit4 wantLA j) btLA) bs0 &&
        checkTripleBuckets 0 1 gC.2.2 as0 (btGet 4 (flipBit4 wantRB j) btRB)
    else true)


private theorem mem_splitBucketParityAux_acc {α : Type} (l r rest : List (Nat × α))
    (q : Nat) (x : α) :
    ((q, x) ∈ l → (q, x) ∈ (splitBucketParityAux l r rest).1) ∧
    ((q, x) ∈ r → (q, x) ∈ (splitBucketParityAux l r rest).2) := by
  induction rest generalizing l r with
  | nil => exact ⟨fun h => h, fun h => h⟩
  | cons hd tl ih =>
    rcases hd with ⟨k0, x0⟩
    by_cases hb0 : (k0 % 2 == 0) = true
    · simp only [splitBucketParityAux, hb0, ↓reduceIte]
      have hrec := ih ((k0 / 2, x0) :: l) r
      exact ⟨fun hl => hrec.1 (List.mem_cons_of_mem _ hl), hrec.2⟩
    · have hb0' : (k0 % 2 == 0) = false := by revert hb0; cases (k0 % 2 == 0) <;> simp
      simp only [splitBucketParityAux, hb0', Bool.false_eq_true, ↓reduceIte]
      have hrec := ih l ((k0 / 2, x0) :: r)
      exact ⟨hrec.1, fun hr => hrec.2 (List.mem_cons_of_mem _ hr)⟩

private theorem mem_splitBucketParityAux {α : Type} (l r rest : List (Nat × α))
    (k : Nat) (x : α) :
    ((k, x) ∈ rest →
      ((k % 2 == 0) = true → (k / 2, x) ∈ (splitBucketParityAux l r rest).1) ∧
      ((k % 2 == 0) = false → (k / 2, x) ∈ (splitBucketParityAux l r rest).2)) ∧
    ((k, x) ∈ l → (k, x) ∈ (splitBucketParityAux l r rest).1) ∧
    ((k, x) ∈ r → (k, x) ∈ (splitBucketParityAux l r rest).2) := by
  refine ⟨?_, mem_splitBucketParityAux_acc l r rest k x⟩
  induction rest generalizing l r with
  | nil => intro h; cases h
  | cons hd tl ih =>
    rcases hd with ⟨k0, x0⟩
    by_cases hb0 : (k0 % 2 == 0) = true
    · simp only [splitBucketParityAux, hb0, ↓reduceIte]
      intro hmem
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq
        exact ⟨fun _ => (mem_splitBucketParityAux_acc ((k / 2, x) :: l) r tl (k / 2) x).1 List.mem_cons_self,
          fun hf => absurd hb0 (by simp [hf])⟩
      · exact ih ((k0 / 2, x0) :: l) r htl
    · have hb0' : (k0 % 2 == 0) = false := by revert hb0; cases (k0 % 2 == 0) <;> simp
      simp only [splitBucketParityAux, hb0', Bool.false_eq_true, ↓reduceIte]
      intro hmem
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq
        exact ⟨fun ht => absurd ht hb0,
          fun _ => (mem_splitBucketParityAux_acc l ((k / 2, x) :: r) tl (k / 2) x).2 List.mem_cons_self⟩
      · exact ih l ((k0 / 2, x0) :: r) htl

private theorem mem_btGet_buildBucketTrie {α : Type} (d k : Nat) (xs : List (Nat × α))
    (x : α) (hx : (k, x) ∈ xs) :
    x ∈ btGet d k (buildBucketTrie d xs) := by
  induction d generalizing k xs with
  | zero =>
    cases xs with
    | nil => cases hx
    | cons hd tl =>
      simp only [buildBucketTrie, btGet, List.mem_map]
      exact ⟨(k, x), hx, rfl⟩
  | succ d ih =>
    cases xs with
    | nil => cases hx
    | cons hd tl =>
      unfold buildBucketTrie btGet
      have hsp := (mem_splitBucketParityAux [] [] (hd :: tl) k x).1 hx
      by_cases hb : (k % 2 == 0) = true
      · simp only [hb, ↓reduceIte]
        exact ih (k / 2) _ (hsp.1 hb)
      · have hb' : (k % 2 == 0) = false := by revert hb; cases (k % 2 == 0) <;> simp
        simp only [hb', Bool.false_eq_true, ↓reduceIte]
        exact ih (k / 2) _ (hsp.2 hb')

private theorem mem_btGet_btOfListL4G (xs : List (Nat × Nat × List (Nat × Nat × Nat)))
    (g : Nat × Nat × List (Nat × Nat × Nat)) (hg : g ∈ xs) :
    g ∈ btGet 4 (g.1 / 16) (btOfListL4G xs) :=
  mem_btGet_buildBucketTrie 4 (g.1 / 16) _ g (List.mem_map.mpr ⟨g, hg, rfl⟩)

private theorem mem_btGet_btOfListLRG (xs : List (Nat × Nat × List (Nat × Nat × Nat)))
    (g : Nat × Nat × List (Nat × Nat × Nat)) (hg : g ∈ xs) :
    g ∈ btGet 8 g.1 (btOfListLRG xs) :=
  mem_btGet_buildBucketTrie 8 g.1 _ g (List.mem_map.mpr ⟨g, hg, rfl⟩)

private theorem mem_btGet_btOfListR4G (xs : List (Nat × Nat × List (Nat × Nat × Nat)))
    (g : Nat × Nat × List (Nat × Nat × Nat)) (hg : g ∈ xs) :
    g ∈ btGet 4 (g.1 % 16) (btOfListR4G xs) :=
  mem_btGet_buildBucketTrie 4 (g.1 % 16) _ g (List.mem_map.mpr ⟨g, hg, rfl⟩)

theorem blockCutGrpTrie_wf : WellFormedG 5 blockCutGrpTrie := by
  unfold blockCutGrpTrie; exact wellFormedG_buildGrpTrie 5 _

private theorem blockCutGrps_wf :
    ∀ g ∈ blockCutGrps, g.1 < 32 ∧ g.2.1 ≤ 4 ∧ ValidCaps g.2 :=
  toListG_mem_wf 5 _ blockCutGrpTrie_wf

private theorem blockCutGrps_sound (L : CC5Letter) (S : Finset (Fin (cc5PoleSize L)))
    (h4 : (SimpleGraph.edgeBoundary (cc5PoleGraph L) S).card ≤ 4) :
    let t5 := bitsBit (decide (cc5Left L 0 ∈ S)) +
      2 * bitsBit (decide (cc5Left L 1 ∈ S)) +
      4 * bitsBit (decide (cc5Right L 0 ∈ S)) +
      8 * bitsBit (decide (cc5Right L 1 ∈ S)) +
      16 * bitsBit (decide (cc5Diag L ∈ S))
    ∃ g ∈ blockCutGrps, g.1 = t5 ∧
      CapsCovers g.2 (min 3 S.card) (min 3 (univ \ S).card)
        (SimpleGraph.edgeBoundary (cc5PoleGraph L) S).card := by
  intro t5
  have b1 : ∀ b, bitsBit b ≤ 1 := fun b => by unfold bitsBit; split_ifs <;> omega
  have ht5_lt : t5 < 32 := by
    dsimp only [t5]
    have := b1 (decide (cc5Left L 0 ∈ S)); have := b1 (decide (cc5Left L 1 ∈ S))
    have := b1 (decide (cc5Right L 0 ∈ S)); have := b1 (decide (cc5Right L 1 ∈ S))
    have := b1 (decide (cc5Diag L ∈ S)); omega
  have hcov_trie : CapsCovers (lookupG 5 t5 blockCutGrpTrie)
      (min 3 S.card) (min 3 (univ \ S).card)
      (SimpleGraph.edgeBoundary (cc5PoleGraph L) S).card := by
    cases L
    · have hc := pCutGrpTrie_sound S h4
      obtain ⟨g, hg_mem, hg1, _, ⟨_, p, hp_mem, hpv, hS, hC⟩⟩ :=
        capsCovers_mem_toListG 5 _ pCutGrpTrie_wf t5 _ _ _ ht5_lt h4 hc
      have hitem : (t5, g.2.2) ∈
          (pCutGrps.map fun x => (x.1, x.2.2)) ++ (cCutGrps.map fun x => (x.1, x.2.2)) :=
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨g, hg_mem, by rw [hg1]⟩))
      unfold blockCutGrpTrie
      exact capsCovers_buildGrpTrie_mem 5 t5 _ g.2.2 hitem p hp_mem (hpv.trans h4) hpv hS hC
    · have hc := cCutGrpTrie_sound S h4
      obtain ⟨g, hg_mem, hg1, _, ⟨_, p, hp_mem, hpv, hS, hC⟩⟩ :=
        capsCovers_mem_toListG 5 _ cCutGrpTrie_wf t5 _ _ _ ht5_lt h4 hc
      have hitem : (t5, g.2.2) ∈
          (pCutGrps.map fun x => (x.1, x.2.2)) ++ (cCutGrps.map fun x => (x.1, x.2.2)) :=
        List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨g, hg_mem, by rw [hg1]⟩))
      unfold blockCutGrpTrie
      exact capsCovers_buildGrpTrie_mem 5 t5 _ g.2.2 hitem p hp_mem (hpv.trans h4) hpv hS hC
  obtain ⟨g, hg_mem, hg1, _, hg_cov⟩ :=
    capsCovers_mem_toListG 5 _ blockCutGrpTrie_wf t5 _ _ _ ht5_lt h4 hcov_trie
  exact ⟨g, hg_mem, hg1, hg_cov⟩

private theorem pairedStepG_wf : WellFormedG 8 pairedStepG := by
  unfold pairedStepG; exact wellFormedG_buildGrpTrie 8 _

private theorem pairedStepG_sound (L1 L2 : CC5Letter)
    (S1 : Finset (Fin (cc5PoleSize L1))) (S2 : Finset (Fin (cc5PoleSize L2)))
    (hsum4 : (SimpleGraph.edgeBoundary (cc5PoleGraph L1) S1).card +
      (SimpleGraph.edgeBoundary (cc5PoleGraph L2) S2).card +
      (if decide (cc5Diag L1 ∈ S1) != decide (cc5Diag L2 ∈ S2) then 1 else 0) ≤ 4) :
    let l4 := bitsBit (decide (cc5Left L1 0 ∈ S1)) + 2 * bitsBit (decide (cc5Left L1 1 ∈ S1)) +
      4 * bitsBit (decide (cc5Left L2 0 ∈ S2)) + 8 * bitsBit (decide (cc5Left L2 1 ∈ S2))
    let r4 := bitsBit (decide (cc5Right L1 0 ∈ S1)) + 2 * bitsBit (decide (cc5Right L1 1 ∈ S1)) +
      4 * bitsBit (decide (cc5Right L2 0 ∈ S2)) + 8 * bitsBit (decide (cc5Right L2 1 ∈ S2))
    CapsCovers (lookupG 8 (l4 * 16 + r4) pairedStepG)
      (min 3 (S1.card + S2.card))
      (min 3 ((univ \ S1).card + (univ \ S2).card))
      ((SimpleGraph.edgeBoundary (cc5PoleGraph L1) S1).card +
       (SimpleGraph.edgeBoundary (cc5PoleGraph L2) S2).card +
       (if decide (cc5Diag L1 ∈ S1) != decide (cc5Diag L2 ∈ S2) then 1 else 0)) := by
  let t5_1 := bitsBit (decide (cc5Left L1 0 ∈ S1)) + 2 * bitsBit (decide (cc5Left L1 1 ∈ S1)) +
    4 * bitsBit (decide (cc5Right L1 0 ∈ S1)) + 8 * bitsBit (decide (cc5Right L1 1 ∈ S1)) +
    16 * bitsBit (decide (cc5Diag L1 ∈ S1))
  let t5_2 := bitsBit (decide (cc5Left L2 0 ∈ S2)) + 2 * bitsBit (decide (cc5Left L2 1 ∈ S2)) +
    4 * bitsBit (decide (cc5Right L2 0 ∈ S2)) + 8 * bitsBit (decide (cc5Right L2 1 ∈ S2)) +
    16 * bitsBit (decide (cc5Diag L2 ∈ S2))
  have b1 : ∀ b, bitsBit b ≤ 1 := fun b => by unfold bitsBit; split_ifs <;> omega
  have hL10 := b1 (decide (cc5Left L1 0 ∈ S1))
  have hL11 := b1 (decide (cc5Left L1 1 ∈ S1))
  have hR10 := b1 (decide (cc5Right L1 0 ∈ S1))
  have hR11 := b1 (decide (cc5Right L1 1 ∈ S1))
  have hD1 := b1 (decide (cc5Diag L1 ∈ S1))
  have hL20 := b1 (decide (cc5Left L2 0 ∈ S2))
  have hL21 := b1 (decide (cc5Left L2 1 ∈ S2))
  have hR20 := b1 (decide (cc5Right L2 0 ∈ S2))
  have hR21 := b1 (decide (cc5Right L2 1 ∈ S2))
  have hD2 := b1 (decide (cc5Diag L2 ∈ S2))
  obtain ⟨g1, hg1_mem, hg1_k, hg1_cov⟩ := blockCutGrps_sound L1 S1 (by omega)
  obtain ⟨g2, hg2_mem, hg2_k, hg2_cov⟩ := blockCutGrps_sound L2 S2 (by omega)
  have h16_1 : (g1.1 / 16) % 2 = bitsBit (decide (cc5Diag L1 ∈ S1)) := by
    rw [hg1_k]; omega
  have h16_2 : (g2.1 / 16) % 2 = bitsBit (decide (cc5Diag L2 ∈ S2)) := by
    rw [hg2_k]; omega
  have hdiag : (if (g1.1 / 16) % 2 == (g2.1 / 16) % 2 then 0 else 1) =
      (if decide (cc5Diag L1 ∈ S1) != decide (cc5Diag L2 ∈ S2) then 1 else 0) := by
    rw [h16_1, h16_2]
    cases decide (cc5Diag L1 ∈ S1) <;> cases decide (cc5Diag L2 ∈ S2) <;> decide
  have hl_1 : g1.1 % 4 = bitsBit (decide (cc5Left L1 0 ∈ S1)) + 2 * bitsBit (decide (cc5Left L1 1 ∈ S1)) := by
    rw [hg1_k]; omega
  have hr_1 : (g1.1 / 4) % 4 = bitsBit (decide (cc5Right L1 0 ∈ S1)) + 2 * bitsBit (decide (cc5Right L1 1 ∈ S1)) := by
    rw [hg1_k]; omega
  have hl_2 : g2.1 % 4 = bitsBit (decide (cc5Left L2 0 ∈ S2)) + 2 * bitsBit (decide (cc5Left L2 1 ∈ S2)) := by
    rw [hg2_k]; omega
  have hr_2 : (g2.1 / 4) % 4 = bitsBit (decide (cc5Right L2 0 ∈ S2)) + 2 * bitsBit (decide (cc5Right L2 1 ∈ S2)) := by
    rw [hg2_k]; omega
  let diagCost := if decide (cc5Diag L1 ∈ S1) != decide (cc5Diag L2 ∈ S2) then 1 else 0
  let vTot := (SimpleGraph.edgeBoundary (cc5PoleGraph L1) S1).card +
    (SimpleGraph.edgeBoundary (cc5PoleGraph L2) S2).card + diagCost
  let l4 := bitsBit (decide (cc5Left L1 0 ∈ S1)) + 2 * bitsBit (decide (cc5Left L1 1 ∈ S1)) +
    4 * bitsBit (decide (cc5Left L2 0 ∈ S2)) + 8 * bitsBit (decide (cc5Left L2 1 ∈ S2))
  let r4 := bitsBit (decide (cc5Right L1 0 ∈ S1)) + 2 * bitsBit (decide (cc5Right L1 1 ∈ S1)) +
    4 * bitsBit (decide (cc5Right L2 0 ∈ S2)) + 8 * bitsBit (decide (cc5Right L2 1 ∈ S2))
  have hsum_m : g1.2.1 + g2.2.1 + diagCost ≤ 4 := by
    have := hg1_cov.1; have := hg2_cov.1; omega
  have hm2_pick : g2 ∈ bucketByCost4
      (blockCutGrps.filter fun g => decide (g.2.1 = 0))
      (blockCutGrps.filter fun g => decide (g.2.1 ≤ 1))
      (blockCutGrps.filter fun g => decide (g.2.1 ≤ 2))
      (blockCutGrps.filter fun g => decide (g.2.1 ≤ 3))
      (blockCutGrps.filter fun g => decide (g.2.1 ≤ 4)) g1.2.1 :=
    mem_bucketByCost4_fn (fun q => q.2.1) blockCutGrps _ hg2_mem g1.2.1 (by omega)
  have hmerge := capsCovers_mergeCaps diagCost g1.2.1 g2.2.1 g1.2.2 g2.2.2 hg1_cov hg2_cov hsum4
  have hmins : min 3 (min 3 S1.card + min 3 S2.card) = min 3 (S1.card + S2.card) := by omega
  have hminc : min 3 (min 3 (univ \ S1).card + min 3 (univ \ S2).card) =
      min 3 ((univ \ S1).card + (univ \ S2).card) := by omega
  rw [hmins, hminc] at hmerge
  have hres4 : (mergeCaps diagCost g1.2.2 g2.2.2).1 ≤ 4 := hmerge.1.trans hsum4
  have hmem : (l4 * 16 + r4, (mergeCaps diagCost g1.2.2 g2.2.2).2) ∈
      pairedStepItems blockCutGrps blockCutGrps := by
    refine List.mem_flatMap.mpr ⟨g1, hg1_mem, List.mem_filterMap.mpr ⟨g2, hm2_pick, ?_⟩⟩
    dsimp only
    rw [hdiag]
    have hsumC : g1.2.1 + g2.2.1 + (if (decide (cc5Diag L1 ∈ S1) != decide (cc5Diag L2 ∈ S2)) = true then 1 else 0) ≤ 4 := hsum_m
    have hresC : (mergeCaps (if (decide (cc5Diag L1 ∈ S1) != decide (cc5Diag L2 ∈ S2)) = true then 1 else 0) g1.2.2 g2.2.2).1 ≤ 4 := hres4
    simp only [hsumC, hresC, ↓reduceIte, hl_1, hl_2, hr_1, hr_2, l4, r4]
    exact congrArg some (Prod.ext (by dsimp only; ring) rfl)
  obtain ⟨_, p, hp_mem, hpv, hpS, hpC⟩ := hmerge
  unfold pairedStepG
  exact capsCovers_buildGrpTrie_mem 8 (l4 * 16 + r4) _ _ hmem p hp_mem
    (hpv.trans hsum4) hpv hpS hpC

private theorem composeGrps2_wf (lA lB : List (Nat × Nat × List (Nat × Nat × Nat))) :
    WellFormedG 8 (composeGrps2 lA lB) :=
  wellFormedG_buildGrpTrie 8 _

private theorem step2G2_wf : WellFormedG 8 step2G2 := by
  unfold step2G2; exact composeGrps2_wf _ _

private theorem composeGrps2_mem_sound (lA lB : List (Nat × Nat × List (Nat × Nat × Nat)))
    (gA gB : Nat × Nat × List (Nat × Nat × Nat))
    (hgA : gA ∈ lA) (hgB : gB ∈ lB)
    (l4A r4A cSA cCA l4B r4B cSB cCB : Nat)
    (_hl4A : l4A < 16) (hr4A : r4A < 16) (hl4B : l4B < 16) (hr4B : r4B < 16)
    (hkA : gA.1 = l4A * 16 + r4A) (hkB : gB.1 = l4B * 16 + r4B)
    (vA vB : Nat)
    (hcovA : CapsCovers gA.2 cSA cCA vA) (hcovB : CapsCovers gB.2 cSB cCB vB)
    (h2 : vA + vB + pc4 (r4A ^^^ l4B) ≤ 2) :
    CapsCovers (lookupG 8 (l4A * 16 + r4B) (composeGrps2 lA lB))
      (min 3 (cSA + cSB)) (min 3 (cCA + cCB)) (vA + vB + pc4 (r4A ^^^ l4B)) := by
  have hdecA : gA.1 / 16 = l4A ∧ gA.1 % 16 = r4A := by rw [hkA]; refine ⟨by omega, by omega⟩
  have hdecB : gB.1 / 16 = l4B ∧ gB.1 % 16 = r4B := by rw [hkB]; refine ⟨by omega, by omega⟩
  have hpc : pcXor4 r4A l4B = pc4 (r4A ^^^ l4B) := pcXor4_eq r4A l4B hr4A hl4B
  have hm2 : gA.2.1 + gB.2.1 + pcXor4 r4A l4B ≤ 2 := by
    have := hcovA.1; have := hcovB.1; rw [hpc]; omega
  have hgA2 : gA ∈ lA.filter fun g => decide (g.2.1 ≤ 2) :=
    List.mem_filter.mpr ⟨hgA, decide_eq_true (by have := hcovA.1; omega)⟩
  let b0 := lB.filter fun g => decide (g.2.1 = 0)
  let b1 := lB.filter fun g => decide (g.2.1 ≤ 1)
  let b2 := lB.filter fun g => decide (g.2.1 ≤ 2)
  have hmB_lt : gB ∈ bucketLT3 b0 b1 b2 gA.2.1 := by
    rcases (show gA.2.1 = 0 ∨ gA.2.1 = 1 ∨ gA.2.1 = 2 by have := hcovA.1; omega) with hw0 | hw1 | hw2
    · rw [hw0]; exact List.mem_filter.mpr ⟨hgB, decide_eq_true (by have := hcovB.1; omega)⟩
    · rw [hw1]; exact List.mem_filter.mpr ⟨hgB, decide_eq_true (by have := hcovB.1; omega)⟩
    · rw [hw2]; exact List.mem_filter.mpr ⟨hgB, decide_eq_true (by have := hcovB.1; omega)⟩
  have h4 : vA + vB + pc4 (r4A ^^^ l4B) ≤ 4 := h2.trans (by omega)
  have hpc_le : vA + vB + pcXor4 r4A l4B ≤ 2 := by rw [hpc]; exact h2
  have h4' : vA + vB + pcXor4 r4A l4B ≤ 4 := by rw [hpc]; exact h4
  have hmerge := capsCovers_mergeCaps (pcXor4 r4A l4B) gA.2.1 gB.2.1 gA.2.2 gB.2.2 hcovA hcovB h4'
  have hres2 : (mergeCaps (pcXor4 r4A l4B) gA.2.2 gB.2.2).1 ≤ 2 := hmerge.1.trans hpc_le
  have hmem : (l4A * 16 + r4B, (mergeCaps (pcXor4 r4A l4B) gA.2.2 gB.2.2).2) ∈
      composeItems2 lA lB := by
    refine List.mem_flatMap.mpr ⟨gA, hgA2, List.mem_filterMap.mpr ⟨gB, hmB_lt, ?_⟩⟩
    dsimp only
    rw [hdecA.1, hdecA.2, hdecB.1, hdecB.2]
    simp [hm2, hres2]
  obtain ⟨_, p, hp_mem, hpv, hpS, hpC⟩ := hmerge
  have hpv' : p.2.2 ≤ vA + vB + pc4 (r4A ^^^ l4B) := by rw [← hpc]; exact hpv
  exact capsCovers_buildGrpTrie_mem 8 (l4A * 16 + r4B) _ _ hmem p hp_mem
    (hpv'.trans h4) hpv' hpS hpC

private theorem composeG2_sound (tA tB : GrpTrie) (htA : WellFormedG 8 tA) (htB : WellFormedG 8 tB)
    (lA rA cSA cCA lB rB cSB cCB : Nat)
    (hlA : lA < 16) (hrA : rA < 16) (hlB : lB < 16) (hrB : rB < 16)
    (vA vB : Nat)
    (hA : CapsCovers (lookupG 8 (lA * 16 + rA) tA) cSA cCA vA)
    (hB : CapsCovers (lookupG 8 (lB * 16 + rB) tB) cSB cCB vB)
    (h2 : vA + vB + pc4 (rA ^^^ lB) ≤ 2) :
    CapsCovers (lookupG 8 (lA * 16 + rB) (composeGrps2 (toListG tA 8 0 1) (toListG tB 8 0 1)))
      (min 3 (cSA + cSB)) (min 3 (cCA + cCB)) (vA + vB + pc4 (rA ^^^ lB)) := by
  have hv4 : vA ≤ 4 := by omega
  have hvB4 : vB ≤ 4 := by omega
  obtain ⟨gA, hgA_mem, hgA_k, _, hgA_cov⟩ :=
    capsCovers_mem_toListG 8 tA htA (lA * 16 + rA) cSA cCA vA (by omega) hv4 hA
  obtain ⟨gB, hgB_mem, hgB_k, _, hgB_cov⟩ :=
    capsCovers_mem_toListG 8 tB htB (lB * 16 + rB) cSB cCB vB (by omega) hvB4 hB
  exact composeGrps2_mem_sound (toListG tA 8 0 1) (toListG tB 8 0 1) gA gB hgA_mem hgB_mem
    lA rA cSA cCA lB rB cSB cCB hlA hrA hlB hrB hgA_k hgB_k vA vB hgA_cov hgB_cov h2

private theorem pcXor4_twist4_sym (a b : Nat) (ha : a < 16) (hb : b < 16) :
    pc4 (twist4 a ^^^ b) = pc4 (a ^^^ twist4 b) := by
  have hall : (List.range 16).all (fun x => (List.range 16).all fun y =>
      decide (pc4 (twist4 x ^^^ y) = pc4 (x ^^^ twist4 y))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hall a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))

private theorem checkCapsTriple_sound (extra mC mA mB : Nat) (csC csA csB : List (Nat × Nat × Nat))
    (hok : checkCapsTriple extra csC csA csB = true)
    {cSC cCC vC cSA cCA vA cSB cCB vB : Nat}
    (hC : CapsCovers (mC, csC) cSC cCC vC)
    (hA : CapsCovers (mA, csA) cSA cCA vA)
    (hB : CapsCovers (mB, csB) cSB cCB vB)
    (hcS : 3 ≤ cSC + cSA + cSB) (hcC : 3 ≤ cCC + cCA + cCB)
    (h4 : vC + vA + vB + extra ≤ 4) : False := by
  obtain ⟨_, z, hz, hzv, hzS, hzC⟩ := hC
  obtain ⟨_, x, hx, hxv, hxS, hxC⟩ := hA
  obtain ⟨_, y, hy, hyv, hyS, hyC⟩ := hB
  unfold checkCapsTriple at hok
  have hzx := List.all_eq_true.mp (List.all_eq_true.mp hok z hz) x hx
  simp only [show ¬ 5 ≤ z.2.2 + x.2.2 + extra by omega, ↓reduceIte] at hzx
  have hzxy := List.all_eq_true.mp hzx y hy
  have hcond : (decide (z.1 + x.1 + y.1 ≥ 3) && decide (z.2.1 + x.2.1 + y.2.1 ≥ 3)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  simp only [hcond, ↓reduceIte, decide_eq_true_eq] at hzxy
  omega

private theorem checkTripleBuckets_sound (mC deltaEdge : Nat) (csC : List (Nat × Nat × Nat))
    (as_ bs : List (Nat × Nat × List (Nat × Nat × Nat)))
    (hok : checkTripleBuckets mC deltaEdge csC as_ bs = true)
    (gA gB : Nat × Nat × List (Nat × Nat × Nat)) (hgA : gA ∈ as_) (hgB : gB ∈ bs)
    (lA rA cSA cCA lB rB cSB cCB cSC cCC vC vA vB : Nat)
    (hrA : rA < 16) (hlB : lB < 16) (hrB : rB < 16) (hkA : gA.1 = lA * 16 + rA) (hkB : gB.1 = lB * 16 + rB)
    (hC : CapsCovers (mC, csC) cSC cCC vC)
    (hA : CapsCovers gA.2 cSA cCA vA)
    (hB : CapsCovers gB.2 cSB cCB vB)
    (hcS : 3 ≤ cSC + cSA + cSB) (hcC : 3 ≤ cCC + cCA + cCB)
    (h4 : vC + vA + vB + pc4 (rA ^^^ lB) + deltaEdge ≤ 4) : False := by
  unfold checkTripleBuckets at hok
  have ha := List.all_eq_true.mp hok gA hgA
  simp only [show ¬ 5 ≤ mC + gA.2.1 + deltaEdge by have := hC.1; have := hA.1; omega, ↓reduceIte] at ha
  have hb := List.all_eq_true.mp ha gB hgB
  have hdecA : gA.1 % 16 = rA := by rw [hkA]; omega
  have hdecB : gB.1 / 16 = lB := by rw [hkB]; omega
  rw [hdecA, hdecB, pcXor4_eq rA lB hrA hlB] at hb
  simp only [show ¬ 5 ≤ mC + gA.2.1 + gB.2.1 + pc4 (rA ^^^ lB) + deltaEdge by
    have := hC.1; have := hA.1; have := hB.1; omega, ↓reduceIte] at hb
  exact checkCapsTriple_sound (pc4 (rA ^^^ lB) + deltaEdge) mC gA.2.1 gB.2.1 csC gA.2.2 gB.2.2 hb
    hC hA hB hcS hcC (by omega)

private theorem checkTripleRing_sound (twCA : Bool) (tC tAB : GrpTrie)
    (htC : WellFormedG 8 tC) (htAB : WellFormedG 8 tAB)
    (hok : checkTripleRing twCA (toListG tC 8 0 1) (toListG tAB 8 0 1) = true)
    (lC rC cSC cCC lA rA cSA cCA lB rB cSB cCB : Nat)
    (hlC : lC < 16) (hrC : rC < 16) (hlA : lA < 16) (hrA : rA < 16) (hlB : lB < 16) (hrB : rB < 16)
    (hcS : 3 ≤ cSC + cSA + cSB) (hcC : 3 ≤ cCC + cCA + cCB)
    (vC vA vB : Nat)
    (hC : CapsCovers (lookupG 8 (lC * 16 + rC) tC) cSC cCC vC)
    (hA : CapsCovers (lookupG 8 (lA * 16 + rA) tAB) cSA cCA vA)
    (hB : CapsCovers (lookupG 8 (lB * 16 + rB) tAB) cSB cCB vB)
    (hCA_le : vC + (if twCA then pc4 (twist4 rC ^^^ lA) else pc4 (rC ^^^ lA)) +
      (if twCA then pc4 (rB ^^^ lC) else pc4 (twist4 rB ^^^ lC)) ≤ 1)
    (h4 : vC + vA + vB + pc4 (rA ^^^ lB) +
      (if twCA then pc4 (twist4 rC ^^^ lA) else pc4 (rC ^^^ lA)) +
      (if twCA then pc4 (rB ^^^ lC) else pc4 (twist4 rB ^^^ lC)) ≤ 4) :
    False := by
  have hvC4 : vC ≤ 4 := by omega
  have hvA4 : vA ≤ 4 := by omega
  have hvB4 : vB ≤ 4 := by omega
  obtain ⟨gC, hgC_mem, hgC_k, _, hgC_cov⟩ :=
    capsCovers_mem_toListG 8 tC htC (lC * 16 + rC) cSC cCC vC (by omega) hvC4 hC
  obtain ⟨gA, hgA_mem, hgA_k, _, hgA_cov⟩ :=
    capsCovers_mem_toListG 8 tAB htAB (lA * 16 + rA) cSA cCA vA (by omega) hvA4 hA
  obtain ⟨gB, hgB_mem, hgB_k, _, hgB_cov⟩ :=
    capsCovers_mem_toListG 8 tAB htAB (lB * 16 + rB) cSB cCB vB (by omega) hvB4 hB
  have hgC_filt : gC ∈ (toListG tC 8 0 1).filter fun g => decide (g.2.1 ≤ 1) :=
    List.mem_filter.mpr ⟨hgC_mem, decide_eq_true (hgC_cov.1.trans (by omega))⟩
  unfold checkTripleRing at hok
  have hrow := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hok gC hgC_filt)
  have hdecC : gC.1 / 16 = lC ∧ gC.1 % 16 = rC := by rw [hgC_k]; refine ⟨by omega, by omega⟩
  rw [hdecC.1, hdecC.2] at hrow
  let wantLA := if twCA then twist4Fast rC else rC
  let wantRB := if twCA then lC else twist4Fast lC
  have hwantLA_lt : wantLA < 16 := by
    dsimp only [wantLA]; cases twCA
    · exact hrC
    · exact twist4Fast_lt rC hrC
  have hwantRB_lt : wantRB < 16 := by
    dsimp only [wantRB]; cases twCA
    · exact twist4Fast_lt lC hlC
    · exact hlC
  have hdCA_eq : pcXor4 wantLA lA = if twCA then pc4 (twist4 rC ^^^ lA) else pc4 (rC ^^^ lA) := by
    dsimp only [wantLA]; cases twCA
    · exact pcXor4_eq rC lA hrC hlA
    · simp only [↓reduceIte, twist4Fast_eq rC hrC]
      exact pcXor4_eq (twist4 rC) lA (by rw [← twist4Fast_eq rC hrC]; exact twist4Fast_lt rC hrC) hlA
  have hdBC_eq : pcXor4 rB wantRB = if twCA then pc4 (rB ^^^ lC) else pc4 (twist4 rB ^^^ lC) := by
    dsimp only [wantRB]; cases twCA
    · simp only [Bool.false_eq_true, ↓reduceIte, twist4Fast_eq lC hlC]
      rw [pcXor4_eq rB (twist4 lC) hrB (by rw [← twist4Fast_eq lC hlC]; exact twist4Fast_lt lC hlC),
        pcXor4_twist4_sym rB lC hrB hlC]
    · exact pcXor4_eq rB lC hrB hlC
  let btLA := btOfListL4G (toListG tAB 8 0 1)
  let btRB := btOfListR4G (toListG tAB 8 0 1)
  by_cases h0edge : pcXor4 wantLA lA = 0 ∧ pcXor4 rB wantRB = 0
  · have hlA_eq : lA = wantLA := ((pcXor4_eq_zero_iff wantLA lA hwantLA_lt hlA).mp h0edge.1).symm
    have hrB_eq : rB = wantRB := (pcXor4_eq_zero_iff rB wantRB hrB hwantRB_lt).mp h0edge.2
    have hgA_bt : gA ∈ btGet 4 wantLA btLA := by
      have hmem := mem_btGet_btOfListL4G (toListG tAB 8 0 1) gA hgA_mem
      have : gA.1 / 16 = wantLA := by rw [hgA_k, hlA_eq]; omega
      rwa [this] at hmem
    have hgB_bt : gB ∈ btGet 4 wantRB btRB := by
      have hmem := mem_btGet_btOfListR4G (toListG tAB 8 0 1) gB hgB_mem
      have : gB.1 % 16 = wantRB := by rw [hgB_k, hrB_eq]; omega
      rwa [this] at hmem
    exact checkTripleBuckets_sound gC.2.1 0 gC.2.2 (btGet 4 wantLA btLA) (btGet 4 wantRB btRB)
      hrow.1 gA gB hgA_bt hgB_bt lA rA cSA cCA lB rB cSB cCB cSC cCC vC vA vB hrA hlB hrB
      hgA_k hgB_k hgC_cov hgA_cov hgB_cov hcS hcC (by omega)
  · have hgC0 : gC.2.1 = 0 := by have := hgC_cov.1; omega
    have hrow2 := hrow.2
    simp only [hgC0, ↓reduceIte] at hrow2
    by_cases hCA1 : pcXor4 wantLA lA = 1
    · have hBC0 : pcXor4 rB wantRB = 0 := by omega
      have hrB_eq : rB = wantRB := (pcXor4_eq_zero_iff rB wantRB hrB hwantRB_lt).mp hBC0
      have hlA_flip : ∃ j : Fin 4, lA = flipBit4 wantLA j := by
        rcases (pcXor4_le_one_iff wantLA lA hwantLA_lt hlA).mp (by omega) with rfl | hfl
        · exact absurd ((pcXor4_eq_zero_iff wantLA wantLA hwantLA_lt hwantLA_lt).mpr rfl) (by omega)
        · exact hfl
      obtain ⟨j, hj⟩ := hlA_flip
      have hj_ok := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hrow2 j (List.mem_finRange j))
      have hgA_bt : gA ∈ btGet 4 (flipBit4 wantLA j) btLA := by
        have hmem := mem_btGet_btOfListL4G (toListG tAB 8 0 1) gA hgA_mem
        have : gA.1 / 16 = flipBit4 wantLA j := by rw [hgA_k, hj]; omega
        rwa [this] at hmem
      have hgB_bt : gB ∈ btGet 4 wantRB btRB := by
        have hmem := mem_btGet_btOfListR4G (toListG tAB 8 0 1) gB hgB_mem
        have : gB.1 % 16 = wantRB := by rw [hgB_k, hrB_eq]; omega
        rwa [this] at hmem
      exact checkTripleBuckets_sound 0 1 gC.2.2 (btGet 4 (flipBit4 wantLA j) btLA) (btGet 4 wantRB btRB)
        hj_ok.1 gA gB hgA_bt hgB_bt lA rA cSA cCA lB rB cSB cCB cSC cCC vC vA vB hrA hlB hrB
        hgA_k hgB_k (hgC0 ▸ hgC_cov) hgA_cov hgB_cov hcS hcC (by omega)
    · have hCA0 : pcXor4 wantLA lA = 0 := by omega
      have hBC1 : pcXor4 rB wantRB = 1 := by omega
      have hlA_eq : lA = wantLA := ((pcXor4_eq_zero_iff wantLA lA hwantLA_lt hlA).mp hCA0).symm
      have hrB_flip : ∃ j : Fin 4, rB = flipBit4 wantRB j := by
        have hcm := pcXor4_comm wantRB rB hwantRB_lt hrB
        rcases (pcXor4_le_one_iff wantRB rB hwantRB_lt hrB).mp (by omega) with rfl | hfl
        · exact absurd ((pcXor4_eq_zero_iff wantRB wantRB hwantRB_lt hwantRB_lt).mpr rfl) (by omega)
        · exact hfl
      obtain ⟨j, hj⟩ := hrB_flip
      have hj_ok := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hrow2 j (List.mem_finRange j))
      have hgA_bt : gA ∈ btGet 4 wantLA btLA := by
        have hmem := mem_btGet_btOfListL4G (toListG tAB 8 0 1) gA hgA_mem
        have : gA.1 / 16 = wantLA := by rw [hgA_k, hlA_eq]; omega
        rwa [this] at hmem
      have hgB_bt : gB ∈ btGet 4 (flipBit4 wantRB j) btRB := by
        have hmem := mem_btGet_btOfListR4G (toListG tAB 8 0 1) gB hgB_mem
        have : gB.1 % 16 = flipBit4 wantRB j := by rw [hgB_k, hj]; omega
        rwa [this] at hmem
      exact checkTripleBuckets_sound 0 1 gC.2.2 (btGet 4 wantLA btLA) (btGet 4 (flipBit4 wantRB j) btRB)
        hj_ok.2 gA gB hgA_bt hgB_bt lA rA cSA cCA lB rB cSB cCB cSC cCC vC vA vB hrA hlB hrB
        hgA_k hgB_k (hgC0 ▸ hgC_cov) hgA_cov hgB_cov hcS hcC (by omega)

private theorem checkCapsPair_sound (extra mA mB : Nat) (csA csB : List (Nat × Nat × Nat))
    (hok : checkCapsPair extra csA csB = true)
    {cSA cCA vA cSB cCB vB : Nat}
    (hA : CapsCovers (mA, csA) cSA cCA vA)
    (hB : CapsCovers (mB, csB) cSB cCB vB)
    (hcS : 3 ≤ cSA + cSB) (hcC : 3 ≤ cCA + cCB)
    (h4 : vA + vB + extra ≤ 4) : False := by
  obtain ⟨_, x, hx, hxv, hxS, hxC⟩ := hA
  obtain ⟨_, y, hy, hyv, hyS, hyC⟩ := hB
  unfold checkCapsPair at hok
  have hxy := List.all_eq_true.mp (List.all_eq_true.mp hok x hx) y hy
  have hcond : (decide (x.1 + y.1 ≥ 3) && decide (x.2.1 + y.2.1 ≥ 3)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  simp only [hcond, ↓reduceIte, decide_eq_true_eq] at hxy
  omega

private theorem checkBucketG_sound (mA extra : Nat) (csA : List (Nat × Nat × Nat))
    (bt : BucketTrie (Nat × Nat × List (Nat × Nat × Nat))) (lr : Nat)
    (hok : checkBucketG mA extra csA bt lr = true)
    (gB : Nat × Nat × List (Nat × Nat × Nat)) (hgB : gB ∈ btGet 8 lr bt)
    {cSA cCA vA cSB cCB vB : Nat}
    (hA : CapsCovers (mA, csA) cSA cCA vA)
    (hB : CapsCovers gB.2 cSB cCB vB)
    (hcS : 3 ≤ cSA + cSB) (hcC : 3 ≤ cCA + cCB)
    (h4 : vA + vB + extra ≤ 4) : False := by
  unfold checkBucketG at hok
  have hg := List.all_eq_true.mp hok gB hgB
  simp only [show ¬ 5 ≤ mA + gB.2.1 + extra by have := hA.1; have := hB.1; omega, ↓reduceIte] at hg
  exact checkCapsPair_sound extra mA gB.2.1 csA gB.2.2 hg hA hB hcS hcC h4

private theorem checkClosedPairGrps_mem_sound (listA listB : List (Nat × Nat × List (Nat × Nat × Nat)))
    (hok : checkClosedPairGrps listA listB = true)
    (gA gB : Nat × Nat × List (Nat × Nat × Nat))
    (hgA : gA ∈ listA) (hgB : gB ∈ listB)
    (lA rA cSA cCA lB rB cSB cCB : Nat)
    (hlA : lA < 16) (hrA : rA < 16) (hlB : lB < 16) (hrB : rB < 16)
    (hkA : gA.1 = lA * 16 + rA) (hkB : gB.1 = lB * 16 + rB)
    (hcS : 3 ≤ cSA + cSB) (hcC : 3 ≤ cCA + cCB)
    (vA vB : Nat)
    (hcovA : CapsCovers gA.2 cSA cCA vA) (hcovB : CapsCovers gB.2 cSB cCB vB)
    (h4 : vA + vB + pc4 (rA ^^^ lB) + pc4 (twist4 rB ^^^ lA) ≤ 4) :
    False := by
  have hdecA : gA.1 / 16 = lA ∧ gA.1 % 16 = rA := by rw [hkA]; refine ⟨by omega, by omega⟩
  have hdecB : gB.1 / 16 = lB ∧ gB.1 % 16 = rB := by rw [hkB]; refine ⟨by omega, by omega⟩
  have htwB_eq : twist4Fast rB = twist4 rB := twist4Fast_eq rB hrB
  have htwB_lt : twist4Fast rB < 16 := by unfold twist4Fast; omega
  have hpc1 : pcXor4 rA lB = pc4 (rA ^^^ lB) := pcXor4_eq rA lB hrA hlB
  have hpc2 : pcXor4 (twist4Fast rB) lA = pc4 (twist4 rB ^^^ lA) := by
    rw [htwB_eq]; exact pcXor4_eq _ lA (htwB_eq ▸ htwB_lt) hlA
  unfold checkClosedPairGrps at hok
  have hrow := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hok gA hgA)
  have hltOk := ((Bool.and_eq_true _ _).mp hrow.1).1
  have heq0Ok := ((Bool.and_eq_true _ _).mp hrow.1).2
  have heq1Ok := hrow.2
  dsimp only at hltOk heq0Ok heq1Ok
  rw [hdecA.1, hdecA.2] at hltOk heq0Ok heq1Ok
  let b0 := listB.filter fun g => decide (g.2.1 = 0)
  let b1 := listB.filter fun g => decide (g.2.1 ≤ 1)
  let b2 := listB.filter fun g => decide (g.2.1 ≤ 2)
  let t0 := btOfListLRG b0
  let t1 := btOfListLRG (b1.filter fun g => decide (g.2.1 = 1))
  let t2 := btOfListLRG (b2.filter fun g => decide (g.2.1 = 2))
  let t3 := btOfListLRG (listB.filter fun g => decide (g.2.1 = 3))
  let t4 := btOfListLRG (listB.filter fun g => decide (g.2.1 = 4))
  by_cases hm2 : gA.2.1 + gB.2.1 ≤ 2
  · have hmB_lt : gB ∈ bucketLT3 b0 b1 b2 gA.2.1 := by
      rcases (show gA.2.1 = 0 ∨ gA.2.1 = 1 ∨ gA.2.1 = 2 by omega) with hw0 | hw1 | hw2
      · rw [hw0]; exact List.mem_filter.mpr ⟨hgB, decide_eq_true (by omega)⟩
      · rw [hw1]; exact List.mem_filter.mpr ⟨hgB, decide_eq_true (by omega)⟩
      · rw [hw2]; exact List.mem_filter.mpr ⟨hgB, decide_eq_true (by omega)⟩
    have hpair := List.all_eq_true.mp hltOk gB hmB_lt
    rw [hdecB.1, hdecB.2, hpc1, hpc2,
      ite_eq_right (by have := hcovA.1; have := hcovB.1; omega)] at hpair
    exact checkCapsPair_sound _ gA.2.1 gB.2.1 gA.2.2 gB.2.2 hpair hcovA hcovB hcS hcC (by omega)
  · rcases Nat.eq_or_lt_of_le (show 3 ≤ gA.2.1 + gB.2.1 by omega) with hm3 | hmgt3
    · have hm3' : gA.2.1 + gB.2.1 = 3 := hm3.symm
      have hmA3 : gA.2.1 ≤ 3 := by omega
      have hm_le : gA.2.1 + gB.2.1 ≤ vA + vB := Nat.add_le_add hcovA.1 hcovB.1
      have hmem_tb3 : gB ∈ btGet 8 (lB * 16 + rB) (bucketByCost4 t0 t1 t2 t3 t4 (gA.2.1 + 1)) := by
        rcases (show gA.2.1 = 0 ∨ gA.2.1 = 1 ∨ gA.2.1 = 2 ∨ gA.2.1 = 3 by omega) with
          hwA | hwA | hwA | hwA
        · have hwB : gB.2.1 = 3 := by omega
          have hmB : gB ∈ listB.filter (fun g => decide (g.2.1 = 3)) :=
            List.mem_filter.mpr ⟨hgB, decide_eq_true hwB⟩
          rw [hwA]; dsimp only [bucketByCost4]
          have hres := mem_btGet_btOfListLRG _ _ hmB
          rw [hkB] at hres
          exact hres
        · have hwB : gB.2.1 = 2 := by omega
          have hmB : gB ∈ (listB.filter fun g => decide (g.2.1 ≤ 2)).filter (fun g => decide (g.2.1 = 2)) :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hgB, decide_eq_true (by omega)⟩, decide_eq_true hwB⟩
          rw [hwA]; dsimp only [bucketByCost4]
          have hres := mem_btGet_btOfListLRG _ _ hmB
          rw [hkB] at hres
          exact hres
        · have hwB : gB.2.1 = 1 := by omega
          have hmB : gB ∈ (listB.filter fun g => decide (g.2.1 ≤ 1)).filter (fun g => decide (g.2.1 = 1)) :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hgB, decide_eq_true (by omega)⟩, decide_eq_true hwB⟩
          rw [hwA]; dsimp only [bucketByCost4]
          have hres := mem_btGet_btOfListLRG _ _ hmB
          rw [hkB] at hres
          exact hres
        · have hwB : gB.2.1 = 0 := by omega
          have hmB : gB ∈ listB.filter (fun g => decide (g.2.1 = 0)) :=
            List.mem_filter.mpr ⟨hgB, decide_eq_true hwB⟩
          rw [hwA]; dsimp only [bucketByCost4]
          have hres := mem_btGet_btOfListLRG _ _ hmB
          rw [hkB] at hres
          exact hres
      simp only [hmA3, ↓reduceIte] at heq1Ok
      have hpc12 : pcXor4 rA lB + pcXor4 (twist4Fast rB) lA ≤ 1 := by omega
      by_cases hpc1z : pcXor4 rA lB = 0
      · have hrl : rA = lB := (pcXor4_eq_zero_iff rA lB hrA hlB).mp hpc1z
        have hpc2c : pcXor4 lA (twist4Fast rB) ≤ 1 := by
          rw [pcXor4_comm lA _ hlA htwB_lt]; omega
        rcases (pcXor4_le_one_iff lA (twist4Fast rB) hlA htwB_lt).mp hpc2c with htw | ⟨j, htw⟩
        · have hltw : twist4Fast lA = rB := by rw [← htw, twist4Fast_invol rB hrB]
          have h0pc : pc4 (rA ^^^ lB) + pc4 (twist4 rB ^^^ lA) = 0 := by
            rw [← hpc1, ← hpc2, hpc1z, ← htw, pcXor4_eq_zero_iff _ _ htwB_lt htwB_lt |>.mpr rfl]
          exact checkBucketG_sound gA.2.1 0 gA.2.2 (bucketByCost4 t0 t1 t2 t3 t4 (gA.2.1 + 1))
            (rA * 16 + twist4Fast lA) ((Bool.and_eq_true _ _).mp heq0Ok).1 gB
            (by rw [hrl, hltw]; exact hmem_tb3) hcovA hcovB hcS hcC (by omega)
        · have hj_eq := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp heq1Ok j (List.mem_finRange j))
          have hltw : twist4Fast (flipBit4 lA j) = rB := by rw [← htw, twist4Fast_invol rB hrB]
          have h1pc : pc4 (rA ^^^ lB) + pc4 (twist4 rB ^^^ lA) = 1 := by
            rw [← hpc1, ← hpc2, hpc1z, Nat.zero_add, htw, pcXor4_comm _ lA (flipBit4_lt lA hlA j) hlA]
            exact pcXor4_flipBit4 lA hlA j
          exact checkBucketG_sound gA.2.1 1 gA.2.2 (bucketByCost4 t0 t1 t2 t3 t4 (gA.2.1 + 1))
            (rA * 16 + twist4Fast (flipBit4 lA j)) hj_eq.1 gB
            (by rw [hrl, hltw]; exact hmem_tb3) hcovA hcovB hcS hcC (by omega)
      · have hpc2z : pcXor4 (twist4Fast rB) lA = 0 := by omega
        have htl : twist4Fast rB = lA := (pcXor4_eq_zero_iff (twist4Fast rB) lA htwB_lt hlA).mp hpc2z
        have hltw : twist4Fast lA = rB := by rw [← htl, twist4Fast_invol rB hrB]
        rcases (pcXor4_le_one_iff rA lB hrA hlB).mp (by omega) with heq_rl | ⟨j, hflip⟩
        · exact absurd ((pcXor4_eq_zero_iff rA lB hrA hlB).mpr heq_rl.symm) hpc1z
        · have hj_eq := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp heq1Ok j (List.mem_finRange j))
          have h1pc : pc4 (rA ^^^ lB) + pc4 (twist4 rB ^^^ lA) = 1 := by
            rw [← hpc1, ← hpc2, hpc2z, hflip, pcXor4_flipBit4 rA hrA j]
          exact checkBucketG_sound gA.2.1 1 gA.2.2 (bucketByCost4 t0 t1 t2 t3 t4 (gA.2.1 + 1))
            (flipBit4 rA j * 16 + twist4Fast lA) hj_eq.2 gB
            (by rw [← hflip, hltw]; exact hmem_tb3) hcovA hcovB hcS hcC (by omega)
    · have hm_le : gA.2.1 + gB.2.1 ≤ vA + vB := Nat.add_le_add hcovA.1 hcovB.1
      have hm4_eq : gA.2.1 + gB.2.1 = 4 := by omega
      have hpc01 : pcXor4 rA lB = 0 := by omega
      have hpc02 : pcXor4 (twist4Fast rB) lA = 0 := by omega
      have hrl : rA = lB := (pcXor4_eq_zero_iff rA lB hrA hlB).mp hpc01
      have htl : twist4Fast rB = lA := (pcXor4_eq_zero_iff (twist4Fast rB) lA htwB_lt hlA).mp hpc02
      have hltw : twist4Fast lA = rB := by rw [← htl, twist4Fast_invol rB hrB]
      have hmB_tb4 : gB ∈ btGet 8 (lB * 16 + rB) (bucketByCost4 t0 t1 t2 t3 t4 gA.2.1) := by
        rcases (show gA.2.1 = 0 ∨ gA.2.1 = 1 ∨ gA.2.1 = 2 ∨ gA.2.1 = 3 ∨ gA.2.1 = 4 by omega) with
          hwA | hwA | hwA | hwA | hwA
        · have hwB : gB.2.1 = 4 := by omega
          rw [hwA]; dsimp only [bucketByCost4]
          simpa [hkB] using mem_btGet_btOfListLRG _ _ (List.mem_filter.mpr ⟨hgB, decide_eq_true hwB⟩)
        · have hwB : gB.2.1 = 3 := by omega
          rw [hwA]; dsimp only [bucketByCost4]
          simpa [hkB] using mem_btGet_btOfListLRG _ _ (List.mem_filter.mpr ⟨hgB, decide_eq_true hwB⟩)
        · have hwB : gB.2.1 = 2 := by omega
          rw [hwA]; dsimp only [bucketByCost4]
          have hmB : gB ∈ (listB.filter fun g => decide (g.2.1 ≤ 2)).filter (fun g => decide (g.2.1 = 2)) :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hgB, decide_eq_true (by omega)⟩, decide_eq_true hwB⟩
          have hres := mem_btGet_btOfListLRG _ _ hmB
          rw [hkB] at hres
          exact hres
        · have hwB : gB.2.1 = 1 := by omega
          rw [hwA]; dsimp only [bucketByCost4]
          have hmB : gB ∈ (listB.filter fun g => decide (g.2.1 ≤ 1)).filter (fun g => decide (g.2.1 = 1)) :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hgB, decide_eq_true (by omega)⟩, decide_eq_true hwB⟩
          have hres := mem_btGet_btOfListLRG _ _ hmB
          rw [hkB] at hres
          exact hres
        · have hwB : gB.2.1 = 0 := by omega
          rw [hwA]; dsimp only [bucketByCost4]
          simpa [hkB] using mem_btGet_btOfListLRG _ _ (List.mem_filter.mpr ⟨hgB, decide_eq_true hwB⟩)
      exact checkBucketG_sound gA.2.1 0 gA.2.2 (bucketByCost4 t0 t1 t2 t3 t4 gA.2.1)
        (rA * 16 + twist4Fast lA) ((Bool.and_eq_true _ _).mp heq0Ok).2 gB
        (by rw [hrl, hltw]; exact hmB_tb4) hcovA hcovB hcS hcC (by omega)

private theorem checkClosedPairG_sound (tA tB : GrpTrie) (htA : WellFormedG 8 tA) (htB : WellFormedG 8 tB)
    (hok : checkClosedPairGrps (toListG tA 8 0 1) (toListG tB 8 0 1) = true)
    (lA rA cSA cCA lB rB cSB cCB : Nat)
    (hlA : lA < 16) (hrA : rA < 16) (hlB : lB < 16) (hrB : rB < 16)
    (hcS : 3 ≤ cSA + cSB) (hcC : 3 ≤ cCA + cCB)
    (vA vB : Nat)
    (hA : CapsCovers (lookupG 8 (lA * 16 + rA) tA) cSA cCA vA)
    (hB : CapsCovers (lookupG 8 (lB * 16 + rB) tB) cSB cCB vB)
    (h4 : vA + vB + pc4 (rA ^^^ lB) + pc4 (twist4 rB ^^^ lA) ≤ 4) :
    False := by
  obtain ⟨gA, hgA_mem, hgA_k, _, hgA_cov⟩ :=
    capsCovers_mem_toListG 8 tA htA (lA * 16 + rA) cSA cCA vA (by omega) (by omega) hA
  obtain ⟨gB, hgB_mem, hgB_k, _, hgB_cov⟩ :=
    capsCovers_mem_toListG 8 tB htB (lB * 16 + rB) cSB cCB vB (by omega) (by omega) hB
  exact checkClosedPairGrps_mem_sound (toListG tA 8 0 1) (toListG tB 8 0 1) hok
    gA gB hgA_mem hgB_mem lA rA cSA cCA lB rB cSB cCB hlA hrA hlB hrB
    hgA_k hgB_k hcS hcC vA vB hgA_cov hgB_cov h4

/-! ## 4. Exact edge-boundary decomposition for `D(W)` and length-6/8 soundness -/

/-- Vertices of block `i` lying in `S`. -/
def cc5BlockSlice {n : Nat} (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (i : Fin (2 * n)) : Finset (Fin (cc5PoleSize (W i))) :=
  univ.filter fun v => (⟨i, v⟩ : CC5WordVertex W) ∈ S

@[simp] theorem mem_cc5BlockSlice {n : Nat} (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (i : Fin (2 * n)) (v : Fin (cc5PoleSize (W i))) :
    v ∈ cc5BlockSlice W S i ↔ (⟨i, v⟩ : CC5WordVertex W) ∈ S := by
  simp [cc5BlockSlice]

theorem card_eq_sum_cc5BlockSlice {n : Nat} (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) :
    S.card = ∑ i : Fin (2 * n), (cc5BlockSlice W S i).card := by
  have heq : S = univ.biUnion (fun i => (cc5BlockSlice W S i).map
      ⟨fun v => ⟨i, v⟩, fun v1 v2 h => eq_of_heq (Sigma.ext_iff.mp h).2⟩) := by
    ext ⟨i, v⟩
    simp only [cc5BlockSlice, mem_biUnion, mem_univ, mem_map, mem_filter, true_and]
    exact ⟨fun h => ⟨i, v, h, rfl⟩, fun ⟨j, w, hw, heqw⟩ => heqw ▸ hw⟩
  conv_lhs => rw [heq]
  rw [card_biUnion]
  · simp [card_map]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [mem_map] at hxi hxj
    obtain ⟨v1, _, rfl⟩ := hxi
    obtain ⟨v2, _, h2⟩ := hxj
    exact hij (congrArg Sigma.fst h2).symm

theorem card_compl_eq_sum_cc5BlockSlice {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) :
    (univ \ S).card = ∑ i : Fin (2 * n), (univ \ cc5BlockSlice W S i).card := by
  have h1 := card_eq_sum_cc5BlockSlice W (univ \ S)
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext v
  simp [cc5BlockSlice]

def cc5BlockEdgeEmbed {n : Nat} (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) :
    Sym2 (Fin (cc5PoleSize (W i))) ↪ Sym2 (CC5WordVertex W) :=
  ⟨Sym2.map (fun v => ⟨i, v⟩), fun e1 e2 h => by
    induction e1 using Sym2.ind with
    | _ a b =>
      induction e2 using Sym2.ind with
      | _ c d =>
        simp only [Sym2.map_mk] at h
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ha : a = c := eq_of_heq (Sigma.ext_iff.mp h1).2
          have hb : b = d := eq_of_heq (Sigma.ext_iff.mp h2).2
          subst ha; subst hb; rfl
        · have ha : a = d := eq_of_heq (Sigma.ext_iff.mp h1).2
          have hb : b = c := eq_of_heq (Sigma.ext_iff.mp h2).2
          subst ha; subst hb; exact Sym2.eq_swap⟩

def cc5JuncEdge {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) (lane : Fin 2) : Sym2 (CC5WordVertex W) :=
  s(⟨i, cc5Right (W i) lane⟩, ⟨i + 1, cc5Left (W (i + 1)) lane⟩)

def cc5CutDiagEdge {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter) (j : Fin n) :
    Sym2 (CC5WordVertex W) :=
  let i : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
  s(⟨i, cc5Diag (W i)⟩, ⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩)

private theorem cc5_edge_disjoint_and_split {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) :
    (SimpleGraph.edgeBoundary (cc5WordGraph W) S).card =
      (∑ i : Fin (2 * n), (SimpleGraph.edgeBoundary (cc5PoleGraph (W i)) (cc5BlockSlice W S i)).card) +
      (∑ i : Fin (2 * n), ∑ lane : Fin 2,
        if decide ((⟨i, cc5Right (W i) lane⟩ : CC5WordVertex W) ∈ S) !=
           decide ((⟨i + 1, cc5Left (W (i + 1)) lane⟩ : CC5WordVertex W) ∈ S) then 1 else 0) +
      (∑ j : Fin n,
        let i : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
        if decide ((⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ S) !=
           decide ((⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ S) then 1 else 0) := by
  classical
  let E_int : Fin (2 * n) → Finset (Sym2 (CC5WordVertex W)) := fun i =>
    (SimpleGraph.edgeBoundary (cc5PoleGraph (W i)) (cc5BlockSlice W S i)).map (cc5BlockEdgeEmbed W i)
  let E_junc : Finset (Sym2 (CC5WordVertex W)) :=
    (univ.filter fun p : Fin (2 * n) × Fin 2 =>
      decide ((⟨p.1, cc5Right (W p.1) p.2⟩ : CC5WordVertex W) ∈ S) !=
        decide ((⟨p.1 + 1, cc5Left (W (p.1 + 1)) p.2⟩ : CC5WordVertex W) ∈ S)).map
      ⟨fun p => cc5JuncEdge W p.1 p.2, fun p1 p2 h => by
        unfold cc5JuncEdge at h
        rcases p1 with ⟨i1, l1⟩; rcases p2 with ⟨i2, l2⟩
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hi : i1 = i2 := congrArg Sigma.fst h1
          subst hi
          have hv : cc5Right (W i1) l1 = cc5Right (W i1) l2 := eq_of_heq (Sigma.mk.inj h1).2
          have hl : l1 = l2 := by
            generalize W i1 = L at hv
            cases L <;> fin_cases l1 <;> fin_cases l2 <;> first | rfl | exact absurd hv (by decide)
          exact Prod.ext rfl hl
        · have hi : i1 = i2 + 1 := congrArg Sigma.fst h1
          subst hi
          have hv : cc5Right (W (i2 + 1)) l1 = cc5Left (W (i2 + 1)) l2 := eq_of_heq (Sigma.mk.inj h1).2
          exfalso
          generalize W (i2 + 1) = L at hv
          cases L <;> fin_cases l1 <;> fin_cases l2 <;> exact absurd hv (by decide)⟩
  let E_diag : Finset (Sym2 (CC5WordVertex W)) :=
    (univ.filter fun j : Fin n =>
      let i : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
      decide ((⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ S) !=
        decide ((⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ S)).map
      ⟨fun j => cc5CutDiagEdge W j, fun j1 j2 h => by
        unfold cc5CutDiagEdge at h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Fin.ext (congrArg (fun z : CC5WordVertex W => z.1.val) h1)
        · have hv := congrArg (fun z : CC5WordVertex W => z.1.val) h1
          dsimp only at hv
          rw [cc5Opp_val] at hv
          have hj1 := j1.isLt; have hj2 := j2.isLt
          split_ifs at hv <;> omega⟩
  have hpart : SimpleGraph.edgeBoundary (cc5WordGraph W) S =
      (univ.biUnion E_int) ∪ E_junc ∪ E_diag := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · intro he
        simp only [Finset.mem_union]
        obtain ⟨hadj, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := (SnarkBounds.pair_mem_boundary_iff_adj (cc5WordGraph W) S x y).mp he
        · have hadj' := (cc5WordGraph_adj_iff W x y).mp hadj
          rcases hadj' with ⟨hblock, hint⟩ | ⟨i, lane, ⟨hx', hy'⟩ | ⟨hy', hx'⟩⟩ | ⟨i, hx', hy'⟩
          · left; left
            refine mem_biUnion.mpr ⟨x.1, mem_univ _, mem_map.mpr ?_⟩
            refine ⟨s(x.2, hblock ▸ y.2), ?_, ?_⟩
            · refine (SnarkBounds.pair_mem_boundary_iff_adj (cc5PoleGraph (W x.1)) (cc5BlockSlice W S x.1) _ _).mpr ?_
              refine ⟨hint, Or.inl ⟨by simpa using hx, ?_⟩⟩
              intro hmem
              apply hy
              rcases y with ⟨y1, y2⟩; dsimp only at hblock hmem
              subst hblock; simpa using hmem
            · rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; dsimp only at hblock; subst hblock
              rfl
          · left; right
            rw [hx'] at hx; rw [hy'] at hy
            refine mem_map.mpr ⟨(i, lane), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · simp [hx, hy]
            · rw [hx', hy']; rfl
          · left; right
            rw [hx'] at hx; rw [hy'] at hy
            refine mem_map.mpr ⟨(i, lane), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · simp [hx, hy]
            · rw [hx', hy']; exact Sym2.eq_swap
          · right
            rw [hx'] at hx; rw [hy'] at hy
            by_cases hi : i.val < n
            · refine mem_map.mpr ⟨⟨i.val, hi⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
              · simp [hx, hy]
              · rw [hx', hy']; unfold cc5CutDiagEdge; rfl
            · have hi2 : (cc5Opp i).val < n := by rw [cc5Opp_val]; split_ifs; omega
              let j : Fin n := ⟨(cc5Opp i).val, hi2⟩
              have hopp : (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * n)) = cc5Opp i := Fin.ext rfl
              refine mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
              · dsimp only; rw [hopp, cc5Opp_opp]; simp [hx, hy]
              · rw [hx', hy']; unfold cc5CutDiagEdge
                exact (congrArg (fun v : Fin (2 * n) => s((⟨v, cc5Diag (W v)⟩ : CC5WordVertex W), (⟨cc5Opp v, cc5Diag (W (cc5Opp v))⟩ : CC5WordVertex W))) hopp).trans (by rw [cc5Opp_opp, Sym2.eq_swap])
        · have hadj' := (cc5WordGraph_adj_iff W y x).mp hadj.symm
          rcases hadj' with ⟨hblock, hint⟩ | ⟨i, lane, ⟨hy', hx'⟩ | ⟨hx', hy'⟩⟩ | ⟨i, hy', hx'⟩
          · left; left
            refine mem_biUnion.mpr ⟨y.1, mem_univ _, mem_map.mpr ?_⟩
            refine ⟨s(y.2, hblock ▸ x.2), ?_, ?_⟩
            · refine (SnarkBounds.pair_mem_boundary_iff_adj (cc5PoleGraph (W y.1)) (cc5BlockSlice W S y.1) _ _).mpr ?_
              refine ⟨hint, Or.inl ⟨by simpa using hy, ?_⟩⟩
              intro hmem
              apply hx
              rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; dsimp only at hblock hmem
              subst hblock; simpa using hmem
            · rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; dsimp only at hblock; subst hblock
              exact Sym2.eq_swap
          · left; right
            rw [hx'] at hx; rw [hy'] at hy
            refine mem_map.mpr ⟨(i, lane), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · simp [hy, hx]
            · rw [hx', hy']; exact Sym2.eq_swap
          · left; right
            rw [hx'] at hx; rw [hy'] at hy
            refine mem_map.mpr ⟨(i, lane), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · simp [hy, hx]
            · rw [hx', hy']; rfl
          · right
            rw [hx'] at hx; rw [hy'] at hy
            by_cases hi : i.val < n
            · refine mem_map.mpr ⟨⟨i.val, hi⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
              · simp [hy, hx]
              · rw [hx', hy']; unfold cc5CutDiagEdge; exact Sym2.eq_swap
            · have hi2 : (cc5Opp i).val < n := by rw [cc5Opp_val]; split_ifs; omega
              let j : Fin n := ⟨(cc5Opp i).val, hi2⟩
              have hopp : (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * n)) = cc5Opp i := Fin.ext rfl
              refine mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
              · dsimp only; rw [hopp, cc5Opp_opp]; simp [hy, hx]
              · rw [hx', hy']; unfold cc5CutDiagEdge
                exact (congrArg (fun v : Fin (2 * n) => s((⟨v, cc5Diag (W v)⟩ : CC5WordVertex W), (⟨cc5Opp v, cc5Diag (W (cc5Opp v))⟩ : CC5WordVertex W))) hopp).trans (by rw [cc5Opp_opp])
      · intro he
        simp only [Finset.mem_union] at he
        rcases he with (he | he) | he
        · obtain ⟨i, _, hmap⟩ := mem_biUnion.mp he
          obtain ⟨q, hq, hqeq⟩ := mem_map.mp hmap
          induction q using Sym2.ind with
          | _ a b =>
            have hq' := (SnarkBounds.pair_mem_boundary_iff_adj (cc5PoleGraph (W i)) (cc5BlockSlice W S i) a b).mp hq
            have hweq : s((⟨i, a⟩ : CC5WordVertex W), ⟨i, b⟩) = s(x, y) := hqeq
            rw [← hweq]
            refine (SnarkBounds.pair_mem_boundary_iff_adj (cc5WordGraph W) S _ _).mpr ⟨?_, ?_⟩
            · exact (cc5WordGraph_adj_iff W _ _).mpr (Or.inl ⟨rfl, hq'.1⟩)
            · rcases hq'.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
              · exact Or.inl ⟨by simpa using ha, by simpa using hb⟩
              · exact Or.inr ⟨by simpa using hb, by simpa using ha⟩
        · obtain ⟨⟨i, lane⟩, hp, hpeq⟩ := mem_map.mp he
          have hcross := (mem_filter.mp hp).2
          have hweq : cc5JuncEdge W i lane = s(x, y) := hpeq
          rw [← hweq]; unfold cc5JuncEdge
          refine (SnarkBounds.pair_mem_boundary_iff_adj (cc5WordGraph W) S _ _).mpr ⟨?_, ?_⟩
          · exact (cc5WordGraph_adj_iff W _ _).mpr (Or.inr (Or.inl ⟨i, lane, Or.inl ⟨rfl, rfl⟩⟩))
          · by_cases h1 : (⟨i, cc5Right (W i) lane⟩ : CC5WordVertex W) ∈ S
            · exact Or.inl ⟨h1, by intro h2; simp [h1, h2] at hcross⟩
            · exact Or.inr ⟨by by_contra h2; simp [h1, h2] at hcross, h1⟩
        · obtain ⟨j, hj, hjeq⟩ := mem_map.mp he
          have hcross := (mem_filter.mp hj).2
          have hweq : cc5CutDiagEdge W j = s(x, y) := hjeq
          rw [← hweq]; unfold cc5CutDiagEdge
          refine (SnarkBounds.pair_mem_boundary_iff_adj (cc5WordGraph W) S _ _).mpr ⟨?_, ?_⟩
          · exact (cc5WordGraph_adj_iff W _ _).mpr (Or.inr (Or.inr ⟨⟨j.val, by omega⟩, rfl, rfl⟩))
          · by_cases h1 : (⟨⟨j.val, by omega⟩, cc5Diag (W ⟨j.val, by omega⟩)⟩ : CC5WordVertex W) ∈ S
            · exact Or.inl ⟨h1, by intro h2; simp [h1, h2] at hcross⟩
            · exact Or.inr ⟨by by_contra h2; simp [h1, h2] at hcross, h1⟩
  have hdisj_int : Set.PairwiseDisjoint (univ : Finset (Fin (2 * n))) E_int := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hi hj
    obtain ⟨q1, _, rfl⟩ := mem_map.mp hi
    obtain ⟨q2, _, hq2⟩ := mem_map.mp hj
    induction q1 using Sym2.ind with | _ a b =>
    induction q2 using Sym2.ind with | _ c d =>
    rcases Sym2.eq_iff.mp hq2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hij (congrArg Sigma.fst h1).symm
    · exact hij (congrArg Sigma.fst h1).symm
  have hdisj12 : Disjoint (univ.biUnion E_int) E_junc := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨i, _, hmap⟩ := mem_biUnion.mp he1
    obtain ⟨q1, _, hq1⟩ := mem_map.mp hmap
    obtain ⟨⟨j, lane⟩, _, hq2⟩ := mem_map.mp he2
    induction q1 using Sym2.ind with | _ a b =>
    have heq : s((⟨i, a⟩ : CC5WordVertex W), ⟨i, b⟩) = cc5JuncEdge W j lane := hq1.trans hq2.symm
    unfold cc5JuncEdge at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : i = j := congrArg Sigma.fst h1
      have hb : i = j + 1 := congrArg Sigma.fst h2
      exact cc5Succ_ne_self j (ha.symm.trans hb).symm
    · have ha : i = j + 1 := congrArg Sigma.fst h1
      have hb : i = j := congrArg Sigma.fst h2
      exact cc5Succ_ne_self j (hb.symm.trans ha).symm
  have hdisj123 : Disjoint ((univ.biUnion E_int) ∪ E_junc) E_diag := by
    rw [Finset.disjoint_left]
    intro e he12 he3
    obtain ⟨j, _, hj⟩ := mem_map.mp he3
    have hjlt : j.val < n := j.isLt
    let j2n : Fin (2 * n) := ⟨j.val, by omega⟩
    unfold cc5CutDiagEdge at hj
    rcases mem_union.mp he12 with he1 | he2
    · obtain ⟨i, _, hmap⟩ := mem_biUnion.mp he1
      obtain ⟨q1, _, hq1⟩ := mem_map.mp hmap
      induction q1 using Sym2.ind with | _ a b =>
      have heq : s((⟨i, a⟩ : CC5WordVertex W), ⟨i, b⟩) =
          s((⟨j2n, cc5Diag (W j2n)⟩ : CC5WordVertex W),
            ⟨cc5Opp j2n, cc5Diag (W (cc5Opp j2n))⟩) :=
        hq1.trans hj.symm
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha : i = j2n := congrArg Sigma.fst h1
        have hb : i = cc5Opp j2n := congrArg Sigma.fst h2
        exact cc5Opp_ne_self j2n (ha.symm.trans hb).symm
      · have ha : i = cc5Opp j2n := congrArg Sigma.fst h1
        have hb : i = j2n := congrArg Sigma.fst h2
        exact cc5Opp_ne_self j2n (hb.symm.trans ha).symm
    · obtain ⟨⟨i, lane⟩, _, hi⟩ := mem_map.mp he2
      have heq : cc5JuncEdge W i lane =
          s((⟨j2n, cc5Diag (W j2n)⟩ : CC5WordVertex W),
            ⟨cc5Opp j2n, cc5Diag (W (cc5Opp j2n))⟩) :=
        hi.trans hj.symm
      unfold cc5JuncEdge at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hfst : i = j2n := congrArg Sigma.fst h1
        subst hfst
        have hv : cc5Right (W j2n) lane = cc5Diag (W j2n) := eq_of_heq (Sigma.mk.inj h1).2
        generalize W j2n = L at hv
        cases L <;> fin_cases lane <;> exact absurd hv (by decide)
      · have hfst : i = cc5Opp j2n := congrArg Sigma.fst h1
        subst hfst
        have hv : cc5Right (W (cc5Opp j2n)) lane =
            cc5Diag (W (cc5Opp j2n)) := eq_of_heq (Sigma.mk.inj h1).2
        generalize W (cc5Opp j2n) = L at hv
        cases L <;> fin_cases lane <;> exact absurd hv (by decide)
  rw [hpart, card_union_of_disjoint hdisj123, card_union_of_disjoint hdisj12,
    card_biUnion hdisj_int]
  have hc1 : ∑ i : Fin (2 * n), (E_int i).card =
      ∑ i : Fin (2 * n), (SimpleGraph.edgeBoundary (cc5PoleGraph (W i)) (cc5BlockSlice W S i)).card := by
    refine Finset.sum_congr rfl fun i _ => ?_; simp [E_int]
  have hc2 : E_junc.card = ∑ i : Fin (2 * n), ∑ lane : Fin 2,
      if decide ((⟨i, cc5Right (W i) lane⟩ : CC5WordVertex W) ∈ S) !=
         decide ((⟨i + 1, cc5Left (W (i + 1)) lane⟩ : CC5WordVertex W) ∈ S) then 1 else 0 := by
    rw [Finset.card_map, Finset.card_filter, Fintype.sum_prod_type]
  have hc3 : E_diag.card = ∑ j : Fin n,
      let i : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
      if decide ((⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ S) !=
         decide ((⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ S) then 1 else 0 := by
    rw [Finset.card_map, Finset.card_filter]
  rw [hc1, hc2, hc3]

theorem cc5_edgeBoundary_split {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) :
    (SimpleGraph.edgeBoundary (cc5WordGraph W) S).card =
      (∑ i : Fin (2 * n), (SimpleGraph.edgeBoundary (cc5PoleGraph (W i)) (cc5BlockSlice W S i)).card) +
      (∑ i : Fin (2 * n), ∑ lane : Fin 2,
        if decide ((⟨i, cc5Right (W i) lane⟩ : CC5WordVertex W) ∈ S) !=
           decide ((⟨i + 1, cc5Left (W (i + 1)) lane⟩ : CC5WordVertex W) ∈ S) then 1 else 0) +
      (∑ j : Fin n,
        let i : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
        if decide ((⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ S) !=
           decide ((⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ S) then 1 else 0) :=
  cc5_edge_disjoint_and_split W S

private def colLeft4 {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (j : Fin n) : Nat :=
  let t : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
  let b : Fin (2 * n) := ⟨j.val + n, by have := j.isLt; omega⟩
  bitsBit (decide (cc5Left (W t) 0 ∈ cc5BlockSlice W S t)) +
  2 * bitsBit (decide (cc5Left (W t) 1 ∈ cc5BlockSlice W S t)) +
  4 * bitsBit (decide (cc5Left (W b) 0 ∈ cc5BlockSlice W S b)) +
  8 * bitsBit (decide (cc5Left (W b) 1 ∈ cc5BlockSlice W S b))

private def colRight4 {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (j : Fin n) : Nat :=
  let t : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
  let b : Fin (2 * n) := ⟨j.val + n, by have := j.isLt; omega⟩
  bitsBit (decide (cc5Right (W t) 0 ∈ cc5BlockSlice W S t)) +
  2 * bitsBit (decide (cc5Right (W t) 1 ∈ cc5BlockSlice W S t)) +
  4 * bitsBit (decide (cc5Right (W b) 0 ∈ cc5BlockSlice W S b)) +
  8 * bitsBit (decide (cc5Right (W b) 1 ∈ cc5BlockSlice W S b))

private theorem colLeft4_lt {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (j : Fin n) : colLeft4 W S j < 16 := by
  unfold colLeft4; dsimp only
  have hj1 : j.val < 2 * n := by have := j.isLt; omega
  have hj2 : j.val + n < 2 * n := by have := j.isLt; omega
  have b1 : ∀ x, bitsBit x ≤ 1 := fun x => by unfold bitsBit; split_ifs <;> omega
  have h1 := b1 (decide (cc5Left (W ⟨j.val, hj1⟩) 0 ∈
    cc5BlockSlice W S ⟨j.val, hj1⟩))
  have h2 := b1 (decide (cc5Left (W ⟨j.val, hj1⟩) 1 ∈
    cc5BlockSlice W S ⟨j.val, hj1⟩))
  have h3 := b1 (decide (cc5Left (W ⟨j.val + n, hj2⟩) 0 ∈
    cc5BlockSlice W S ⟨j.val + n, hj2⟩))
  have h4 := b1 (decide (cc5Left (W ⟨j.val + n, hj2⟩) 1 ∈
    cc5BlockSlice W S ⟨j.val + n, hj2⟩))
  omega

private theorem colRight4_lt {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (j : Fin n) : colRight4 W S j < 16 := by
  unfold colRight4; dsimp only
  have hj1 : j.val < 2 * n := by have := j.isLt; omega
  have hj2 : j.val + n < 2 * n := by have := j.isLt; omega
  have b1 : ∀ x, bitsBit x ≤ 1 := fun x => by unfold bitsBit; split_ifs <;> omega
  have h1 := b1 (decide (cc5Right (W ⟨j.val, hj1⟩) 0 ∈
    cc5BlockSlice W S ⟨j.val, hj1⟩))
  have h2 := b1 (decide (cc5Right (W ⟨j.val, hj1⟩) 1 ∈
    cc5BlockSlice W S ⟨j.val, hj1⟩))
  have h3 := b1 (decide (cc5Right (W ⟨j.val + n, hj2⟩) 0 ∈
    cc5BlockSlice W S ⟨j.val + n, hj2⟩))
  have h4 := b1 (decide (cc5Right (W ⟨j.val + n, hj2⟩) 1 ∈
    cc5BlockSlice W S ⟨j.val + n, hj2⟩))
  omega

private theorem cc5_lt_two_mul_a {n : Nat} (j : Fin n) : j.val < 2 * n := by
  have := j.isLt; omega

private theorem cc5_lt_two_mul_b {n : Nat} (j : Fin n) : j.val + n < 2 * n := by
  have := j.isLt; omega

private theorem col_step_sound {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (j : Fin n)
    (h4 : (SimpleGraph.edgeBoundary (cc5PoleGraph (W ⟨j.val, cc5_lt_two_mul_a j⟩))
        (cc5BlockSlice W S ⟨j.val, cc5_lt_two_mul_a j⟩)).card +
      (SimpleGraph.edgeBoundary (cc5PoleGraph (W ⟨j.val + n, cc5_lt_two_mul_b j⟩))
        (cc5BlockSlice W S ⟨j.val + n, cc5_lt_two_mul_b j⟩)).card +
      (if decide (cc5Diag (W ⟨j.val, cc5_lt_two_mul_a j⟩) ∈
            cc5BlockSlice W S ⟨j.val, cc5_lt_two_mul_a j⟩) !=
          decide (cc5Diag (W ⟨j.val + n, cc5_lt_two_mul_b j⟩) ∈
            cc5BlockSlice W S ⟨j.val + n, cc5_lt_two_mul_b j⟩) then 1 else 0) ≤ 4) :
    let t : Fin (2 * n) := ⟨j.val, cc5_lt_two_mul_a j⟩
    let b : Fin (2 * n) := ⟨j.val + n, cc5_lt_two_mul_b j⟩
    CapsCovers (lookupG 8 (colLeft4 W S j * 16 + colRight4 W S j) pairedStepG)
      (min 3 ((cc5BlockSlice W S t).card + (cc5BlockSlice W S b).card))
      (min 3 ((univ \ cc5BlockSlice W S t).card + (univ \ cc5BlockSlice W S b).card))
      ((SimpleGraph.edgeBoundary (cc5PoleGraph (W t)) (cc5BlockSlice W S t)).card +
       (SimpleGraph.edgeBoundary (cc5PoleGraph (W b)) (cc5BlockSlice W S b)).card +
       (if decide (cc5Diag (W t) ∈ cc5BlockSlice W S t) !=
           decide (cc5Diag (W b) ∈ cc5BlockSlice W S b) then 1 else 0)) :=
  pairedStepG_sound (W _) (W _) (cc5BlockSlice W S _) (cc5BlockSlice W S _) h4

private def colCost {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (j : Fin n) : Nat :=
  let t : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
  let b : Fin (2 * n) := ⟨j.val + n, by have := j.isLt; omega⟩
  (SimpleGraph.edgeBoundary (cc5PoleGraph (W t)) (cc5BlockSlice W S t)).card +
  (SimpleGraph.edgeBoundary (cc5PoleGraph (W b)) (cc5BlockSlice W S b)).card +
  (if decide (cc5Diag (W t) ∈ cc5BlockSlice W S t) !=
      decide (cc5Diag (W b) ∈ cc5BlockSlice W S b) then 1 else 0)

private def juncCost {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (i : Fin (2 * n)) : Nat :=
  ∑ lane : Fin 2,
    if decide ((⟨i, cc5Right (W i) lane⟩ : CC5WordVertex W) ∈ S) !=
       decide ((⟨i + 1, cc5Left (W (i + 1)) lane⟩ : CC5WordVertex W) ∈ S) then 1 else 0

private theorem pc4_col_junc_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (j : Fin n) (hj : j.val + 1 < n) :
    pc4 (colRight4 W S j ^^^ colLeft4 W S ⟨j.val + 1, hj⟩) =
      juncCost W S ⟨j.val, by have := j.isLt; omega⟩ +
      juncCost W S ⟨j.val + n, by have := j.isLt; omega⟩ := by
  have hn_pos : 0 < n := NeZero.pos n
  have h1_lt : 1 < 2 * n := by omega
  have ht_succ : (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * n)) + 1 =
      ⟨j.val + 1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_add, show (1 : Fin (2 * n)).val = 1 from Nat.mod_eq_of_lt h1_lt]
    dsimp only
    exact Nat.mod_eq_of_lt (by omega)
  have hb_succ : (⟨j.val + n, by have := j.isLt; omega⟩ : Fin (2 * n)) + 1 =
      ⟨(j.val + 1) + n, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_add, show (1 : Fin (2 * n)).val = 1 from Nat.mod_eq_of_lt h1_lt]
    dsimp only
    rw [show j.val + n + 1 = (j.val + 1) + n by omega, Nat.mod_eq_of_lt (by omega)]
  unfold colRight4 colLeft4 juncCost
  rw [ht_succ, hb_succ]
  simp only [Fin.sum_univ_two, Fin.isValue, mem_cc5BlockSlice, pc4_xor_bits4]
  omega

private theorem pc4_seam_junc_eq {n : Nat} (hn : 2 ≤ n) (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) :
    let _inst : NeZero n := ⟨by omega⟩
    pc4 (twist4 (colRight4 W S ⟨n - 1, by omega⟩) ^^^ colLeft4 W S ⟨0, by omega⟩) =
      juncCost W S ⟨n - 1, by omega⟩ + juncCost W S ⟨n - 1 + n, by omega⟩ := by
  let _inst : NeZero n := ⟨by omega⟩
  have h1_lt : 1 < 2 * n := by omega
  have ht_succ : (⟨n - 1, by omega⟩ : Fin (2 * n)) + 1 = ⟨0 + n, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_add, show (1 : Fin (2 * n)).val = 1 from Nat.mod_eq_of_lt h1_lt]
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hb_succ : (⟨n - 1 + n, by omega⟩ : Fin (2 * n)) + 1 = ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_add, show (1 : Fin (2 * n)).val = 1 from Nat.mod_eq_of_lt h1_lt]
    dsimp only
    rw [show n - 1 + n + 1 = 2 * n by omega, Nat.mod_self]
  have htw : ∀ a0 a1 a2 a3 : Bool,
      twist4 (bitsBit a0 + 2 * bitsBit a1 + 4 * bitsBit a2 + 8 * bitsBit a3) =
        bitsBit a2 + 2 * bitsBit a3 + 4 * bitsBit a0 + 8 * bitsBit a1 := by
    intro a0 a1 a2 a3
    have b1 : ∀ b, bitsBit b ≤ 1 := fun b => by cases b <;> decide
    have ha := b1 a0; have ha1 := b1 a1; have ha2 := b1 a2; have ha3 := b1 a3
    rw [← twist4Fast_eq _ (by omega)]
    unfold twist4Fast
    omega
  unfold colRight4 colLeft4 juncCost
  dsimp only
  rw [ht_succ, hb_succ, htw, pc4_xor_bits4]
  simp only [Fin.sum_univ_two, Fin.isValue, mem_cc5BlockSlice]
  omega

private theorem cc5_edgeBoundary_split_cols {n : Nat} (hn : 2 ≤ n) (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) :
    let _inst : NeZero n := ⟨by omega⟩
    (SimpleGraph.edgeBoundary (cc5WordGraph W) S).card =
      (∑ j : Fin n, colCost W S j) + (∑ i : Fin (2 * n), juncCost W S i) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  rw [cc5_edge_disjoint_and_split W S]
  have hhalf : ∀ f : Fin (2 * n) → Nat,
      ∑ i : Fin (2 * n), f i =
        (∑ j : Fin n, f ⟨j.val, by have := j.isLt; omega⟩) +
        (∑ j : Fin n, f ⟨j.val + n, by have := j.isLt; omega⟩) := by
    intro f
    have hsum := Fin.sum_univ_add (fun x : Fin (n + n) => f (Fin.cast (by omega) x))
    have heq0 : ∑ i : Fin (2 * n), f i = ∑ x : Fin (n + n), f (Fin.cast (by omega) x) := by
      refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun x => rfl
    rw [heq0, hsum]
    congr 1
    all_goals refine Finset.sum_congr rfl fun j _ => ?_
    all_goals (congr 1; apply Fin.ext; simp)
  have h1 := hhalf (fun i => (SimpleGraph.edgeBoundary (cc5PoleGraph (W i)) (cc5BlockSlice W S i)).card)
  rw [h1]
  have hdiag : (∑ j : Fin n,
      let i : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
      if decide ((⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ S) !=
         decide ((⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ S) then 1 else 0) =
      ∑ j : Fin n,
        let t : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
        let b : Fin (2 * n) := ⟨j.val + n, by have := j.isLt; omega⟩
        if decide (cc5Diag (W t) ∈ cc5BlockSlice W S t) !=
           decide (cc5Diag (W b) ∈ cc5BlockSlice W S b) then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    let t : Fin (2 * n) := ⟨j.val, by omega⟩
    have hopp : cc5Opp t = ⟨j.val + n, by omega⟩ := by
      ext; rw [cc5Opp_val]; dsimp [t]; split_ifs; omega
    change (if decide ((⟨t, cc5Diag (W t)⟩ : CC5WordVertex W) ∈ S) !=
        decide ((⟨cc5Opp t, cc5Diag (W (cc5Opp t))⟩ : CC5WordVertex W) ∈ S) then 1 else 0) = _
    rw [hopp]
    simp only [mem_cc5BlockSlice]
    rfl
  rw [hdiag]
  simp only [colCost, Finset.sum_add_distrib]
  have hjunc_eq : (∑ i : Fin (2 * n), ∑ lane : Fin 2,
      if decide ((⟨i, cc5Right (W i) lane⟩ : CC5WordVertex W) ∈ S) !=
         decide ((⟨i + 1, cc5Left (W (i + 1)) lane⟩ : CC5WordVertex W) ∈ S) then 1 else 0) =
      ∑ i : Fin (2 * n), juncCost W S i := rfl
  rw [hjunc_eq]
  omega

private theorem cc5_len6_dp_sound
    (hpair3 : checkClosedPairGrps (toListG step2G2 8 0 1) (toListG pairedStepG 8 0 1) = true)
    (hring3 : checkTripleRing true (toListG pairedStepG 8 0 1) (toListG pairedStepG 8 0 1) = true)
    (W : Fin (2 * 3) → CC5Letter) (S : Finset (CC5WordVertex W))
    (hS : 3 ≤ S.card) (hC : 3 ≤ (univ \ S).card) :
    5 ≤ (SimpleGraph.edgeBoundary (cc5WordGraph W) S).card := by
  by_contra! h4
  have h4' : (SimpleGraph.edgeBoundary (cc5WordGraph W) S).card ≤ 4 := by omega
  have hsplit := cc5_edgeBoundary_split_cols (by omega : 2 ≤ 3) W S
  let j0 : Fin 3 := ⟨0, by omega⟩
  let j1 : Fin 3 := ⟨1, by omega⟩
  let j2 : Fin 3 := ⟨2, by omega⟩
  have hjunc : (∑ i : Fin (2 * 3), juncCost W S i) =
      (juncCost W S ⟨0, by omega⟩ + juncCost W S ⟨3, by omega⟩) +
      (juncCost W S ⟨1, by omega⟩ + juncCost W S ⟨4, by omega⟩) +
      (juncCost W S ⟨2, by omega⟩ + juncCost W S ⟨5, by omega⟩) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
    rw [show (0 : Fin 6) = ⟨0, by omega⟩ from rfl,
      show Fin.succ (0 : Fin 5) = ⟨1, by omega⟩ from rfl,
      show Fin.succ (Fin.succ (0 : Fin 4)) = ⟨2, by omega⟩ from rfl,
      show Fin.succ (Fin.succ (Fin.succ (0 : Fin 3))) = ⟨3, by omega⟩ from rfl,
      show Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))) = ⟨4, by omega⟩ from rfl,
      show Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))) = ⟨5, by omega⟩ from rfl]
    ring
  have hcol : (∑ j : Fin 3, colCost W S j) = colCost W S j0 + colCost W S j1 + colCost W S j2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
    rw [show (0 : Fin 3) = j0 from rfl,
      show Fin.succ (0 : Fin 2) = j1 from rfl,
      show Fin.succ (Fin.succ (0 : Fin 1)) = j2 from rfl]
    ring
  have hpc01 := pc4_col_junc_eq W S j0 (by dsimp [j0]; omega)
  have hpc12 := pc4_col_junc_eq W S j1 (by dsimp [j1]; omega)
  have hpc20 := pc4_seam_junc_eq (by omega : 2 ≤ 3) W S
  let sS := fun j : Fin 3 => (cc5BlockSlice W S ⟨j.val, by omega⟩).card +
      (cc5BlockSlice W S ⟨j.val + 3, by omega⟩).card
  let sC := fun j : Fin 3 => (univ \ cc5BlockSlice W S ⟨j.val, by omega⟩).card +
      (univ \ cc5BlockSlice W S ⟨j.val + 3, by omega⟩).card
  have hstep0 := col_step_sound W S j0 (by dsimp [colCost] at hcol hsplit; omega)
  have hstep1 := col_step_sound W S j1 (by dsimp [colCost] at hcol hsplit; omega)
  have hstep2 := col_step_sound W S j2 (by dsimp [colCost] at hcol hsplit; omega)
  by_cases h01 : colCost W S j0 + colCost W S j1 + pc4 (colRight4 W S j0 ^^^ colLeft4 W S j1) ≤ 2
  · have h2_01 := composeG2_sound pairedStepG pairedStepG pairedStepG_wf pairedStepG_wf
      (colLeft4 W S j0) (colRight4 W S j0) (min 3 (sS j0)) (min 3 (sC j0))
      (colLeft4 W S j1) (colRight4 W S j1) (min 3 (sS j1)) (min 3 (sC j1))
      (colLeft4_lt _ _ _) (colRight4_lt _ _ _) (colLeft4_lt _ _ _) (colRight4_lt _ _ _)
      (colCost W S j0) (colCost W S j1) hstep0 hstep1 h01
    have hSall : 3 ≤ min 3 (min 3 (sS j0) + min 3 (sS j1)) + min 3 (sS j2) := by
      have hs := card_eq_sum_cc5BlockSlice W S
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
      dsimp [sS, j0, j1, j2] at *
      omega
    have hCall : 3 ≤ min 3 (min 3 (sC j0) + min 3 (sC j1)) + min 3 (sC j2) := by
      have hc := card_compl_eq_sum_cc5BlockSlice W S
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
      dsimp [sC, j0, j1, j2] at *
      omega
    exact checkClosedPairG_sound step2G2 pairedStepG step2G2_wf pairedStepG_wf
      hpair3
      (colLeft4 W S j0) (colRight4 W S j1)
      (min 3 (min 3 (sS j0) + min 3 (sS j1))) (min 3 (min 3 (sC j0) + min 3 (sC j1)))
      (colLeft4 W S j2) (colRight4 W S j2) (min 3 (sS j2)) (min 3 (sC j2))
      (colLeft4_lt _ _ _) (colRight4_lt _ _ _) (colLeft4_lt _ _ _) (colRight4_lt _ _ _)
      hSall hCall
      (colCost W S j0 + colCost W S j1 + pc4 (colRight4 W S j0 ^^^ colLeft4 W S j1))
      (colCost W S j2)
      (by unfold step2G2; exact h2_01) hstep2
      (by
        have q01 : pc4 (colRight4 W S j0 ^^^ colLeft4 W S j1) =
            juncCost W S ⟨0, by omega⟩ + juncCost W S ⟨3, by omega⟩ := hpc01
        have q12 : pc4 (colRight4 W S j1 ^^^ colLeft4 W S j2) =
            juncCost W S ⟨1, by omega⟩ + juncCost W S ⟨4, by omega⟩ := hpc12
        have q20 : pc4 (twist4 (colRight4 W S j2) ^^^ colLeft4 W S j0) =
            juncCost W S ⟨2, by omega⟩ + juncCost W S ⟨5, by omega⟩ := hpc20
        omega)
  · have hSall : 3 ≤ min 3 (sS j2) + min 3 (sS j0) + min 3 (sS j1) := by
      have hs := card_eq_sum_cc5BlockSlice W S
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
      dsimp [sS, j0, j1, j2] at *
      omega
    have hCall : 3 ≤ min 3 (sC j2) + min 3 (sC j0) + min 3 (sC j1) := by
      have hc := card_compl_eq_sum_cc5BlockSlice W S
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
      dsimp [sC, j0, j1, j2] at *
      omega
    exact checkTripleRing_sound true pairedStepG pairedStepG pairedStepG_wf pairedStepG_wf
      hring3
      (colLeft4 W S j2) (colRight4 W S j2) (min 3 (sS j2)) (min 3 (sC j2))
      (colLeft4 W S j0) (colRight4 W S j0) (min 3 (sS j0)) (min 3 (sC j0))
      (colLeft4 W S j1) (colRight4 W S j1) (min 3 (sS j1)) (min 3 (sC j1))
      (colLeft4_lt _ _ _) (colRight4_lt _ _ _)
      (colLeft4_lt _ _ _) (colRight4_lt _ _ _)
      (colLeft4_lt _ _ _) (colRight4_lt _ _ _)
      hSall hCall (colCost W S j2) (colCost W S j0) (colCost W S j1)
      hstep2 hstep0 hstep1
      (by
        simp only [↓reduceIte]
        have q01 : pc4 (colRight4 W S j0 ^^^ colLeft4 W S j1) =
            juncCost W S ⟨0, by omega⟩ + juncCost W S ⟨3, by omega⟩ := hpc01
        have q12 : pc4 (colRight4 W S j1 ^^^ colLeft4 W S j2) =
            juncCost W S ⟨1, by omega⟩ + juncCost W S ⟨4, by omega⟩ := hpc12
        have q20 : pc4 (twist4 (colRight4 W S j2) ^^^ colLeft4 W S j0) =
            juncCost W S ⟨2, by omega⟩ + juncCost W S ⟨5, by omega⟩ := hpc20
        omega)
      (by
        simp only [↓reduceIte]
        have q01 : pc4 (colRight4 W S j0 ^^^ colLeft4 W S j1) =
            juncCost W S ⟨0, by omega⟩ + juncCost W S ⟨3, by omega⟩ := hpc01
        have q12 : pc4 (colRight4 W S j1 ^^^ colLeft4 W S j2) =
            juncCost W S ⟨1, by omega⟩ + juncCost W S ⟨4, by omega⟩ := hpc12
        have q20 : pc4 (twist4 (colRight4 W S j2) ^^^ colLeft4 W S j0) =
            juncCost W S ⟨2, by omega⟩ + juncCost W S ⟨5, by omega⟩ := hpc20
        omega)

/-- Length-`6` circular `D(W)` graphs are cyclically `5`-edge-connected. -/
theorem cc5_len6_cyclicallyAtLeast_five
    (hpair3 : checkClosedPairGrps (toListG step2G2 8 0 1) (toListG pairedStepG 8 0 1) = true)
    (hring3 : checkTripleRing true (toListG pairedStepG 8 0 1) (toListG pairedStepG 8 0 1) = true)
    (W : Fin (2 * 3) → CC5Letter) :
    (cc5WordGraph W).CyclicallyAtLeast 5 := by
  intro S hS
  have hS3 : 3 ≤ S.card := by
    by_contra hlt
    exact SnarkBounds.not_cyclicShore_of_card_le_two _ S (by omega) hS.2.2.1
  have hC3 : 3 ≤ (univ \ S).card := by
    by_contra hlt
    exact SnarkBounds.not_cyclicShore_of_card_le_two _ (univ \ S) (by omega) hS.2.2.2
  exact cc5_len6_dp_sound hpair3 hring3 W S hS3 hC3

end SnarkBounds.DefectRatio
