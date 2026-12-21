module

public import SnarkBounds.CC5DilutionCutState
public import SnarkBounds.CC5DilutionColumnIndex
public import Cubic.Basic
public import SnarkBounds.CC5CutReflect

@[expose] public section


/-!
# Internal boundary of a dilution column as a pole cut

For a column `c` and a side `s`, the internal boundary edges of `X` on that side
are the local edges of the column graph crossing the shore `{u | ⟨c, s, u⟩ ∈ X}`.
Their number is the pole cut `cutUpTo` of the side mask (`CC5MixedPole`).
-/

namespace SnarkBounds
namespace CC5DilutionInternalCount

open Finset SimpleGraph SnarkBounds.CC5MixedPole SnarkBounds.CC5DilutionColumnIndex

open scoped Classical

variable {x y t : Nat}

/-- Joining edges either join distinct columns or are rungs (distinct sides). -/
theorem joining_col_or_side_ne (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (a b : CC5DilutionVertex x y t) (h : cc5DilutionJoiningRel x y t a b) :
    a.1 ≠ b.1 ∨ a.2.1 ≠ b.2.1 := by
  obtain ⟨i, hcase⟩ := h
  have hne := d5cNext_ne_proved x y t hx ht i
  dsimp only at hcase
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (fun h => CC5Side.noConfusion h)
  · exact Or.inr (fun h => CC5Side.noConfusion h)
  all_goals first
    | exact Or.inl (fun h => hne h)
    | exact Or.inl (fun h => hne h.symm)

/-- Adjacency of two vertices of the same column and side is adjacency of their
local vertices. -/
theorem adj_same_iff (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side)
    (u v : cc5DilutionLocalVertex (cc5DilutionWord x y t c)) :
    (cc5DilutionGraph x y t).Adj ⟨c, s, u⟩ ⟨c, s, v⟩ ↔
      (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).Adj u v := by
  rw [cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, hR⟩
    rcases hR with (hI | hJ) | (hI | hJ)
    · obtain ⟨i, side', u', v', ha, hb, hadj⟩ := hI
      cases ha
      cases hb
      exact hadj
    · exfalso
      rcases joining_col_or_side_ne hx ht _ _ hJ with h | h <;> exact h rfl
    · obtain ⟨i, side', u', v', hb, ha, hadj⟩ := hI
      cases ha
      cases hb
      exact hadj.symm
    · exfalso
      rcases joining_col_or_side_ne hx ht _ _ hJ with h | h <;> exact h rfl
  · intro hadj
    refine ⟨fun h => hadj.ne ((cc5DilutionLocalEmbedding x y t c s).injective h), Or.inl (Or.inl ?_)⟩
    exact ⟨c, s, u, v, rfl, rfl, hadj⟩


/-! ### Masks of pole subsets -/

/-- Every predicate on `ℕ` below `n` is the bit pattern of some mask. -/
theorem exists_mask (n : Nat) (P : Nat → Prop) :
    ∃ m : Nat, ∀ j, m.testBit j = decide (j < n ∧ P j) := by
  induction n with
  | zero => exact ⟨0, fun j => by simp⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    by_cases hPn : P n
    · refine ⟨m ||| 2 ^ n, fun j => ?_⟩
      rw [Nat.testBit_or, hm, Nat.testBit_two_pow]
      by_cases hjn : j = n
      · subst hjn
        simp [hPn]
      · have h1 : (j < n + 1) ↔ (j < n) := by omega
        have h2 : (n = j) ↔ False := ⟨fun h => hjn h.symm, False.elim⟩
        simp [h1, h2]
    · refine ⟨m, fun j => ?_⟩
      rw [hm]
      by_cases hjn : j = n
      · subst hjn
        simp [hPn]
      · have h1 : (j < n + 1) ↔ (j < n) := by omega
        simp [h1]

/-- The shore of column `c` on side `s`: the local vertices of that side in `X`,
read as pole indices. -/
def colPred (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side) (j : Nat) : Prop :=
  ∃ u : cc5DilutionLocalVertex (cc5DilutionWord x y t c),
    locIdx (cc5DilutionWord x y t c) u = j ∧ (⟨c, s, u⟩ : CC5DilutionVertex x y t) ∈ X

/-! ### Local edges and the side image -/

/-- Local edges of column `c`. -/
noncomputable def locE (c : Fin (cc5DilutionColumnCount x y t)) :
    Finset (Sym2 (cc5DilutionLocalVertex (cc5DilutionWord x y t c))) :=
  (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).edgeFinset

/-- Global edges of column `c` on side `s`. -/
noncomputable def sideImg (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  (locE c).image (Sym2.map (fun u => (⟨c, s, u⟩ : CC5DilutionVertex x y t)))

theorem sideImg_disjoint (c : Fin (cc5DilutionColumnCount x y t)) :
    Disjoint (sideImg c .A) (sideImg c .B) := by
  rw [Finset.disjoint_left]
  intro e hA hB
  obtain ⟨e1, -, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨e2, -, h⟩ := Finset.mem_image.mp hB
  induction e1 using Sym2.ind with
  | h a b =>
    induction e2 using Sym2.ind with
    | h a' b' =>
      simp only [Sym2.map_mk] at h
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact CC5Side.noConfusion (cc5DilutionSide_eq_of_eq h1)
      · exact CC5Side.noConfusion (cc5DilutionSide_eq_of_eq h1)

/-- The internal boundary of column `c` is the union of its two side images. -/
theorem internal_eq_union (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t))
    (X : Finset (CC5DilutionVertex x y t)) :
    d5cBndInternal x y t c X =
      (sideImg c .A).filter (fun e => e ∈ SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X) ∪
      (sideImg c .B).filter (fun e => e ∈ SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X) := by
  ext e
  rw [d5cBndInternal_mem_proved, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hb, hi⟩
    rw [d5cInternalSet_mem_proved] at hi
    obtain ⟨hE, side, u, v, rfl⟩ := hi
    have hadj := (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp hE)
    have hl := (adj_same_iff hx ht c side u v).mp hadj
    have hloc : s(u, v) ∈ locE c :=
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hl)
    cases side
    · exact Or.inl ⟨Finset.mem_image.mpr ⟨s(u, v), hloc, rfl⟩, hb⟩
    · exact Or.inr ⟨Finset.mem_image.mpr ⟨s(u, v), hloc, rfl⟩, hb⟩
  · rintro (⟨hI, hb⟩ | ⟨hI, hb⟩)
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hI
      induction e' using Sym2.ind with
      | h u v =>
        have hl : (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).Adj u v :=
          (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he')
        have hG := (adj_same_iff hx ht c .A u v).mpr hl
        have hE : s((⟨c, .A, u⟩ : CC5DilutionVertex x y t), ⟨c, .A, v⟩) ∈
            (cc5DilutionGraph x y t).edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hG)
        refine ⟨hb, ?_⟩
        rw [d5cInternalSet_mem_proved]
        exact ⟨hE, .A, u, v, rfl⟩
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hI
      induction e' using Sym2.ind with
      | h u v =>
        have hl : (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).Adj u v :=
          (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he')
        have hG := (adj_same_iff hx ht c .B u v).mpr hl
        have hE : s((⟨c, .B, u⟩ : CC5DilutionVertex x y t), ⟨c, .B, v⟩) ∈
            (cc5DilutionGraph x y t).edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hG)
        refine ⟨hb, ?_⟩
        rw [d5cInternalSet_mem_proved]
        exact ⟨hE, .B, u, v, rfl⟩


/-! ### Crossing counts -/

/-- Crossing of a local edge for the shore `X` of side `s` of column `c`. -/
def crossLoc (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side) :
    Sym2 (cc5DilutionLocalVertex (cc5DilutionWord x y t c)) → Prop :=
  Sym2.lift ⟨fun u v => ((⟨c, s, u⟩ : CC5DilutionVertex x y t) ∈ X) ≠
      ((⟨c, s, v⟩ : CC5DilutionVertex x y t) ∈ X),
    fun _ _ => propext ⟨Ne.symm, Ne.symm⟩⟩

/-- Crossing of a pole-index edge for a mask. -/
def crossNat (m : Nat) : Sym2 Nat → Prop :=
  Sym2.lift ⟨fun i j => m.testBit i ≠ m.testBit j, fun _ _ => propext ⟨Ne.symm, Ne.symm⟩⟩

theorem ne_decide_iff (A B : Prop) [Decidable A] [Decidable B] :
    (A ≠ B) ↔ (decide A ≠ decide B) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem card_cross_list (P : Pole) (m : Nat)
    (hlt : ∀ p ∈ P.edges, p.1 < P.n ∧ p.2 < P.n)
    (hnd : (P.edges.map (fun p => s(p.1, p.2))).Nodup) :
    (((P.edges.map (fun p => s(p.1, p.2))).toFinset).filter (crossNat m)).card =
      cutUpTo P P.n m := by
  have hset : ((P.edges.map (fun p => s(p.1, p.2))).toFinset).filter (crossNat m) =
      ((P.edges.filter (fun p => m.testBit p.1 != m.testBit p.2)).map
        (fun p => s(p.1, p.2))).toFinset := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_filter, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hc⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      simp only [crossNat, Sym2.lift_mk] at hc
      simpa using hc
    · rintro ⟨p, ⟨hp, hc⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      simp only [crossNat, Sym2.lift_mk]
      simpa using hc
  have hsub : List.Sublist ((P.edges.filter (fun p => m.testBit p.1 != m.testBit p.2)).map
      (fun p => s(p.1, p.2))) (P.edges.map (fun p => s(p.1, p.2))) :=
    (List.filter_sublist).map _
  have hnd' := hnd.sublist hsub
  rw [hset, List.toFinset_card_of_nodup hnd', List.length_map]
  unfold cutUpTo
  rw [List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  have h1 := hlt p hp
  have : decide (max p.1 p.2 < P.n) = true := by
    simp only [decide_eq_true_eq]
    omega
  rw [this, Bool.true_and]


theorem pole_edges_lt (k : CC5DilutionKind) :
    ∀ p ∈ (pole (kb k)).edges, p.1 < (pole (kb k)).n ∧ p.2 < (pole (kb k)).n := by
  cases k with
  | active => exact poleA_edges_lt
  | neutral => exact poleN_edges_lt

theorem pole_nodup (k : CC5DilutionKind) :
    ((pole (kb k)).edges.map (fun p => s(p.1, p.2))).Nodup := by
  cases k with
  | active => exact poleA_nodup
  | neutral => exact poleN_nodup

theorem colPred_locIdx (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side)
    (u : cc5DilutionLocalVertex (cc5DilutionWord x y t c)) :
    colPred X c s (locIdx _ u) ↔ (⟨c, s, u⟩ : CC5DilutionVertex x y t) ∈ X := by
  constructor
  · rintro ⟨u', hu', hX⟩
    have hu := locIdx_injective _ hu'
    subst hu
    exact hX
  · intro h
    exact ⟨u, rfl, h⟩

theorem testBit_locIdx (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side) (m : Nat)
    (hm : ∀ j, m.testBit j = decide (j < (pole (kb (cc5DilutionWord x y t c))).n ∧
      colPred X c s j))
    (u : cc5DilutionLocalVertex (cc5DilutionWord x y t c)) :
    m.testBit (locIdx _ u) = decide ((⟨c, s, u⟩ : CC5DilutionVertex x y t) ∈ X) := by
  rw [hm]
  have hlt : locIdx _ u < (pole (kb (cc5DilutionWord x y t c))).n := by
    rw [kb_pole_n]
    exact locIdx_lt _ u
  exact decide_eq_decide.mpr ⟨fun h => (colPred_locIdx X c s u).mp h.2,
    fun h => ⟨hlt, (colPred_locIdx X c s u).mpr h⟩⟩

theorem crossNat_map (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side) (m : Nat)
    (hm : ∀ j, m.testBit j = decide (j < (pole (kb (cc5DilutionWord x y t c))).n ∧
      colPred X c s j))
    (e : Sym2 (cc5DilutionLocalVertex (cc5DilutionWord x y t c))) :
    crossNat m (Sym2.map (locIdx _) e) ↔ crossLoc X c s e := by
  induction e using Sym2.ind with
  | h u v =>
    rw [Sym2.map_mk]
    simp only [crossNat, crossLoc, Sym2.lift_mk]
    rw [testBit_locIdx X c s m hm u, testBit_locIdx X c s m hm v]
    exact (ne_decide_iff ((⟨c, s, u⟩ : CC5DilutionVertex x y t) ∈ X)
      ((⟨c, s, v⟩ : CC5DilutionVertex x y t) ∈ X)).symm

/-- Crossing of a local edge on its boundary. -/
theorem bd_iff (hx : 0 < x) (ht : 0 < t) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side)
    (X : Finset (CC5DilutionVertex x y t))
    (e : Sym2 (cc5DilutionLocalVertex (cc5DilutionWord x y t c)))
    (he : e ∈ locE c) :
    Sym2.map (fun u => (⟨c, s, u⟩ : CC5DilutionVertex x y t)) e ∈
      SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X ↔ crossLoc X c s e := by
  induction e using Sym2.ind with
  | h u v =>
    have hl := (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he)
    have hG := (adj_same_iff hx ht c s u v).mpr hl
    have hE : s((⟨c, s, u⟩ : CC5DilutionVertex x y t), ⟨c, s, v⟩) ∈
        (cc5DilutionGraph x y t).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hG)
    rw [Sym2.map_mk, d5cSBoundary_of_edge_proved x y t _ _ _ X hE rfl]
    rfl

theorem card_filter_side (hx : 0 < x) (ht : 0 < t) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side)
    (X : Finset (CC5DilutionVertex x y t)) :
    ((sideImg c s).filter (fun e => e ∈ SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X)).card =
      ((locE c).filter (crossLoc X c s)).card := by
  have himg : (sideImg c s).filter (fun e => e ∈ SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X) =
      ((locE c).filter (crossLoc X c s)).image
        (Sym2.map (fun u => (⟨c, s, u⟩ : CC5DilutionVertex x y t))) := by
    ext e
    simp only [sideImg, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e', he', rfl⟩, hb⟩
      exact ⟨e', ⟨he', (bd_iff hx ht c s X e' he').mp hb⟩, rfl⟩
    · rintro ⟨e', ⟨he', hc⟩, rfl⟩
      exact ⟨⟨e', he', rfl⟩, (bd_iff hx ht c s X e' he').mpr hc⟩
  have hinj : Function.Injective
      (Sym2.map (fun u => (⟨c, s, u⟩ : CC5DilutionVertex x y t))) :=
    Sym2.map.injective (fun a b h => (cc5DilutionLocalEmbedding x y t c s).injective h)
  rw [himg, Finset.card_image_of_injective _ hinj]

theorem card_crossLoc (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side) (m : Nat)
    (hm : ∀ j, m.testBit j = decide ((j < (pole (kb (cc5DilutionWord x y t c))).n) ∧
      colPred X c s j)) :
    ((locE c).filter (crossLoc X c s)).card =
      cutUpTo (pole (kb (cc5DilutionWord x y t c))) (pole (kb (cc5DilutionWord x y t c))).n m := by
  have hψ : Function.Injective
      (Sym2.map (locIdx (cc5DilutionWord x y t c))) :=
    Sym2.map.injective (locIdx_injective _)
  rw [← Finset.card_image_of_injective _ hψ]
  have himg : ((locE c).filter (crossLoc X c s)).image
      (Sym2.map (locIdx (cc5DilutionWord x y t c))) =
      ((((pole (kb (cc5DilutionWord x y t c))).edges.map (fun p => s(p.1, p.2))).toFinset).filter
        (crossNat m)) := by
    ext e
    induction e using Sym2.ind with
    | h i j =>
      simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨e', ⟨he', hc⟩, hpe⟩
        induction e' using Sym2.ind with
        | h u v =>
          have hl := (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he')
          obtain ⟨p, hp, hpeq⟩ := (localAdj_iff (cc5DilutionWord x y t c) u v).mp hl
          refine ⟨⟨p, hp, ?_⟩, ?_⟩
          · rw [← hpeq]
            exact hpe
          · rw [← hpe]
            exact (crossNat_map X c s m hm _).mpr hc
      · rintro ⟨⟨p, hp, hpe⟩, hc⟩
        have hb1 := pole_edges_lt (cc5DilutionWord x y t c) p hp
        obtain ⟨u, hu⟩ := exists_locIdx (cc5DilutionWord x y t c) p.1 (by
          rw [← kb_pole_n]; exact hb1.1)
        obtain ⟨v, hv⟩ := exists_locIdx (cc5DilutionWord x y t c) p.2 (by
          rw [← kb_pole_n]; exact hb1.2)
        have hl : (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).Adj u v :=
          (localAdj_iff (cc5DilutionWord x y t c) u v).mpr ⟨p, hp, by rw [hu, hv]⟩
        have hmap : Sym2.map (locIdx (cc5DilutionWord x y t c)) s(u, v) = s(i, j) := by
          rw [Sym2.map_mk, hu, hv]
          exact hpe
        refine ⟨s(u, v), ⟨?_, ?_⟩, hmap⟩
        · exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hl)
        · exact (crossNat_map X c s m hm s(u, v)).mp (by rw [hmap]; exact hc)
  rw [himg, card_cross_list (pole (kb (cc5DilutionWord x y t c)))  m
    (pole_edges_lt _) (pole_nodup _)]

theorem internal_card_col (hx : 0 < x) (ht : 0 < t) [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (X : Finset (CC5DilutionVertex x y t))
    (mA mB : Nat)
    (hA : ∀ j, mA.testBit j = decide ((j < (pole (kb (cc5DilutionWord x y t c))).n) ∧
      colPred X c .A j))
    (hB : ∀ j, mB.testBit j = decide ((j < (pole (kb (cc5DilutionWord x y t c))).n) ∧
      colPred X c .B j)) :
    (d5cBndInternal x y t c X).card =
      cutUpTo (pole (kb (cc5DilutionWord x y t c))) (pole (kb (cc5DilutionWord x y t c))).n mA +
      cutUpTo (pole (kb (cc5DilutionWord x y t c))) (pole (kb (cc5DilutionWord x y t c))).n mB := by
  rw [internal_eq_union hx ht c X,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (sideImg_disjoint c)),
    card_filter_side hx ht c .A X, card_filter_side hx ht c .B X,
    card_crossLoc X c .A mA hA, card_crossLoc X c .B mB hB]

end CC5DilutionInternalCount
end SnarkBounds
