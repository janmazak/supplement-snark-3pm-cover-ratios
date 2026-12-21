module

public import SnarkBounds.CC4SevenChargeCover
public import SnarkBounds.CC4SevenChargeWords
public import SnarkBounds.CC4SevenQTripleAll
public import SnarkBounds.CC4SevenNTriple
public import Cubic.Matching.External.Edmonds

@[expose] public section


/-!
# Block-local data of a perfect matching

For a word `W` and a position `i`, the internal edges of the pole at `i` are the local edges
`locE W i k`, `k < nInt (W i)`.  For a perfect matching `M` of `G(W)` the bit word
`blockWord W i M` records which local edges lie in `M`.  This module proves:

* `vertex_count`: at every vertex `a` of the pole at `i`, the number of internal `M`-edges at
  `a` plus the indicator that the junction edge at `a` (if `a` is a terminal) lies in `M`
  equals one (a nonterminal has no junction, so its internal count is one);
* the count of the vertex constraint table is the count of `M`-edges at `a`, so the bit word
  satisfies every vertex constraint of its letter (`blockWord_valid`).
-/

namespace SnarkBounds.CC4SevenCharge

open SimpleGraph Finset SnarkBounds.CC4SevenChargeWords SnarkBounds.CC4SevenBits

variable {n : Nat}

/-- The `k`-th internal edge of position `i`, as an edge of the circular word. -/
def locE (W : Fin n → CC4SevenLetter) (i : Fin n) (k : Nat) :
    Sym2 (FourPoleWordVertex cc4SevenPole W) :=
  s(⟨i, vtx (W i) (endA (W i) k)⟩, ⟨i, vtx (W i) (endB (W i) k)⟩)

theorem locE_mem (W : Fin n → CC4SevenLetter) (i : Fin n) (k : Nat) (hk : k < nInt (W i)) :
    locE W i k ∈ fourPoleInternalEdges cc4SevenPole W i := by
  unfold fourPoleInternalEdges
  rw [Finset.mem_image]
  refine ⟨s(vtx (W i) (endA (W i) k), vtx (W i) (endB (W i) k)), edge_mem (W i) k hk, ?_⟩
  rw [Sym2.map_mk]
  rfl

theorem internal_eq_locE (W : Fin n → CC4SevenLetter) (i : Fin n)
    (e : Sym2 (FourPoleWordVertex cc4SevenPole W))
    (he : e ∈ fourPoleInternalEdges cc4SevenPole W i) :
    ∃ k, k < nInt (W i) ∧ e = locE W i k := by
  unfold fourPoleInternalEdges at he
  rw [Finset.mem_image] at he
  obtain ⟨e0, he0, rfl⟩ := he
  obtain ⟨k, hk, hke⟩ := edge_cover (W i) e0 he0
  refine ⟨k, hk, ?_⟩
  subst hke
  rw [Sym2.map_mk]
  rfl

theorem locE_inj (W : Fin n → CC4SevenLetter) (i : Fin n) (j k : Nat) (hj : j < nInt (W i))
    (hk : k < nInt (W i)) (h : locE W i j = locE W i k) : j = k := by
  unfold locE at h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply edge_inj (W i) j k hj hk
    rw [wv_snd_eq h1, wv_snd_eq h2]
  · apply edge_inj (W i) j k hj hk
    rw [wv_snd_eq h1, wv_snd_eq h2, Sym2.eq_swap]

theorem mem_locE_vertex (W : Fin n → CC4SevenLetter) (i : Fin n) (a : Nat) (ha : a < nVert (W i))
    (k : Nat) (hk : k < nInt (W i)) :
    (⟨i, vtx (W i) a⟩ : FourPoleWordVertex cc4SevenPole W) ∈ locE W i k ↔
      (a = endA (W i) k ∨ a = endB (W i) k) := by
  unfold locE
  rw [Sym2.mem_iff]
  have hA := (endA_lt (W i) k hk).1
  have hB := (endA_lt (W i) k hk).2
  constructor
  · rintro (h | h)
    · left
      have h' := congrArg (lab (W i)) (wv_snd_eq h)
      rwa [lab_vtx _ _ ha, lab_vtx _ _ hA] at h'
    · right
      have h' := congrArg (lab (W i)) (wv_snd_eq h)
      rwa [lab_vtx _ _ ha, lab_vtx _ _ hB] at h'
  · rintro (h | h)
    · left; subst h; rfl
    · right; subst h; rfl

/-- The number of internal local edges of `M` at the label `a` of position `i`. -/
def cntSet (W : Fin n → CC4SevenLetter) (i : Fin n) (a : Nat)
    (M : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W))) : Nat :=
  ((range (nInt (W i))).filter (fun k =>
    (a = endA (W i) k ∨ a = endB (W i) k) ∧ locE W i k ∈ M)).card

theorem card_internal_filter (W : Fin n → CC4SevenLetter) (i : Fin n) (a : Nat)
    (ha : a < nVert (W i)) (M : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W))) :
    (M.filter (fun e => (⟨i, vtx (W i) a⟩ : FourPoleWordVertex cc4SevenPole W) ∈ e ∧
      e ∈ fourPoleInternalEdges cc4SevenPole W i)).card = cntSet W i a M := by
  have himg : M.filter (fun e => (⟨i, vtx (W i) a⟩ : FourPoleWordVertex cc4SevenPole W) ∈ e ∧
      e ∈ fourPoleInternalEdges cc4SevenPole W i) =
      ((range (nInt (W i))).filter (fun k =>
        (a = endA (W i) k ∨ a = endB (W i) k) ∧ locE W i k ∈ M)).image (locE W i) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨heM, hv, hint⟩
      obtain ⟨k, hk, rfl⟩ := internal_eq_locE W i e hint
      exact ⟨k, ⟨hk, ((mem_locE_vertex W i a ha k hk).1 hv), heM⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hak, hkM⟩, rfl⟩
      exact ⟨hkM, (mem_locE_vertex W i a ha k hk).2 hak, locE_mem W i k hk⟩
  unfold cntSet
  rw [himg, Finset.card_image_of_injOn]
  intro j hj k hk' hjk
  have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
  have hk'' := Finset.mem_filter.mp (Finset.mem_coe.mp hk')
  exact locE_inj W i j k (Finset.mem_range.mp hj'.1) (Finset.mem_range.mp hk''.1) hjk

/-! ## Terminal labels and junction membership -/

theorem leftLab_inj (L : CC4SevenLetter) (a b : Fin 2) (h : leftLab L a = leftLab L b) : a = b := by
  cases L <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

theorem cc4Seven_left_inj (L : CC4SevenLetter) : Function.Injective (cc4SevenPole L).left := by
  intro a b h
  have h2 := congrArg (lab L) h
  rw [cc4SevenPole_left, cc4SevenPole_left, lab_vtx L _ (leftLab_lt L a),
    lab_vtx L _ (leftLab_lt L b)] at h2
  exact leftLab_inj L a b h2

theorem label_of_right (L : CC4SevenLetter) (a : Nat) (ha : a < nVert L) (ℓ : Fin 2)
    (h : vtx L a = (cc4SevenPole L).right ℓ) : a = rightLab L ℓ := by
  have h2 := congrArg (lab L) h
  rw [cc4SevenPole_right, lab_vtx L a ha, lab_vtx L _ (rightLab_lt L ℓ)] at h2
  exact h2

theorem label_of_left (L : CC4SevenLetter) (a : Nat) (ha : a < nVert L) (ℓ : Fin 2)
    (h : vtx L a = (cc4SevenPole L).left ℓ) : a = leftLab L ℓ := by
  have h2 := congrArg (lab L) h
  rw [cc4SevenPole_left, lab_vtx L a ha, lab_vtx L _ (leftLab_lt L ℓ)] at h2
  exact h2

theorem mem_junction_right [NeZero n] (W : Fin n → CC4SevenLetter) (i : Fin n) (ℓ : Fin 2) :
    (⟨i, (cc4SevenPole (W i)).right ℓ⟩ : FourPoleWordVertex cc4SevenPole W) ∈ junctionAt W i ℓ :=
  Sym2.mem_mk_left _ _

theorem mem_junction_left [NeZero n] (W : Fin n → CC4SevenLetter) (j i : Fin n)
    (hji : finNext n j = i) (ℓ : Fin 2) :
    (⟨i, (cc4SevenPole (W i)).left ℓ⟩ : FourPoleWordVertex cc4SevenPole W) ∈ junctionAt W j ℓ := by
  subst hji
  exact Sym2.mem_mk_right _ _

theorem junctionAt_not_internal_other [NeZero n] (W : Fin n → CC4SevenLetter)
    (j i : Fin n) (hji : j ≠ i) (ℓ : Fin 2) :
    junctionAt W j ℓ ∉ fourPoleInternalEdges cc4SevenPole W i := by
  intro h
  obtain ⟨u, v, he⟩ := internal_repr W i _ h
  unfold junctionAt at he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hji (wv_fst h1)

/-! ## The vertex identity -/

/-- At every vertex of position `i`, the internal `M`-count and the junction indicator sum to one.
This is the local form of the perfect-matching condition. -/
theorem vertex_count [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter)
    (M : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W)) (i : Fin n) (a : Nat)
    (ha : a < nVert (W i)) :
    (∀ ℓ, a = leftLab (W i) ℓ →
        cntSet W i a M.val + (if junctionAt W (fourPoleClosure_finPrev n i) ℓ ∈ M.val then 1 else 0) = 1) ∧
    (∀ ℓ, a = rightLab (W i) ℓ →
        cntSet W i a M.val + (if junctionAt W i ℓ ∈ M.val then 1 else 0) = 1) ∧
    ((∀ ℓ, a ≠ leftLab (W i) ℓ ∧ a ≠ rightLab (W i) ℓ) → cntSet W i a M.val = 1) ∧
    cntSet W i a M.val ≤ 1 := by
  have hcard : (M.val.filter (fun e => (⟨i, vtx (W i) a⟩ : FourPoleWordVertex cc4SevenPole W) ∈ e)).card = 1 :=
    M.property.2 _
  obtain ⟨e0, hP⟩ := Finset.card_eq_one.mp hcard
  have hkey : ∀ e, e ∈ M.val → (⟨i, vtx (W i) a⟩ : FourPoleWordVertex cc4SevenPole W) ∈ e → e = e0 := by
    intro e he hve
    have : e ∈ M.val.filter (fun e => (⟨i, vtx (W i) a⟩ : FourPoleWordVertex cc4SevenPole W) ∈ e) :=
      Finset.mem_filter.mpr ⟨he, hve⟩
    rw [hP, Finset.mem_singleton] at this
    exact this
  have he0 : e0 ∈ M.val.filter (fun e => (⟨i, vtx (W i) a⟩ : FourPoleWordVertex cc4SevenPole W) ∈ e) := by
    rw [hP]; exact Finset.mem_singleton_self e0
  obtain ⟨he0M, hv0⟩ := Finset.mem_filter.mp he0
  have he0E : e0 ∈ (fourPoleCircularGraph cc4SevenPole W).edgeFinset := M.property.1 he0M
  have hcnt : cntSet W i a M.val =
      if e0 ∈ fourPoleInternalEdges cc4SevenPole W i then 1 else 0 := by
    rw [← card_internal_filter W i a ha M.val]
    have hfl : M.val.filter (fun e => (⟨i, vtx (W i) a⟩ : FourPoleWordVertex cc4SevenPole W) ∈ e ∧
        e ∈ fourPoleInternalEdges cc4SevenPole W i) =
        ({e0} : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W))).filter
          (fun e => e ∈ fourPoleInternalEdges cc4SevenPole W i) := by
      rw [← hP, Finset.filter_filter]
    rw [hfl, Finset.filter_singleton]
    split_ifs <;> simp
  have hcases := edge_at_vertex hn2 W i (vtx (W i) a) e0 he0E hv0
  have hfin : fourPoleClosure_finPrev n i ≠ i := fourPoleClosure_finPrev_ne_self hn2 i
  have hvR : ∀ ℓ, a = rightLab (W i) ℓ →
      cntSet W i a M.val + (if junctionAt W i ℓ ∈ M.val then 1 else 0) = 1 := by
    intro ℓ hℓ
    have hz : vtx (W i) a = (cc4SevenPole (W i)).right ℓ := by rw [hℓ, cc4SevenPole_right]
    rcases hcases with hint | ⟨ℓ', hz', he'⟩ | ⟨ℓ', hz', he'⟩
    · have hJ : junctionAt W i ℓ ∉ M.val := by
        intro hJM
        have heq := hkey _ hJM (by rw [hz]; exact mem_junction_right W i ℓ)
        rw [← heq] at hint
        exact junctionAt_not_internal hn2 W i ℓ hint
      rw [ite_eq_right hJ, add_zero, hcnt, ite_eq_left hint]
    · have hℓℓ : ℓ' = ℓ := cc4Seven_right_inj (W i) (hz'.symm.trans hz)
      subst hℓℓ
      have hJM : junctionAt W i ℓ' ∈ M.val := by rw [← he']; exact he0M
      have hni : e0 ∉ fourPoleInternalEdges cc4SevenPole W i := by
        rw [he']; exact junctionAt_not_internal hn2 W i ℓ'
      rw [hcnt, ite_eq_right hni, ite_eq_left hJM]
    · exact absurd (hz'.symm.trans hz) (cc4Seven_left_ne_right (W i) ℓ' ℓ)
  have hvL : ∀ ℓ, a = leftLab (W i) ℓ →
      cntSet W i a M.val + (if junctionAt W (fourPoleClosure_finPrev n i) ℓ ∈ M.val then 1 else 0) = 1 := by
    intro ℓ hℓ
    have hz : vtx (W i) a = (cc4SevenPole (W i)).left ℓ := by rw [hℓ, cc4SevenPole_left]
    rcases hcases with hint | ⟨ℓ', hz', he'⟩ | ⟨ℓ', hz', he'⟩
    · have hJ : junctionAt W (fourPoleClosure_finPrev n i) ℓ ∉ M.val := by
        intro hJM
        have heq := hkey _ hJM (by
          rw [hz]; exact mem_junction_left W (fourPoleClosure_finPrev n i) i
            (fourPoleClosure_finNext_finPrev n i) ℓ)
        rw [← heq] at hint
        exact junctionAt_not_internal_other W _ i hfin ℓ hint
      rw [ite_eq_right hJ, add_zero, hcnt, ite_eq_left hint]
    · exact absurd (hz.symm.trans hz') (cc4Seven_left_ne_right (W i) ℓ ℓ')
    · have hℓℓ : ℓ' = ℓ := cc4Seven_left_inj (W i) (hz'.symm.trans hz)
      subst hℓℓ
      have hJM : junctionAt W (fourPoleClosure_finPrev n i) ℓ' ∈ M.val := by rw [← he']; exact he0M
      have hni : e0 ∉ fourPoleInternalEdges cc4SevenPole W i := by
        rw [he']; exact junctionAt_not_internal_other W _ i hfin ℓ'
      rw [hcnt, ite_eq_right hni, ite_eq_left hJM]
  have hvN : (∀ ℓ, a ≠ leftLab (W i) ℓ ∧ a ≠ rightLab (W i) ℓ) → cntSet W i a M.val = 1 := by
    intro hnt
    rcases hcases with hint | ⟨ℓ', hz', _⟩ | ⟨ℓ', hz', _⟩
    · rw [hcnt, ite_eq_left hint]
    · exact absurd (label_of_right (W i) a ha ℓ' hz') (hnt ℓ').2
    · exact absurd (label_of_left (W i) a ha ℓ' hz') (hnt ℓ').1
  refine ⟨hvL, hvR, hvN, ?_⟩
  rw [hcnt]
  split_ifs <;> omega

/-! ## Bit words of the blocks -/

/-- The bit word of a finite edge set at position `i`: bit `k` is set iff the `k`-th internal
edge lies in the set. -/
def blockWord (W : Fin n → CC4SevenLetter) (i : Fin n)
    (M : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W))) : Nat :=
  bitWord (fun k => decide (locE W i k ∈ M)) (nInt (W i))

theorem cntB_blockWord_eq (W : Fin n → CC4SevenLetter) (i : Fin n) (a : Nat) (ha : a < nVert (W i))
    (M : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W))) :
    cntB (blockWord W i M) ((consOf (W i)).getD a ([], true)).1 = cntSet W i a M := by
  obtain ⟨hnd, hlt, hinc⟩ := consOf_facts (W i) a ha
  unfold cntB blockWord
  simp only [testBit_bitWord]
  have h1 : ((consOf (W i)).getD a ([], true)).1.countP
      (fun p => decide (p < nInt (W i)) && decide (locE W i p ∈ M)) =
      ((consOf (W i)).getD a ([], true)).1.countP (fun p => decide (locE W i p ∈ M)) := by
    apply List.countP_congr
    intro p hp
    simp [hlt p hp]
  rw [h1, countP_eq_card_filter _ _ _ hnd hlt]
  unfold cntSet
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [hinc k (Finset.mem_range.mp hk)]
  simp

/-- Every block word satisfies the vertex constraints of its letter. -/
theorem blockWord_valid [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter)
    (M : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W)) (i : Fin n)
    (c : List Nat × Bool) (hc : c ∈ consOf (W i)) :
    consB (blockWord W i M.val) c = true := by
  obtain ⟨a, ha, rfl⟩ := consOf_mem (W i) c hc
  have hcnt := cntB_blockWord_eq W i a ha M.val
  have hv := vertex_count hn2 W M i a ha
  unfold consB
  rw [hcnt]
  cases hex : ((consOf (W i)).getD a ([], true)).2
  · simp only [Bool.false_eq_true, ite_false]
    exact decide_eq_true hv.2.2.2
  · simp only [ite_true]
    exact decide_eq_true (hv.2.2.1 (fun ℓ => exact_nonterminal (W i) a ha hex ℓ))

/-- The terminal indicator of a left lane is the membership of its junction edge. -/
theorem missBit_left [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter)
    (M : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W)) (i : Fin n) (a : Nat)
    (ha : a < nVert (W i)) (ℓ : Fin 2) (hℓ : a = leftLab (W i) ℓ) :
    (if cntB (blockWord W i M.val) ((consOf (W i)).getD a ([], true)).1 = 0 then 1 else 0) =
      (if junctionAt W (fourPoleClosure_finPrev n i) ℓ ∈ M.val then 1 else 0) := by
  rw [cntB_blockWord_eq W i a ha M.val]
  have := (vertex_count hn2 W M i a ha).1 ℓ hℓ
  split_ifs at this ⊢ <;> omega

/-- The terminal indicator of a right lane is the membership of its junction edge. -/
theorem missBit_right [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter)
    (M : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W)) (i : Fin n) (a : Nat)
    (ha : a < nVert (W i)) (ℓ : Fin 2) (hℓ : a = rightLab (W i) ℓ) :
    (if cntB (blockWord W i M.val) ((consOf (W i)).getD a ([], true)).1 = 0 then 1 else 0) =
      (if junctionAt W i ℓ ∈ M.val then 1 else 0) := by
  rw [cntB_blockWord_eq W i a ha M.val]
  have := (vertex_count hn2 W M i a ha).2.1 ℓ hℓ
  split_ifs at this ⊢ <;> omega

/-! ## Popcount of the union -/

theorem pc48_blockWord_or (W : Fin n → CC4SevenLetter) (i : Fin n)
    (A B C : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W))) :
    SnarkBounds.CC4SevenQTriple.pc48 (blockWord W i A ||| blockWord W i B ||| blockWord W i C) =
      ((range (nInt (W i))).filter (fun k => locE W i k ∈ A ∪ B ∪ C)).card := by
  rw [SnarkBounds.CC4SevenQTriple.pc48_spec, popcountFuel_eq_sum]
  unfold blockWord
  simp only [Nat.testBit_or, testBit_bitWord]
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext k
  have hle := nInt_le (W i)
  simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, Bool.and_eq_true,
    Bool.or_eq_true]
  simp only [Finset.mem_union]
  constructor
  · rintro ⟨_, h⟩
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact ⟨h1, Or.inl (Or.inl h2)⟩
    · exact ⟨h1, Or.inl (Or.inr h2)⟩
    · exact ⟨h1, Or.inr h2⟩
  · rintro ⟨hk, h⟩
    refine ⟨by omega, ?_⟩
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl ⟨hk, h⟩)
    · exact Or.inl (Or.inr ⟨hk, h⟩)
    · exact Or.inr ⟨hk, h⟩

/-! ## Charged cost of a position -/

theorem internal_eq_image (W : Fin n → CC4SevenLetter) (i : Fin n) :
    fourPoleInternalEdges cc4SevenPole W i = (range (nInt (W i))).image (locE W i) := by
  ext e
  constructor
  · intro he
    obtain ⟨k, hk, rfl⟩ := internal_eq_locE W i e he
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
  · intro he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    exact locE_mem W i k (Finset.mem_range.mp hk)

theorem card_internal (W : Fin n → CC4SevenLetter) (i : Fin n) :
    (fourPoleInternalEdges cc4SevenPole W i).card = nInt (W i) := by
  rw [internal_eq_image, Finset.card_image_of_injOn, Finset.card_range]
  intro j hj k hk h
  exact locE_inj W i j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) h

theorem card_internal_inter (W : Fin n → CC4SevenLetter) (i : Fin n)
    (U : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W))) :
    ((fourPoleInternalEdges cc4SevenPole W i).filter (· ∈ U)).card =
      ((range (nInt (W i))).filter (fun k => locE W i k ∈ U)).card := by
  have himg : (fourPoleInternalEdges cc4SevenPole W i).filter (· ∈ U) =
      ((range (nInt (W i))).filter (fun k => locE W i k ∈ U)).image (locE W i) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨he, hU⟩
      obtain ⟨k, hk, rfl⟩ := internal_eq_locE W i e he
      exact ⟨k, ⟨hk, hU⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hU⟩, rfl⟩
      exact ⟨locE_mem W i k hk, hU⟩
  rw [himg, Finset.card_image_of_injOn]
  intro j hj k hk h
  exact locE_inj W i j k (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1)
    (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1) h

theorem junction_image_injective [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter) (i : Fin n) :
    Function.Injective (junctionAt W i) := by
  intro ℓ ℓ' h
  by_contra hne
  exact junctionAt_ne hn2 W i hne h

theorem card_junction_image [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter) (i : Fin n) :
    (Finset.univ.image (junctionAt W i)).card = 2 := by
  rw [Finset.card_image_of_injective _ (junction_image_injective hn2 W i)]
  simp

theorem card_junction_inter [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter) (i : Fin n)
    (U : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W))) :
    ((Finset.univ.image (junctionAt W i)).filter (· ∈ U)).card =
      (if junctionAt W i 0 ∈ U then 1 else 0) + (if junctionAt W i 1 ∈ U then 1 else 0) := by
  have himg : (Finset.univ.image (junctionAt W i)).filter (· ∈ U) =
      (Finset.univ.filter (fun ℓ => junctionAt W i ℓ ∈ U)).image (junctionAt W i) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨ℓ, rfl⟩, hU⟩
      exact ⟨ℓ, hU, rfl⟩
    · rintro ⟨ℓ, hU, rfl⟩
      exact ⟨⟨ℓ, rfl⟩, hU⟩
  rw [himg, Finset.card_image_of_injective _ (junction_image_injective hn2 W i),
    Finset.card_filter, Fin.sum_univ_two]

/-- The charged set of position `i` has `nInt + 2` edges. -/
theorem card_charged [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter) (i : Fin n) :
    (fourPoleChargedEdges cc4SevenPole W i).card = nInt (W i) + 2 := by
  have hdisj : Disjoint (fourPoleInternalEdges cc4SevenPole W i) (Finset.univ.image (junctionAt W i)) := by
    rw [Finset.disjoint_left]
    intro e he hJ
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hJ
    exact junctionAt_not_internal hn2 W i ℓ he
  have hcharged : fourPoleChargedEdges cc4SevenPole W i =
      fourPoleInternalEdges cc4SevenPole W i ∪ Finset.univ.image (junctionAt W i) := rfl
  rw [hcharged, Finset.card_union_of_disjoint hdisj, card_internal, card_junction_image hn2 W i]

/-- Cost identity: the uncovered charged edges, the covered internal edges and the covered
junctions add up to `nInt + 2`. -/
theorem cost_formula [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter) (i : Fin n)
    (U : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W))) :
    (fourPoleChargedEdges cc4SevenPole W i \ U).card +
      ((range (nInt (W i))).filter (fun k => locE W i k ∈ U)).card +
      (if junctionAt W i 0 ∈ U then 1 else 0) + (if junctionAt W i 1 ∈ U then 1 else 0) =
      nInt (W i) + 2 := by
  have hdisj : Disjoint (fourPoleInternalEdges cc4SevenPole W i) (Finset.univ.image (junctionAt W i)) := by
    rw [Finset.disjoint_left]
    intro e he hJ
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hJ
    exact junctionAt_not_internal hn2 W i ℓ he
  have hcharged : fourPoleChargedEdges cc4SevenPole W i =
      fourPoleInternalEdges cc4SevenPole W i ∪ Finset.univ.image (junctionAt W i) := rfl
  have hsplit := Finset.card_sdiff_add_card_inter (fourPoleChargedEdges cc4SevenPole W i) U
  have hinter : fourPoleChargedEdges cc4SevenPole W i ∩ U =
      (fourPoleInternalEdges cc4SevenPole W i ∩ U) ∪ (Finset.univ.image (junctionAt W i) ∩ U) := by
    rw [hcharged, Finset.union_inter_distrib_right]
  have hcard2 : (fourPoleChargedEdges cc4SevenPole W i ∩ U).card =
      (fourPoleInternalEdges cc4SevenPole W i ∩ U).card +
        (Finset.univ.image (junctionAt W i) ∩ U).card := by
    rw [hinter, Finset.card_union_of_disjoint]
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj
  have hI := card_internal_inter W i U
  have hJ := card_junction_inter hn2 W i U
  rw [Finset.filter_mem_eq_inter] at hI hJ
  have hch := card_charged hn2 W i
  have key : (fourPoleChargedEdges cc4SevenPole W i \ U).card +
      (fourPoleChargedEdges cc4SevenPole W i ∩ U).card = nInt (W i) + 2 := by
    rw [hsplit, hch]
  rw [hcard2, hI, hJ] at key
  omega


/-! ## Boundary states -/

/-- The mask of the three matchings `A, B, C` on a junction edge. -/
def tmask (W : Fin n → CC4SevenLetter) (A B C : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W)))
    (e : Sym2 (FourPoleWordVertex cc4SevenPole W)) : Nat :=
  (if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) + 4 * (if e ∈ C then 1 else 0)

theorem tmask_le (W : Fin n → CC4SevenLetter) (A B C : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W)))
    (e : Sym2 (FourPoleWordVertex cc4SevenPole W)) : tmask W A B C e ≤ 7 := by
  unfold tmask
  split_ifs <;> omega

theorem ite_tmask_ne (W : Fin n → CC4SevenLetter) (A B C : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W)))
    (e : Sym2 (FourPoleWordVertex cc4SevenPole W)) :
    (if tmask W A B C e = 0 then 0 else 1) = if e ∈ A ∪ B ∪ C then 1 else 0 := by
  unfold tmask
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;> by_cases hC : e ∈ C <;>
    simp [hA, hB, hC]

/-- Left boundary state of position `i`: the masks of the two junction edges entering `i`. -/
def leftSt [NeZero n] (W : Fin n → CC4SevenLetter) (A B C : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W)))
    (i : Fin n) : Nat :=
  8 * tmask W A B C (junctionAt W (fourPoleClosure_finPrev n i) 0) +
    tmask W A B C (junctionAt W (fourPoleClosure_finPrev n i) 1)

/-- Right boundary state of position `i`: the masks of the two junction edges leaving `i`. -/
def rightSt [NeZero n] (W : Fin n → CC4SevenLetter) (A B C : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W)))
    (i : Fin n) : Nat :=
  8 * tmask W A B C (junctionAt W i 0) + tmask W A B C (junctionAt W i 1)

/-- The right state of position `i` is the left state of its successor. -/
theorem leftSt_finNext [NeZero n] (W : Fin n → CC4SevenLetter) (A B C : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W)))
    (i : Fin n) : leftSt W A B C (finNext n i) = rightSt W A B C i := by
  unfold leftSt rightSt
  rw [fourPoleClosure_finPrev_finNext]

theorem letter_cases (L : CC4SevenLetter) : L = .Q ∨ L = .N := by
  cases L
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Local potential inequalities of a block -/

theorem block_bound_Q [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter) (i : Fin n)
    (hWi : W i = .Q) (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W)) :
    (6 : ℤ) + (CC4SevenQTriple.hList.getD (leftSt W M1.val M2.val M3.val i) 0 : ℤ) -
        (CC4SevenQTriple.hList.getD (rightSt W M1.val M2.val M3.val i) 0 : ℤ) ≤
      ((fourPoleChargedEdges cc4SevenPole W i \ (M1.val ∪ M2.val ∪ M3.val)).card : ℤ) := by
  have hc : consOf (W i) = CC4SevenQLocal.qCons := by rw [hWi]; rfl
  have hnI : nInt (W i) = 46 := by rw [hWi]; rfl
  have hloc : ∀ X : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W),
      blockWord W i X.val ∈ CC4SevenQLocal.qLocal := by
    intro X
    apply CC4SevenQLocal.qLocal_complete
    · have h := bitWord_lt (fun k => decide (locE W i k ∈ X.val)) (nInt (W i))
      unfold blockWord
      rw [hnI] at h ⊢
      exact h
    · intro c hcq
      have hcmem : c ∈ consOf (W i) := by rw [hc]; exact hcq
      exact blockWord_valid hn2 W X i c hcmem
  have hmB : ∀ (X : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W)) (v : Nat),
      CC4SevenQTriple.missBit (blockWord W i X.val) v =
        (if cntB (blockWord W i X.val) ((consOf (W i)).getD v ([], true)).1 = 0 then 1 else 0) := by
    intro X v
    rw [hc]
    rfl
  have h2 : (2 : Nat) = leftLab (W i) 0 := by rw [hWi]; rfl
  have h9 : (9 : Nat) = leftLab (W i) 1 := by rw [hWi]; rfl
  have h20 : (20 : Nat) = rightLab (W i) 0 := by rw [hWi]; rfl
  have h30 : (30 : Nat) = rightLab (W i) 1 := by rw [hWi]; rfl
  have a2 : (2 : Nat) < nVert (W i) := by rw [hWi]; decide
  have a9 : (9 : Nat) < nVert (W i) := by rw [hWi]; decide
  have a20 : (20 : Nat) < nVert (W i) := by rw [hWi]; decide
  have a30 : (30 : Nat) < nVert (W i) := by rw [hWi]; decide
  have hq2 : CC4SevenQTriple.qMu (blockWord W i M1.val) (blockWord W i M2.val) (blockWord W i M3.val) 2 =
      tmask W M1.val M2.val M3.val (junctionAt W (fourPoleClosure_finPrev n i) 0) := by
    unfold CC4SevenQTriple.qMu
    rw [hmB M1, hmB M2, hmB M3, missBit_left hn2 W M1 i 2 a2 0 h2,
      missBit_left hn2 W M2 i 2 a2 0 h2, missBit_left hn2 W M3 i 2 a2 0 h2]
    rfl
  have hq9 : CC4SevenQTriple.qMu (blockWord W i M1.val) (blockWord W i M2.val) (blockWord W i M3.val) 9 =
      tmask W M1.val M2.val M3.val (junctionAt W (fourPoleClosure_finPrev n i) 1) := by
    unfold CC4SevenQTriple.qMu
    rw [hmB M1, hmB M2, hmB M3, missBit_left hn2 W M1 i 9 a9 1 h9,
      missBit_left hn2 W M2 i 9 a9 1 h9, missBit_left hn2 W M3 i 9 a9 1 h9]
    rfl
  have hq20 : CC4SevenQTriple.qMu (blockWord W i M1.val) (blockWord W i M2.val) (blockWord W i M3.val) 20 =
      tmask W M1.val M2.val M3.val (junctionAt W i 0) := by
    unfold CC4SevenQTriple.qMu
    rw [hmB M1, hmB M2, hmB M3, missBit_right hn2 W M1 i 20 a20 0 h20,
      missBit_right hn2 W M2 i 20 a20 0 h20, missBit_right hn2 W M3 i 20 a20 0 h20]
    rfl
  have hq30 : CC4SevenQTriple.qMu (blockWord W i M1.val) (blockWord W i M2.val) (blockWord W i M3.val) 30 =
      tmask W M1.val M2.val M3.val (junctionAt W i 1) := by
    unfold CC4SevenQTriple.qMu
    rw [hmB M1, hmB M2, hmB M3, missBit_right hn2 W M1 i 30 a30 1 h30,
      missBit_right hn2 W M2 i 30 a30 1 h30, missBit_right hn2 W M3 i 30 a30 1 h30]
    rfl
  have hq := CC4SevenQTriple.qTriple_bound _ _ _ (hloc M1) (hloc M2) (hloc M3)
  rw [hq2, hq9, hq20, hq30, pc48_blockWord_or, ite_tmask_ne, ite_tmask_ne, hnI] at hq
  have hcost := cost_formula hn2 W i (M1.val ∪ M2.val ∪ M3.val)
  rw [hnI] at hcost
  unfold leftSt rightSt
  omega

theorem block_bound_N [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter) (i : Fin n)
    (hWi : W i = .N) (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W)) :
    (CC4SevenQTriple.hList.getD (leftSt W M1.val M2.val M3.val i) 0 : ℤ) -
        (CC4SevenQTriple.hList.getD (rightSt W M1.val M2.val M3.val i) 0 : ℤ) ≤
      ((fourPoleChargedEdges cc4SevenPole W i \ (M1.val ∪ M2.val ∪ M3.val)).card : ℤ) := by
  have hc : consOf (W i) = CC4SevenNLocal.nCons := by rw [hWi]; rfl
  have hnI : nInt (W i) = 10 := by rw [hWi]; rfl
  have hloc : ∀ X : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W),
      blockWord W i X.val ∈ CC4SevenNLocal.nLocal := by
    intro X
    apply CC4SevenNLocal.nLocal_complete
    · have h := bitWord_lt (fun k => decide (locE W i k ∈ X.val)) (nInt (W i))
      unfold blockWord
      rw [hnI] at h ⊢
      exact h
    · intro c hcq
      have hcmem : c ∈ consOf (W i) := by rw [hc]; exact hcq
      exact blockWord_valid hn2 W X i c hcmem
  have hmB : ∀ (X : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W)) (v : Nat),
      CC4SevenNTriple.nMissBit (blockWord W i X.val) v =
        (if cntB (blockWord W i X.val) ((consOf (W i)).getD v ([], true)).1 = 0 then 1 else 0) := by
    intro X v
    rw [hc]
    rfl
  have h2 : (2 : Nat) = leftLab (W i) 0 := by rw [hWi]; rfl
  have h3 : (3 : Nat) = leftLab (W i) 1 := by rw [hWi]; rfl
  have h0 : (0 : Nat) = rightLab (W i) 0 := by rw [hWi]; rfl
  have h4 : (4 : Nat) = rightLab (W i) 1 := by rw [hWi]; rfl
  have a2 : (2 : Nat) < nVert (W i) := by rw [hWi]; decide
  have a3 : (3 : Nat) < nVert (W i) := by rw [hWi]; decide
  have a0 : (0 : Nat) < nVert (W i) := by rw [hWi]; decide
  have a4 : (4 : Nat) < nVert (W i) := by rw [hWi]; decide
  have hn2' : CC4SevenNTriple.nMu (blockWord W i M1.val) (blockWord W i M2.val) (blockWord W i M3.val) 2 =
      tmask W M1.val M2.val M3.val (junctionAt W (fourPoleClosure_finPrev n i) 0) := by
    unfold CC4SevenNTriple.nMu
    rw [hmB M1, hmB M2, hmB M3, missBit_left hn2 W M1 i 2 a2 0 h2,
      missBit_left hn2 W M2 i 2 a2 0 h2, missBit_left hn2 W M3 i 2 a2 0 h2]
    rfl
  have hn3 : CC4SevenNTriple.nMu (blockWord W i M1.val) (blockWord W i M2.val) (blockWord W i M3.val) 3 =
      tmask W M1.val M2.val M3.val (junctionAt W (fourPoleClosure_finPrev n i) 1) := by
    unfold CC4SevenNTriple.nMu
    rw [hmB M1, hmB M2, hmB M3, missBit_left hn2 W M1 i 3 a3 1 h3,
      missBit_left hn2 W M2 i 3 a3 1 h3, missBit_left hn2 W M3 i 3 a3 1 h3]
    rfl
  have hn0 : CC4SevenNTriple.nMu (blockWord W i M1.val) (blockWord W i M2.val) (blockWord W i M3.val) 0 =
      tmask W M1.val M2.val M3.val (junctionAt W i 0) := by
    unfold CC4SevenNTriple.nMu
    rw [hmB M1, hmB M2, hmB M3, missBit_right hn2 W M1 i 0 a0 0 h0,
      missBit_right hn2 W M2 i 0 a0 0 h0, missBit_right hn2 W M3 i 0 a0 0 h0]
    rfl
  have hn4 : CC4SevenNTriple.nMu (blockWord W i M1.val) (blockWord W i M2.val) (blockWord W i M3.val) 4 =
      tmask W M1.val M2.val M3.val (junctionAt W i 1) := by
    unfold CC4SevenNTriple.nMu
    rw [hmB M1, hmB M2, hmB M3, missBit_right hn2 W M1 i 4 a4 1 h4,
      missBit_right hn2 W M2 i 4 a4 1 h4, missBit_right hn2 W M3 i 4 a4 1 h4]
    rfl
  have hq := CC4SevenNTriple.nTriple_bound _ _ _ (hloc M1) (hloc M2) (hloc M3)
  rw [hn2', hn3, hn0, hn4, pc48_blockWord_or, ite_tmask_ne, ite_tmask_ne] at hq
  have hs1 : 8 * tmask W M1.val M2.val M3.val (junctionAt W (fourPoleClosure_finPrev n i) 0) +
      tmask W M1.val M2.val M3.val (junctionAt W (fourPoleClosure_finPrev n i) 1) < 64 := by
    have := tmask_le W M1.val M2.val M3.val (junctionAt W (fourPoleClosure_finPrev n i) 0)
    have := tmask_le W M1.val M2.val M3.val (junctionAt W (fourPoleClosure_finPrev n i) 1)
    omega
  have hs2 : 8 * tmask W M1.val M2.val M3.val (junctionAt W i 0) +
      tmask W M1.val M2.val M3.val (junctionAt W i 1) < 64 := by
    have := tmask_le W M1.val M2.val M3.val (junctionAt W i 0)
    have := tmask_le W M1.val M2.val M3.val (junctionAt W i 1)
    omega
  rw [CC4SevenQTriple.hv_spec _ hs1, CC4SevenQTriple.hv_spec _ hs2, hnI] at hq
  have hcost := cost_formula hn2 W i (M1.val ∪ M2.val ∪ M3.val)
  rw [hnI] at hcost
  unfold leftSt rightSt
  omega

/-- The local potential inequality of every block, with the cost `delta = 6` for `Q`, `0` for `N`. -/
theorem block_bound [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter) (i : Fin n)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W)) :
    ((if W i = .Q then 6 else 0 : Nat) : ℤ) + (CC4SevenQTriple.hList.getD (leftSt W M1.val M2.val M3.val i) 0 : ℤ) -
        (CC4SevenQTriple.hList.getD (rightSt W M1.val M2.val M3.val i) 0 : ℤ) ≤
      ((fourPoleChargedEdges cc4SevenPole W i \ (M1.val ∪ M2.val ∪ M3.val)).card : ℤ) := by
  rcases letter_cases (W i) with h | h
  · rw [ite_eq_left h]
    have := block_bound_Q hn2 W i h M1 M2 M3
    push_cast
    linarith
  · have hne : ¬ W i = .Q := by rw [h]; decide
    rw [ite_eq_right hne]
    have := block_bound_N hn2 W i h M1 M2 M3
    push_cast
    linarith


end SnarkBounds.CC4SevenCharge
