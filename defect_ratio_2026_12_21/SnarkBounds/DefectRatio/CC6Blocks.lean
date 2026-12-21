module
public import SnarkBounds.DefectRatio.CC6Witnesses
public import SnarkBounds.DefectRatio.CC6BlockBounds

@[expose] public section

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph Cubic.Petersen

private lemma ofNat_eq_iff_of_lt {N : Nat} [NeZero N] {a b : Nat} (ha : a < N) (hb : b < N) :
    Fin.ofNat N a = Fin.ofNat N b ↔ a = b := by
  constructor
  · intro h
    have h' : a % N = b % N := congrArg Fin.val h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  · rintro rfl
    rfl

private lemma canonPairNat_eq_iff {N : Nat} {a b : Nat × Nat}
    (ha : a.1 < N ∧ a.2 < N) (hb : b.1 < N ∧ b.2 < N)
    (h : canonPairNat N a = canonPairNat N b) :
    (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = b.2 ∧ a.2 = b.1) := by
  unfold canonPairNat at h
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) ha.1
  have hmax_a : max a.1 a.2 < N := Nat.max_lt.mpr ha
  have hmax_b : max b.1 b.2 < N := Nat.max_lt.mpr hb
  have h1 : min a.1 a.2 = min b.1 b.2 := by
    have hda : (min a.1 a.2 * N + max a.1 a.2) / N = min a.1 a.2 := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hmax_a, Nat.add_zero]
    have hdb : (min b.1 b.2 * N + max b.1 b.2) / N = min b.1 b.2 := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hmax_b, Nat.add_zero]
    rw [← hda, ← hdb, h]
  have h2 : max a.1 a.2 = max b.1 b.2 := by
    have hma : (min a.1 a.2 * N + max a.1 a.2) % N = max a.1 a.2 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmax_a]
    have hmb : (min b.1 b.2 * N + max b.1 b.2) % N = max b.1 b.2 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmax_b]
    rw [← hma, ← hmb, h]
  omega

private lemma witness_uncov_canon_eq {N : Nat} [NeZero N]
    (links wit0 wit1 wit2 : List (Nat × Nat))
    (hbL : ∀ e ∈ links, e.1 < N ∧ e.2 < N)
    (hb0 : ∀ p ∈ wit0, p.1 < N ∧ p.2 < N)
    (hb1 : ∀ p ∈ wit1, p.1 < N ∧ p.2 < N)
    (hb2 : ∀ p ∈ wit2, p.1 < N ∧ p.2 < N)
    (hnd : (links.map fun e => s(Fin.ofNat N e.1, Fin.ofNat N e.2)).Nodup)
    (G : SimpleGraph (Fin N)) [Fintype G.edgeSet]
    (hG : ∀ e : Sym2 (Fin N), e ∈ G.edgeSet ↔
      e ∈ links.map fun e => s(Fin.ofNat N e.1, Fin.ofNat N e.2))
    (m0 m1 m2 : Finset (Sym2 (Fin N)))
    (hm0 : m0 = (wit0.map (@witSym2 N _)).toFinset)
    (hm1 : m1 = (wit1.map (@witSym2 N _)).toFinset)
    (hm2 : m2 = (wit2.map (@witSym2 N _)).toFinset)
    (P : Nat × Nat → Bool)
    (hP : ∀ e : Nat × Nat, P e =
        (!(wit0.any fun p => canonPairNat N p == canonPairNat N e) &&
         !(wit1.any fun p => canonPairNat N p == canonPairNat N e) &&
         !(wit2.any fun p => canonPairNat N p == canonPairNat N e))) :
    (G.edgeFinset.filter (fun e => e ∉ m0 ∧ e ∉ m1 ∧ e ∉ m2)).card = links.countP P := by
  have hfilt : G.edgeFinset.filter (fun e => e ∉ m0 ∧ e ∉ m1 ∧ e ∉ m2) =
      ((links.map fun e => s(Fin.ofNat N e.1, Fin.ofNat N e.2)).filter
        (fun e => decide (e ∉ m0 ∧ e ∉ m1 ∧ e ∉ m2))).toFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_filter, List.mem_toFinset,
      List.mem_filter, decide_eq_true_eq, hG]
  rw [hfilt, List.toFinset_card_of_nodup (hnd.filter _), List.filter_map, List.length_map,
    ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro e he
  have heB := hbL e he
  have each : ∀ (wit : List (Nat × Nat)) (m : Finset (Sym2 (Fin N))),
      (∀ p ∈ wit, p.1 < N ∧ p.2 < N) → m = (wit.map (@witSym2 N _)).toFinset →
      (decide (s(Fin.ofNat N e.1, Fin.ofNat N e.2) ∉ m) =
        !(wit.any fun p => canonPairNat N p == canonPairNat N e)) := by
    intro wit m hbw hm
    have key : s(Fin.ofNat N e.1, Fin.ofNat N e.2) ∈ m ↔
        (wit.any fun p => canonPairNat N p == canonPairNat N e) = true := by
      rw [hm, List.mem_toFinset, List.mem_map, List.any_eq_true]
      constructor
      · rintro ⟨p, hp, hsym⟩
        refine ⟨p, hp, beq_iff_eq.mpr ?_⟩
        have hpB := hbw p hp
        have hs : s(Fin.ofNat N p.1, Fin.ofNat N p.2) = s(Fin.ofNat N e.1, Fin.ofNat N e.2) := hsym
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [ofNat_eq_iff_of_lt hpB.1 heB.1] at h1
          rw [ofNat_eq_iff_of_lt hpB.2 heB.2] at h2
          unfold canonPairNat; rw [h1, h2]
        · rw [ofNat_eq_iff_of_lt hpB.1 heB.2] at h1
          rw [ofNat_eq_iff_of_lt hpB.2 heB.1] at h2
          unfold canonPairNat; rw [h1, h2, min_comm, max_comm]
      · rintro ⟨p, hp, hbeq⟩
        refine ⟨p, hp, ?_⟩
        rcases canonPairNat_eq_iff (hbw p hp) heB (beq_iff_eq.mp hbeq) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [witSym2, h1, h2]
        · simp only [witSym2, h1, h2, Sym2.eq_swap]
    by_cases hb : (wit.any fun p => canonPairNat N p == canonPairNat N e) = true
    · have hb' : (!(wit.any fun p => canonPairNat N p == canonPairNat N e)) = false := by simp [hb]
      rw [hb']
      exact decide_eq_false (fun h => h (key.mpr hb))
    · have hb' : (!(wit.any fun p => canonPairNat N p == canonPairNat N e)) = true := by simpa using hb
      rw [hb']
      exact decide_eq_true (fun h => hb (key.mp h))
  have e0 := each wit0 m0 hb0 hm0
  have e1 := each wit1 m1 hb1 hm1
  have e2 := each wit2 m2 hb2 hm2
  simp only [hP, Function.comp_apply, Bool.decide_and, e0, e1, e2, Bool.and_assoc]


private theorem sigma_countP_zero :
    (List.finRange 3).countP (fun j => !(sigma0 j) && !(sigma1 j) && !(sigma2 j)) = 0 := by
  decide +kernel

private def p6WitUncovLink (e : Nat × Nat) : Bool :=
  let c := canonPairNat (cc6PoleSize .P) e
  !(p6WitEs0.any fun p => canonPairNat (cc6PoleSize .P) p == c) &&
  !(p6WitEs1.any fun p => canonPairNat (cc6PoleSize .P) p == c) &&
  !(p6WitEs2.any fun p => canonPairNat (cc6PoleSize .P) p == c)

private def n6WitUncovLink (e : Nat × Nat) : Bool :=
  let c := canonPairNat (cc6PoleSize .N) e
  !(n6WitEs0.any fun p => canonPairNat (cc6PoleSize .N) p == c) &&
  !(n6WitEs1.any fun p => canonPairNat (cc6PoleSize .N) p == c) &&
  !(n6WitEs2.any fun p => canonPairNat (cc6PoleSize .N) p == c)

/- The list counts are split into 32-link chunks.  This keeps kernel reduction
   bounded while retaining an explicit, checkable computation for each chunk. -/
private def p6WitLinkChunks : List (List (Nat × Nat)) :=
  [p6Links.take 32, (p6Links.drop 32).take 32, (p6Links.drop 64).take 32,
   (p6Links.drop 96).take 32, (p6Links.drop 128).take 32, p6Links.drop 160]

private def n6WitLinkChunks : List (List (Nat × Nat)) :=
  [n6Links.take 32, (n6Links.drop 32).take 32, n6Links.drop 64]

private theorem countP_flatten_chunks {α : Type} (p : α → Bool) (xss : List (List α)) :
    xss.flatten.countP p = (xss.map fun xs => xs.countP p).sum := by
  induction xss with
  | nil => simp
  | cons xs xss ih => simp [List.countP_append, ih]

private theorem p6WitLinkChunks_flatten : p6WitLinkChunks.flatten = p6Links := by
  decide +kernel

private theorem n6WitLinkChunks_flatten : n6WitLinkChunks.flatten = n6Links := by
  decide +kernel

private theorem p6WitLinkChunk0 : (p6Links.take 32).countP p6WitUncovLink = 3 := by decide +kernel
private theorem p6WitLinkChunk1 : ((p6Links.drop 32).take 32).countP p6WitUncovLink = 0 := by decide +kernel
private theorem p6WitLinkChunk2 : ((p6Links.drop 64).take 32).countP p6WitUncovLink = 0 := by decide +kernel
private theorem p6WitLinkChunk3 : ((p6Links.drop 96).take 32).countP p6WitUncovLink = 0 := by decide +kernel
private theorem p6WitLinkChunk4 : ((p6Links.drop 128).take 32).countP p6WitUncovLink = 0 := by decide +kernel
private theorem p6WitLinkChunk5 : (p6Links.drop 160).countP p6WitUncovLink = 0 := by decide +kernel

private theorem n6WitLinkChunk0 : (n6Links.take 32).countP n6WitUncovLink = 0 := by decide +kernel
private theorem n6WitLinkChunk1 : ((n6Links.drop 32).take 32).countP n6WitUncovLink = 0 := by decide +kernel
private theorem n6WitLinkChunk2 : (n6Links.drop 64).countP n6WitUncovLink = 0 := by decide +kernel

private theorem p6Wit_uncov_check :
    (p6Links.countP p6WitUncovLink +
     (List.finRange 3).countP (fun j => !(sigma0 j) && !(sigma1 j) && !(sigma2 j))) = 3 := by
  rw [← p6WitLinkChunks_flatten, countP_flatten_chunks, sigma_countP_zero]
  simp [p6WitLinkChunks, p6WitLinkChunk0, p6WitLinkChunk1, p6WitLinkChunk2,
    p6WitLinkChunk3, p6WitLinkChunk4, p6WitLinkChunk5]

private theorem n6Wit_uncov_check :
    (n6Links.countP n6WitUncovLink +
     (List.finRange 3).countP (fun j => !(sigma0 j) && !(sigma1 j) && !(sigma2 j))) = 0 := by
  rw [← n6WitLinkChunks_flatten, countP_flatten_chunks, sigma_countP_zero]
  simp [n6WitLinkChunks, n6WitLinkChunk0, n6WitLinkChunk1, n6WitLinkChunk2]

private lemma countP_eq_sum_fin3 (p : Fin 3 → Bool) :
    (List.finRange 3).countP p = ∑ j : Fin 3, if p j = true then 1 else 0 := by
  simp only [List.countP_eq_length_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    List.finRange_succ, List.finRange_zero, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  by_cases b0 : p 0 <;> by_cases b1 : p 1 <;> by_cases b2 : p 2 <;> simp [b0, b1, b2]

/-- Equation for `openBlockUncov` with variable arguments (no unfolding of concrete witnesses). -/
theorem openBlockUncov_eq_sum (L : CC6Letter) (a b c : OpenBlockPM L) :
    openBlockUncov L a b c =
      ((cc6PoleGraph L).edgeFinset.filter (fun e => e ∉ a.intern ∧ e ∉ b.intern ∧ e ∉ c.intern)).card +
      (∑ j : Fin 3, if a.rightD j = false ∧ b.rightD j = false ∧ c.rightD j = false then 1 else 0) :=
  rfl

private theorem p6Wit0_leftD : p6Wit0.leftD = sigma0 := rfl
private theorem p6Wit1_leftD : p6Wit1.leftD = sigma1 := rfl
private theorem p6Wit2_leftD : p6Wit2.leftD = sigma2 := rfl
private theorem p6Wit0_rightD : p6Wit0.rightD = sigma0 := rfl
private theorem p6Wit1_rightD : p6Wit1.rightD = sigma1 := rfl
private theorem p6Wit2_rightD : p6Wit2.rightD = sigma2 := rfl
private theorem n6Wit0_leftD : n6Wit0.leftD = sigma0 := rfl
private theorem n6Wit1_leftD : n6Wit1.leftD = sigma1 := rfl
private theorem n6Wit2_leftD : n6Wit2.leftD = sigma2 := rfl
private theorem n6Wit0_rightD : n6Wit0.rightD = sigma0 := rfl
private theorem n6Wit1_rightD : n6Wit1.rightD = sigma1 := rfl
private theorem n6Wit2_rightD : n6Wit2.rightD = sigma2 := rfl

theorem p6Wit_uncov_eq_three : openBlockUncov .P p6Wit0 p6Wit1 p6Wit2 = 3 := by
  have key : ∀ e : Sym2 (Fin 118), e ∈ p6Graph.edgeSet ↔
      e ∈ p6Links.map fun e => s(Fin.ofNat 118 e.1, Fin.ofNat 118 e.2) := by
    intro e
    rw [← SimpleGraph.mem_edgeFinset, p6Graph_edgeFinset, p6EdgesFinset_eq_map, List.mem_toFinset]
  have hG : ∀ e : Sym2 (Fin (cc6PoleSize .P)), e ∈ (cc6PoleGraph .P).edgeSet ↔
      e ∈ p6Links.map fun e => s(Fin.ofNat (cc6PoleSize .P) e.1, Fin.ofNat (cc6PoleSize .P) e.2) :=
    key
  have h1 := witness_uncov_canon_eq (N := cc6PoleSize .P) p6Links p6WitEs0 p6WitEs1 p6WitEs2
    (fun e he => ⟨(p6Links_bnd e he).1, (p6Links_bnd e he).2.1⟩)
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : p6WitEs0.all (fun p => decide (p.1 < 118 ∧ p.2 < 118)) = true) p hp))
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : p6WitEs1.all (fun p => decide (p.1 < 118 ∧ p.2 < 118)) = true) p hp))
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : p6WitEs2.all (fun p => decide (p.1 < 118 ∧ p.2 < 118)) = true) p hp))
    (map_sym2_nodup_of_canon p6Links_bnd p6Links_nodup)
    (cc6PoleGraph .P) hG
    p6Wit0.intern p6Wit1.intern p6Wit2.intern rfl rfl rfl
    p6WitUncovLink (fun _ => rfl)
  have h2 : (∑ j : Fin 3, if p6Wit0.rightD j = false ∧ p6Wit1.rightD j = false ∧ p6Wit2.rightD j = false then 1 else 0) =
      (List.finRange 3).countP (fun j => !(sigma0 j) && !(sigma1 j) && !(sigma2 j)) := by
    rw [p6Wit0_rightD, p6Wit1_rightD, p6Wit2_rightD, countP_eq_sum_fin3]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc]
  rw [openBlockUncov_eq_sum, h1, h2]
  exact p6Wit_uncov_check

theorem n6Wit_uncov_eq_zero : openBlockUncov .N n6Wit0 n6Wit1 n6Wit2 = 0 := by
  have key : ∀ e : Sym2 (Fin 58), e ∈ n6Graph.edgeSet ↔
      e ∈ n6Links.map fun e => s(Fin.ofNat 58 e.1, Fin.ofNat 58 e.2) := by
    intro e
    rw [← SimpleGraph.mem_edgeFinset, n6Graph_edgeFinset, n6EdgesFinset_eq_map, List.mem_toFinset]
  have hG : ∀ e : Sym2 (Fin (cc6PoleSize .N)), e ∈ (cc6PoleGraph .N).edgeSet ↔
      e ∈ n6Links.map fun e => s(Fin.ofNat (cc6PoleSize .N) e.1, Fin.ofNat (cc6PoleSize .N) e.2) :=
    key
  have h1 := witness_uncov_canon_eq (N := cc6PoleSize .N) n6Links n6WitEs0 n6WitEs1 n6WitEs2
    (fun e he => ⟨(n6Links_bnd e he).1, (n6Links_bnd e he).2.1⟩)
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : n6WitEs0.all (fun p => decide (p.1 < 58 ∧ p.2 < 58)) = true) p hp))
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : n6WitEs1.all (fun p => decide (p.1 < 58 ∧ p.2 < 58)) = true) p hp))
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : n6WitEs2.all (fun p => decide (p.1 < 58 ∧ p.2 < 58)) = true) p hp))
    (map_sym2_nodup_of_canon n6Links_bnd n6Links_nodup)
    (cc6PoleGraph .N) hG
    n6Wit0.intern n6Wit1.intern n6Wit2.intern rfl rfl rfl
    n6WitUncovLink (fun _ => rfl)
  have h2 : (∑ j : Fin 3, if n6Wit0.rightD j = false ∧ n6Wit1.rightD j = false ∧ n6Wit2.rightD j = false then 1 else 0) =
      (List.finRange 3).countP (fun j => !(sigma0 j) && !(sigma1 j) && !(sigma2 j)) := by
    rw [n6Wit0_rightD, n6Wit1_rightD, n6Wit2_rightD, countP_eq_sum_fin3]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc]
  rw [openBlockUncov_eq_sum, h1, h2]
  exact n6Wit_uncov_check

/-- Mask of connector `j` over the three layers: bit `i` is set when layer `i` labels `j`. -/
def connMask (f0 f1 f2 : Fin 3 → Bool) (j : Fin 3) : Nat :=
  (if f0 j = true then 1 else 0) + (if f1 j = true then 2 else 0) + (if f2 j = true then 4 else 0)

/-- Mask vector of the three connectors (`common.json` `[4, 2, 4]` when it equals `sigma0`). -/
def maskVec (f0 f1 f2 : Fin 3 → Bool) : List Nat := (List.finRange 3).map (connMask f0 f1 f2)

/-- Both ordered connectors of both `P_6` witness triples carry mask vector `[4, 2, 4]`. -/
theorem p6Wit_masks :
    maskVec p6Wit0.leftD p6Wit1.leftD p6Wit2.leftD = [4, 2, 4] ∧
    maskVec p6Wit0.rightD p6Wit1.rightD p6Wit2.rightD = [4, 2, 4] := by
  rw [p6Wit0_leftD, p6Wit1_leftD, p6Wit2_leftD, p6Wit0_rightD, p6Wit1_rightD, p6Wit2_rightD]
  decide +kernel

/-- Both ordered connectors of both `N_6` witness triples carry mask vector `[4, 2, 4]`. -/
theorem n6Wit_masks :
    maskVec n6Wit0.leftD n6Wit1.leftD n6Wit2.leftD = [4, 2, 4] ∧
    maskVec n6Wit0.rightD n6Wit1.rightD n6Wit2.rightD = [4, 2, 4] := by
  rw [n6Wit0_leftD, n6Wit1_leftD, n6Wit2_leftD, n6Wit0_rightD, n6Wit1_rightD, n6Wit2_rightD]
  decide +kernel

end SnarkBounds.DefectRatio
