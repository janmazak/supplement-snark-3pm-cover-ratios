module

public import SnarkBounds.CC5NeutralCertificate
public import SnarkBounds.CC5DilutionPoleSideA
public import SnarkBounds.CC5DilutionPoleSideB
public import SnarkBounds.CC5DilutionCharged
public import SnarkBounds.CC5DilutionMatchingState
public import SnarkBounds.CC5TransferCoordinates
public import Cubic.Matching.External.Edmonds
public import Mathlib.Data.List.GetD

@[expose] public section


/-!
# Neutral-column transfer for the CC5 dilution

Instantiates the pure neutral-column certificate `CC5NeutralCert.cell_bound`
on the side rows of three global perfect matchings at a neutral column.
-/

namespace SnarkBounds

open CC5NeutralCert

/-! ## Potential table: `certTransferPotential` agrees with `potLookup` -/

theorem f5b_part00 :
    certTransferPotentialPart00.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 0 + i)) := by
  decide +kernel

theorem f5b_part01 :
    certTransferPotentialPart01.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 1 + i)) := by
  decide +kernel

theorem f5b_part02 :
    certTransferPotentialPart02.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 2 + i)) := by
  decide +kernel

theorem f5b_part03 :
    certTransferPotentialPart03.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 3 + i)) := by
  decide +kernel

theorem f5b_part04 :
    certTransferPotentialPart04.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 4 + i)) := by
  decide +kernel

theorem f5b_part05 :
    certTransferPotentialPart05.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 5 + i)) := by
  decide +kernel

theorem f5b_part06 :
    certTransferPotentialPart06.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 6 + i)) := by
  decide +kernel

theorem f5b_part07 :
    certTransferPotentialPart07.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 7 + i)) := by
  decide +kernel

theorem f5b_part08 :
    certTransferPotentialPart08.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 8 + i)) := by
  decide +kernel

theorem f5b_part09 :
    certTransferPotentialPart09.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 9 + i)) := by
  decide +kernel

theorem f5b_part10 :
    certTransferPotentialPart10.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 10 + i)) := by
  decide +kernel

theorem f5b_part11 :
    certTransferPotentialPart11.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 11 + i)) := by
  decide +kernel

theorem f5b_part12 :
    certTransferPotentialPart12.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 12 + i)) := by
  decide +kernel

theorem f5b_part13 :
    certTransferPotentialPart13.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 13 + i)) := by
  decide +kernel

theorem f5b_part14 :
    certTransferPotentialPart14.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 14 + i)) := by
  decide +kernel

theorem f5b_part15 :
    certTransferPotentialPart15.toList =
      (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * 15 + i)) := by
  decide +kernel


/-- Block `q` of the potential table. -/
def f5bBlock (q : Nat) : List Int :=
  (List.range 256).map (fun i => CC5NeutralCert.potLookup (256 * q + i))

/-- Blocks `0 .. n-1` concatenated. -/
def f5bPre (n : Nat) : List Int :=
  (List.range n).flatMap f5bBlock

theorem f5bBlock_length (q : Nat) : (f5bBlock q).length = 256 := by
  simp [f5bBlock]

theorem f5bPre_succ (n : Nat) : f5bPre (n + 1) = f5bPre n ++ f5bBlock n := by
  simp [f5bPre, List.range_succ]

theorem f5bPre_length (n : Nat) : (f5bPre n).length = 256 * n := by
  induction n with
  | zero => simp [f5bPre]
  | succ n ih => rw [f5bPre_succ, List.length_append, ih, f5bBlock_length]; ring

theorem f5bPre_getD (n p i : Nat) (hp : p < n) (hi : i < 256) :
    (f5bPre n).getD (256 * p + i) 0 = (f5bBlock p).getD i 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [f5bPre_succ]
    rcases Nat.lt_or_ge p n with h | h
    · rw [List.getD_append _ _ _ _ (by rw [f5bPre_length]; omega)]
      exact ih h
    · have hpn : p = n := by omega
      subst hpn
      rw [List.getD_append_right _ _ _ _ (by rw [f5bPre_length]; omega),
        f5bPre_length]
      have : 256 * p + i - 256 * p = i := by omega
      rw [this]

theorem f5b_toList : certTransferPotential.toList = f5bPre 16 := by
  unfold certTransferPotential
  simp only [Array.toList_append, f5b_part00, f5b_part01, f5b_part02, f5b_part03, f5b_part04, f5b_part05, f5b_part06, f5b_part07, f5b_part08, f5b_part09, f5b_part10, f5b_part11, f5b_part12, f5b_part13, f5b_part14, f5b_part15]
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
    decide
  simp only [f5bPre, hr, List.flatMap_cons, List.flatMap_nil, List.append_nil, f5bBlock, List.append_assoc]

theorem f5b_chunk_getD (p i : Nat) (hp : p < 16) (hi : i < 256) :
    (f5bPre 16).getD (256 * p + i) 0 = CC5NeutralCert.potLookup (256 * p + i) := by
  rw [f5bPre_getD 16 p i hp hi]
  simp [f5bBlock, List.getD_eq_getElem?_getD, hi]

theorem f5b_pot_getD (s : Nat) (hs : s < 4096) :
    certTransferPotential.getD s 0 = CC5NeutralCert.potLookup s := by
  have h := f5b_chunk_getD (s / 256) (s % 256) (by omega) (Nat.mod_lt _ (by norm_num))
  have hs' : 256 * (s / 256) + s % 256 = s := by omega
  rw [hs'] at h
  rw [← h, ← f5b_toList, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    Array.getElem?_toList]

namespace CC5NeutralColumn

/-! ## Bit-level facts on eight-bit rows -/

/-- Row with edge bits `n0 .. n7` (bit `k` is edge `k`). -/
def enc8 (n0 n1 n2 n3 n4 n5 n6 n7 : Nat) : Nat :=
  n0 + 2 * n1 + 4 * n2 + 8 * n3 + 16 * n4 + 32 * n5 + 64 * n6 + 128 * n7

theorem bitAt_enc8_0 (n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (h0 : n0 ≤ 1) :
    CC5NeutralCert.bitAt (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 0 = n0 := by
  unfold CC5NeutralCert.bitAt enc8; omega

theorem bitAt_enc8_1 (n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (h0 : n0 ≤ 1) (h1 : n1 ≤ 1) :
    CC5NeutralCert.bitAt (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 1 = n1 := by
  unfold CC5NeutralCert.bitAt enc8; omega

theorem bitAt_enc8_2 (n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (h0 : n0 ≤ 1) (h1 : n1 ≤ 1) (h2 : n2 ≤ 1) :
    CC5NeutralCert.bitAt (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 2 = n2 := by
  unfold CC5NeutralCert.bitAt enc8; omega

theorem bitAt_enc8_3 (n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (h0 : n0 ≤ 1) (h1 : n1 ≤ 1) (h2 : n2 ≤ 1) (h3 : n3 ≤ 1) :
    CC5NeutralCert.bitAt (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 3 = n3 := by
  unfold CC5NeutralCert.bitAt enc8; omega

theorem bitAt_enc8_4 (n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (h0 : n0 ≤ 1) (h1 : n1 ≤ 1) (h2 : n2 ≤ 1) (h3 : n3 ≤ 1) (h4 : n4 ≤ 1) :
    CC5NeutralCert.bitAt (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 4 = n4 := by
  unfold CC5NeutralCert.bitAt enc8; omega

/-- Side-row validity from the seven vertex-degree constraints (vertices
`0 .. 6` with incident edges `{0,1}, {0,2}, {3,4}, {5,6}, {3,7}, {1,4,5},
{2,6,7}`). -/
def okN (n0 n1 n2 n3 n4 n5 n6 n7 : Nat) : Bool :=
  decide (n0 + n1 ≤ 1) && decide (n0 + n2 ≤ 1) && decide (n3 + n4 ≤ 1) &&
  decide (n5 + n6 ≤ 1) && decide (n3 + n7 ≤ 1) && decide (n1 + n4 + n5 = 1) &&
  decide (n2 + n6 + n7 = 1)

set_option synthInstance.maxSize 4000 in
theorem rowValid_of_okN : ∀ n0, n0 < 2 → ∀ n1, n1 < 2 → ∀ n2, n2 < 2 →
    ∀ n3, n3 < 2 → ∀ n4, n4 < 2 → ∀ n5, n5 < 2 → ∀ n6, n6 < 2 → ∀ n7, n7 < 2 →
    okN n0 n1 n2 n3 n4 n5 n6 n7 = true →
    CC5NeutralCert.rowValid (enc8 n0 n1 n2 n3 n4 n5 n6 n7) = true := by
  decide

set_option synthInstance.maxSize 4000 in
theorem degOf_enc8_1 : ∀ n0, n0 < 2 → ∀ n1, n1 < 2 → ∀ n2, n2 < 2 →
    ∀ n3, n3 < 2 → ∀ n4, n4 < 2 → ∀ n5, n5 < 2 → ∀ n6, n6 < 2 → ∀ n7, n7 < 2 →
    CC5NeutralCert.degOf (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 1 = n0 + n2 := by
  decide

set_option synthInstance.maxSize 4000 in
theorem degOf_enc8_2 : ∀ n0, n0 < 2 → ∀ n1, n1 < 2 → ∀ n2, n2 < 2 →
    ∀ n3, n3 < 2 → ∀ n4, n4 < 2 → ∀ n5, n5 < 2 → ∀ n6, n6 < 2 → ∀ n7, n7 < 2 →
    CC5NeutralCert.degOf (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 2 = n3 + n4 := by
  decide

set_option synthInstance.maxSize 4000 in
theorem degOf_enc8_3 : ∀ n0, n0 < 2 → ∀ n1, n1 < 2 → ∀ n2, n2 < 2 →
    ∀ n3, n3 < 2 → ∀ n4, n4 < 2 → ∀ n5, n5 < 2 → ∀ n6, n6 < 2 → ∀ n7, n7 < 2 →
    CC5NeutralCert.degOf (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 3 = n5 + n6 := by
  decide

set_option synthInstance.maxSize 4000 in
theorem degOf_enc8_4 : ∀ n0, n0 < 2 → ∀ n1, n1 < 2 → ∀ n2, n2 < 2 →
    ∀ n3, n3 < 2 → ∀ n4, n4 < 2 → ∀ n5, n5 < 2 → ∀ n6, n6 < 2 → ∀ n7, n7 < 2 →
    CC5NeutralCert.degOf (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 4 = n3 + n7 := by
  decide

set_option synthInstance.maxSize 4000 in
theorem degOf_enc8_0 : ∀ n0, n0 < 2 → ∀ n1, n1 < 2 → ∀ n2, n2 < 2 →
    ∀ n3, n3 < 2 → ∀ n4, n4 < 2 → ∀ n5, n5 < 2 → ∀ n6, n6 < 2 → ∀ n7, n7 < 2 →
    CC5NeutralCert.degOf (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 0 = n0 + n1 := by
  decide

theorem expo_lt (r : Nat) : CC5NeutralCert.expo r < 32 := by
  unfold CC5NeutralCert.expo
  split_ifs <;> omega

set_option synthInstance.maxSize 4000 in
/-- Exposure bits of an eight-bit row: bit `j` of `CC5NeutralCert.expo` is set iff the
terminal of bit `j` has no internal row edge. -/
theorem expo_bit_enc8 : ∀ n0, n0 < 2 → ∀ n1, n1 < 2 → ∀ n2, n2 < 2 →
    ∀ n3, n3 < 2 → ∀ n4, n4 < 2 → ∀ n5, n5 < 2 → ∀ n6, n6 < 2 → ∀ n7, n7 < 2 →
    CC5NeutralCert.bitAt (CC5NeutralCert.expo (enc8 n0 n1 n2 n3 n4 n5 n6 n7)) 0 = (if n0 + n2 = 0 then 1 else 0) ∧
    CC5NeutralCert.bitAt (CC5NeutralCert.expo (enc8 n0 n1 n2 n3 n4 n5 n6 n7)) 1 = (if n3 + n4 = 0 then 1 else 0) ∧
    CC5NeutralCert.bitAt (CC5NeutralCert.expo (enc8 n0 n1 n2 n3 n4 n5 n6 n7)) 2 = (if n5 + n6 = 0 then 1 else 0) ∧
    CC5NeutralCert.bitAt (CC5NeutralCert.expo (enc8 n0 n1 n2 n3 n4 n5 n6 n7)) 3 = (if n3 + n7 = 0 then 1 else 0) ∧
    CC5NeutralCert.bitAt (CC5NeutralCert.expo (enc8 n0 n1 n2 n3 n4 n5 n6 n7)) 4 = (if n0 + n1 = 0 then 1 else 0) := by
  decide

set_option synthInstance.maxSize 4000 in
/-- Expose-mask formula: the five terminal bits as one `Nat`. -/
theorem expo_enc8_eq : ∀ n0, n0 < 2 → ∀ n1, n1 < 2 → ∀ n2, n2 < 2 →
    ∀ n3, n3 < 2 → ∀ n4, n4 < 2 → ∀ n5, n5 < 2 → ∀ n6, n6 < 2 → ∀ n7, n7 < 2 →
    CC5NeutralCert.expo (enc8 n0 n1 n2 n3 n4 n5 n6 n7) =
      (if n0 + n2 = 0 then 1 else 0) + (if n3 + n4 = 0 then 2 else 0) +
      (if n5 + n6 = 0 then 4 else 0) + (if n3 + n7 = 0 then 8 else 0) +
      (if n0 + n1 = 0 then 16 else 0) := by
  decide

/-- Lane nibble of the input seam, on expose masks below `32`. -/
theorem inputLane4_enc : ∀ ea, ea < 32 → ∀ eb, eb < 32 →
    (inputLane4 (UInt32.ofNat ea) (UInt32.ofNat eb)).toNat =
      CC5NeutralCert.bitAt eb 1 + 2 * CC5NeutralCert.bitAt eb 3 + 4 * CC5NeutralCert.bitAt ea 3 + 8 * CC5NeutralCert.bitAt ea 4 := by
  decide

/-- Lane nibble of the output seam, on expose masks below `32`. -/
theorem outputLane4_enc : ∀ ea, ea < 32 → ∀ eb, eb < 32 →
    (outputLane4 (UInt32.ofNat ea) (UInt32.ofNat eb)).toNat =
      CC5NeutralCert.bitAt ea 0 + 2 * CC5NeutralCert.bitAt ea 1 + 4 * CC5NeutralCert.bitAt eb 4 + 8 * CC5NeutralCert.bitAt eb 0 := by
  decide

/-! ## Neutral pole edges and side rows of a matching -/

/-- The eight internal edges of the neutral pole, in `edgeEnds` order. -/
def nE : Fin 8 → Sym2 NVertexCC5 :=
  ![s(0, 1), s(0, 5), s(1, 6), s(2, 4), s(2, 5), s(3, 5), s(3, 6), s(4, 6)]

theorem nE_mem (k : Fin 8) : nE k ∈ nInternalEdges := by
  revert k; decide

theorem nE_injective : Function.Injective nE := by
  decide

theorem nE_surj (e : Sym2 NVertexCC5) (he : e ∈ nInternalEdges) : ∃ k, nE k = e := by
  unfold nInternalEdges at he
  simp only [List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
    ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]

/-- Vertex `v` of the pole on side `side` of the neutral column `c`. -/
def nVert {x y t : Nat} (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (hk : cc5DilutionWord x y t c = .neutral) (v : NVertexCC5) : CC5DilutionVertex x y t :=
  ⟨c, side, cc5DilutionNeutralCast hk v⟩

/-- Internal edge `k` of the side `side` of the neutral column `c`. -/
def nEdge {x y t : Nat} (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (hk : cc5DilutionWord x y t c = .neutral) (k : Fin 8) :
    Sym2 (CC5DilutionVertex x y t) :=
  Sym2.map (nVert c side hk) (nE k)

theorem nVert_injective {x y t : Nat} (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    Function.Injective (nVert c side hk) := by
  intro v w h
  unfold nVert at h
  have h2 := eq_of_heq (PSigma.mk.inj h).2
  exact cc5DilutionNeutralCast_injective hk (Prod.mk.inj h2).2

theorem nEdge_injective {x y t : Nat} (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    Function.Injective (nEdge c side hk) := by
  intro k1 k2 h
  exact nE_injective (Sym2.map.injective (nVert_injective c side hk) h)

theorem mem_nEdge_iff {x y t : Nat} (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) (k : Fin 8)
    (v : NVertexCC5) :
    nVert c side hk v ∈ nEdge c side hk k ↔ v ∈ nE k := by
  unfold nEdge
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, hav⟩
    rwa [nVert_injective c side hk hav] at ha
  · intro h
    exact ⟨v, h, rfl⟩

theorem local_surj (w : CC5DilutionKind) (hw : w = .neutral)
    (p : cc5DilutionLocalVertex w) :
    ∃ q : NVertexCC5, p = cc5DilutionNeutralCast hw q := by
  subst hw
  exact ⟨p, rfl⟩

theorem local_adj (w : CC5DilutionKind) (hw : w = .neutral) (p q : NVertexCC5) :
    (cc5DilutionLocalGraph w).Adj (cc5DilutionNeutralCast hw p)
        (cc5DilutionNeutralCast hw q) ↔ nGraphCC5.Adj p q := by
  subst hw
  exact Iff.rfl

/-- The side-`side` internal charged edges of a neutral column are exactly the
eight edges `nEdge k`. -/
theorem mem_internalSide_iff {x y t : Nat}
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (hk : cc5DilutionWord x y t c = .neutral) (e : Sym2 (CC5DilutionVertex x y t)) :
    e ∈ cc5D5LInternalSide_proved x y t c side ↔ ∃ k : Fin 8, nEdge c side hk k = e := by
  constructor
  · intro he
    unfold cc5D5LInternalSide_proved at he
    rw [Finset.mem_image] at he
    obtain ⟨e0, he0, rfl⟩ := he
    obtain ⟨p, q, rfl⟩ := sym2_exists e0
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he0
    obtain ⟨p', rfl⟩ := local_surj _ hk p
    obtain ⟨q', rfl⟩ := local_surj _ hk q
    have hadj : nGraphCC5.Adj p' q' := (local_adj _ hk p' q').1 he0
    have hmem : s(p', q') ∈ nInternalEdges := by
      rw [← nGraphCC5_edgeFinset_eq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hadj
    obtain ⟨k, hk'⟩ := nE_surj _ hmem
    refine ⟨k, ?_⟩
    unfold nEdge
    rw [hk', Sym2.map_mk]
    rfl
  · rintro ⟨k, rfl⟩
    obtain ⟨a, b, hab⟩ := sym2_exists (nE k)
    have hmem := nE_mem k
    rw [hab, ← nGraphCC5_edgeFinset_eq, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet] at hmem
    unfold cc5D5LInternalSide_proved
    rw [Finset.mem_image]
    refine ⟨s(cc5DilutionNeutralCast hk a, cc5DilutionNeutralCast hk b), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (local_adj _ hk a b).2 hmem
    · unfold nEdge
      rw [hab]
      rfl

/-- Coverage bit of internal edge `k` of one side by the matching `M`. -/
def nBit {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) (k : Fin 8) : Nat :=
  if nEdge c side hk k ∈ M.val then 1 else 0

theorem nBit_le {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) (k : Fin 8) :
    nBit M c side hk k ≤ 1 := by
  unfold nBit
  split <;> omega

theorem nBit_eq_one_iff {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) (k : Fin 8) :
    nBit M c side hk k = 1 ↔ nEdge c side hk k ∈ M.val := by
  unfold nBit
  by_cases h : nEdge c side hk k ∈ M.val <;> simp [h]

/-- Eight-bit side row of the matching `M` on the side `side` of column `c`. -/
def nRow {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) : Nat :=
  enc8 (nBit M c side hk 0) (nBit M c side hk 1) (nBit M c side hk 2) (nBit M c side hk 3)
    (nBit M c side hk 4) (nBit M c side hk 5) (nBit M c side hk 6) (nBit M c side hk 7)

/-- Matched internal edges of one side at pole vertex `v`, as edge indices. -/
def nIdx {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) (v : NVertexCC5) :
    Finset (Fin 8) :=
  Finset.univ.filter (fun k => v ∈ nE k ∧ nBit M c side hk k = 1)

theorem nIdx_card_le {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) (v : NVertexCC5) :
    (nIdx M c side hk v).card ≤ 1 := by
  have hS : (M.val.filter (fun e => nVert c side hk v ∈ e)).card = 1 :=
    M.property.2 (nVert c side hk v)
  have hsub : (nIdx M c side hk v).image (nEdge c side hk) ⊆
      M.val.filter (fun e => nVert c side hk v ∈ e) := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨k, hk', rfl⟩ := he
    rw [nIdx, Finset.mem_filter] at hk'
    rw [Finset.mem_filter]
    exact ⟨(nBit_eq_one_iff M c side hk k).1 hk'.2.2,
      (mem_nEdge_iff c side hk k v).2 hk'.2.1⟩
  rw [← Finset.card_image_of_injective _ (nEdge_injective c side hk)]
  have := Finset.card_le_card hsub
  rw [hS] at this
  exact this

theorem one_le_nIdx {x y t : Nat}
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) (v : NVertexCC5)
    (hv : ∀ s : DTerminal, v ≠ nTerminalVertex s) :
    1 ≤ (nIdx M c side hk v).card := by
  have hS : (M.val.filter (fun e => nVert c side hk v ∈ e)).card = 1 :=
    M.property.2 (nVert c side hk v)
  have hsub : M.val.filter (fun e => nVert c side hk v ∈ e) ⊆
      (nIdx M c side hk v).image (nEdge c side hk) := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨heM, hv'⟩ := he
    have hterm : ∀ s : DTerminal,
        cc5DilutionNeutralCast hk v ≠ cc5DilutionTerminal (cc5DilutionWord x y t c) s := by
      intro s h
      rw [← cc5DilutionNeutralCast_terminal hk s] at h
      exact hv s (cc5DilutionNeutralCast_injective hk h)
    have hint := d5lInternal_edge_internal_proved x y t hx ht M c side
      (cc5DilutionNeutralCast hk v) hterm e heM hv'
    obtain ⟨k, rfl⟩ := (mem_internalSide_iff c side hk e).1 hint
    rw [Finset.mem_image]
    refine ⟨k, ?_, rfl⟩
    rw [nIdx, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (mem_nEdge_iff c side hk k v).1 hv',
      (nBit_eq_one_iff M c side hk k).2 heM⟩
  have := Finset.card_le_card hsub
  rw [hS] at this
  exact le_trans this Finset.card_image_le

/-- Terminal exposure: the external edge of terminal `s` lies in `M` iff no
internal row edge at `s` is covered. -/
theorem ext_mem_iff_nIdx {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) (s : DTerminal) :
    d5lExtEdge_proved x y t c side s ∈ M.val ↔
      (nIdx M c side hk (nTerminalVertex s)).card = 0 := by
  have hTV : d5lTermV_proved x y t c side s = nVert c side hk (nTerminalVertex s) := by
    unfold d5lTermV_proved nVert
    rw [cc5DilutionNeutralCast_terminal hk s]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hext k hk'
    rw [nIdx, Finset.mem_filter] at hk'
    have hM : nEdge c side hk k ∈ M.val := (nBit_eq_one_iff M c side hk k).1 hk'.2.2
    have hI : nEdge c side hk k ∈ cc5D5LInternalSide_proved x y t c side :=
      (mem_internalSide_iff c side hk _).2 ⟨k, rfl⟩
    have hv : d5lTermV_proved x y t c side s ∈ nEdge c side hk k := by
      rw [hTV]
      exact (mem_nEdge_iff c side hk k _).2 hk'.2.1
    exact d5lTerminal_exposed_no_internal_proved x y t hx ht M c side s hext _ hI hv hM
  · intro hempty
    by_contra hext
    obtain ⟨e, heM, heI, hve⟩ :=
      d5lTerminal_unexposed_has_internal_proved x y t hx ht M c side s hext
    obtain ⟨k, rfl⟩ := (mem_internalSide_iff c side hk e).1 heI
    have hmem : k ∈ nIdx M c side hk (nTerminalVertex s) := by
      rw [nIdx, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, (nBit_eq_one_iff M c side hk k).2 heM⟩
      apply (mem_nEdge_iff c side hk k _).1
      rw [← hTV]
      exact hve
    exact hempty k hmem


theorem nIdx_card_eq {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) (v : NVertexCC5) :
    (nIdx M c side hk v).card =
      ∑ k : Fin 8, if v ∈ nE k then nBit M c side hk k else 0 := by
  unfold nIdx
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl ?_
  intro k _
  by_cases hv : v ∈ nE k
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (nBit_le M c side hk k) with h0 | h1
    · simp [hv, h0]
    · simp [hv, h1]
  · simp [hv]

theorem card_nIdx_0 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (nIdx M c side hk 0).card = nBit M c side hk 0 + nBit M c side hk 1 := by
  rw [nIdx_card_eq, Fin.sum_univ_eight]
  simp [nE]

theorem card_nIdx_1 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (nIdx M c side hk 1).card = nBit M c side hk 0 + nBit M c side hk 2 := by
  rw [nIdx_card_eq, Fin.sum_univ_eight]
  simp [nE]

theorem card_nIdx_2 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (nIdx M c side hk 2).card = nBit M c side hk 3 + nBit M c side hk 4 := by
  rw [nIdx_card_eq, Fin.sum_univ_eight]
  simp [nE]

theorem card_nIdx_3 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (nIdx M c side hk 3).card = nBit M c side hk 5 + nBit M c side hk 6 := by
  rw [nIdx_card_eq, Fin.sum_univ_eight]
  simp [nE]

theorem card_nIdx_4 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (nIdx M c side hk 4).card = nBit M c side hk 3 + nBit M c side hk 7 := by
  rw [nIdx_card_eq, Fin.sum_univ_eight]
  simp [nE]

theorem card_nIdx_5 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (nIdx M c side hk 5).card = nBit M c side hk 1 + nBit M c side hk 4 + nBit M c side hk 5 := by
  rw [nIdx_card_eq, Fin.sum_univ_eight]
  simp [nE]

theorem card_nIdx_6 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (nIdx M c side hk 6).card = nBit M c side hk 2 + nBit M c side hk 6 + nBit M c side hk 7 := by
  rw [nIdx_card_eq, Fin.sum_univ_eight]
  simp [nE]

/-- The seven pole degree constraints of a side row. -/
theorem okN_nRow {x y t : Nat} (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    okN (nBit M c side hk 0) (nBit M c side hk 1) (nBit M c side hk 2) (nBit M c side hk 3)
      (nBit M c side hk 4) (nBit M c side hk 5) (nBit M c side hk 6) (nBit M c side hk 7) = true := by
  have hT : ∀ v : NVertexCC5, (∀ s : DTerminal, v ≠ nTerminalVertex s) →
      1 ≤ (nIdx M c side hk v).card := fun v hv => one_le_nIdx hx ht M c side hk v hv
  have h5 := one_le_nIdx hx ht M c side hk 5 (by intro s; cases s <;> decide)
  have h6 := one_le_nIdx hx ht M c side hk 6 (by intro s; cases s <;> decide)
  have u0 := nIdx_card_le M c side hk 0
  have u1 := nIdx_card_le M c side hk 1
  have u2 := nIdx_card_le M c side hk 2
  have u3 := nIdx_card_le M c side hk 3
  have u4 := nIdx_card_le M c side hk 4
  have u5 := nIdx_card_le M c side hk 5
  have u6 := nIdx_card_le M c side hk 6
  rw [card_nIdx_0] at u0
  rw [card_nIdx_1] at u1
  rw [card_nIdx_2] at u2
  rw [card_nIdx_3] at u3
  rw [card_nIdx_4] at u4
  rw [card_nIdx_5] at u5 h5
  rw [card_nIdx_6] at u6 h6
  simp only [okN, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem rowValid_nRow {x y t : Nat} (hx : 0 < x)
    (ht : 0 < t) (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.rowValid (nRow M c side hk) = true := by
  unfold nRow
  exact rowValid_of_okN (nBit M c side hk 0) (by have := nBit_le M c side hk 0; omega)
    (nBit M c side hk 1) (by have := nBit_le M c side hk 1; omega)
    (nBit M c side hk 2) (by have := nBit_le M c side hk 2; omega)
    (nBit M c side hk 3) (by have := nBit_le M c side hk 3; omega)
    (nBit M c side hk 4) (by have := nBit_le M c side hk 4; omega)
    (nBit M c side hk 5) (by have := nBit_le M c side hk 5; omega)
    (nBit M c side hk 6) (by have := nBit_le M c side hk 6; omega)
    (nBit M c side hk 7) (by have := nBit_le M c side hk 7; omega)
    (okN_nRow hx ht M c side hk)

theorem nRow_lt {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    nRow M c side hk < 256 := by
  unfold nRow enc8
  have := nBit_le M c side hk 0
  have := nBit_le M c side hk 1
  have := nBit_le M c side hk 2
  have := nBit_le M c side hk 3
  have := nBit_le M c side hk 4
  have := nBit_le M c side hk 5
  have := nBit_le M c side hk 6
  have := nBit_le M c side hk 7
  omega

/-- The exposure mask of a side row, written with the five terminal conditions. -/
theorem expo_nRow {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.expo (nRow M c side hk) =
      (if nBit M c side hk 0 + nBit M c side hk 2 = 0 then 1 else 0) +
      (if nBit M c side hk 3 + nBit M c side hk 4 = 0 then 2 else 0) +
      (if nBit M c side hk 5 + nBit M c side hk 6 = 0 then 4 else 0) +
      (if nBit M c side hk 3 + nBit M c side hk 7 = 0 then 8 else 0) +
      (if nBit M c side hk 0 + nBit M c side hk 1 = 0 then 16 else 0) := by
  unfold nRow
  exact expo_enc8_eq (nBit M c side hk 0) (by have := nBit_le M c side hk 0; omega)
    (nBit M c side hk 1) (by have := nBit_le M c side hk 1; omega)
    (nBit M c side hk 2) (by have := nBit_le M c side hk 2; omega)
    (nBit M c side hk 3) (by have := nBit_le M c side hk 3; omega)
    (nBit M c side hk 4) (by have := nBit_le M c side hk 4; omega)
    (nBit M c side hk 5) (by have := nBit_le M c side hk 5; omega)
    (nBit M c side hk 6) (by have := nBit_le M c side hk 6; omega)
    (nBit M c side hk 7) (by have := nBit_le M c side hk 7; omega)

theorem card_term_u {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (nIdx M c side hk (nTerminalVertex DTerminal.u)).card = nBit M c side hk 0 + nBit M c side hk 2 :=
  card_nIdx_1 M c side hk

theorem card_term_v {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (nIdx M c side hk (nTerminalVertex DTerminal.v)).card = nBit M c side hk 3 + nBit M c side hk 4 :=
  card_nIdx_2 M c side hk

theorem card_term_w {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (nIdx M c side hk (nTerminalVertex DTerminal.w)).card = nBit M c side hk 5 + nBit M c side hk 6 :=
  card_nIdx_3 M c side hk

theorem card_term_x {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (nIdx M c side hk (nTerminalVertex DTerminal.x)).card = nBit M c side hk 3 + nBit M c side hk 7 :=
  card_nIdx_4 M c side hk

theorem card_term_y {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (nIdx M c side hk (nTerminalVertex DTerminal.y)).card = nBit M c side hk 0 + nBit M c side hk 1 :=
  card_nIdx_0 M c side hk

/-- Terminal exposure bits of a side row are the external-edge memberships. -/
theorem expo_bit_u {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (CC5NeutralCert.expo (nRow M c side hk)) 0 =
      if d5lExtEdge_proved x y t c side .u ∈ M.val then 1 else 0 := by
  have hb := (expo_bit_enc8 (nBit M c side hk 0) (by have := nBit_le M c side hk 0; omega)
    (nBit M c side hk 1) (by have := nBit_le M c side hk 1; omega)
    (nBit M c side hk 2) (by have := nBit_le M c side hk 2; omega)
    (nBit M c side hk 3) (by have := nBit_le M c side hk 3; omega)
    (nBit M c side hk 4) (by have := nBit_le M c side hk 4; omega)
    (nBit M c side hk 5) (by have := nBit_le M c side hk 5; omega)
    (nBit M c side hk 6) (by have := nBit_le M c side hk 6; omega)
    (nBit M c side hk 7) (by have := nBit_le M c side hk 7; omega)).1
  have hiff := ext_mem_iff_nIdx hx ht M c side hk .u
  rw [card_term_u] at hiff
  unfold nRow
  rw [hb]
  simp only [hiff]

theorem expo_bit_v {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (CC5NeutralCert.expo (nRow M c side hk)) 1 =
      if d5lExtEdge_proved x y t c side .v ∈ M.val then 1 else 0 := by
  have hb := (expo_bit_enc8 (nBit M c side hk 0) (by have := nBit_le M c side hk 0; omega)
    (nBit M c side hk 1) (by have := nBit_le M c side hk 1; omega)
    (nBit M c side hk 2) (by have := nBit_le M c side hk 2; omega)
    (nBit M c side hk 3) (by have := nBit_le M c side hk 3; omega)
    (nBit M c side hk 4) (by have := nBit_le M c side hk 4; omega)
    (nBit M c side hk 5) (by have := nBit_le M c side hk 5; omega)
    (nBit M c side hk 6) (by have := nBit_le M c side hk 6; omega)
    (nBit M c side hk 7) (by have := nBit_le M c side hk 7; omega)).2.1
  have hiff := ext_mem_iff_nIdx hx ht M c side hk .v
  rw [card_term_v] at hiff
  unfold nRow
  rw [hb]
  simp only [hiff]

theorem expo_bit_w {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (CC5NeutralCert.expo (nRow M c side hk)) 2 =
      if d5lExtEdge_proved x y t c side .w ∈ M.val then 1 else 0 := by
  have hb := (expo_bit_enc8 (nBit M c side hk 0) (by have := nBit_le M c side hk 0; omega)
    (nBit M c side hk 1) (by have := nBit_le M c side hk 1; omega)
    (nBit M c side hk 2) (by have := nBit_le M c side hk 2; omega)
    (nBit M c side hk 3) (by have := nBit_le M c side hk 3; omega)
    (nBit M c side hk 4) (by have := nBit_le M c side hk 4; omega)
    (nBit M c side hk 5) (by have := nBit_le M c side hk 5; omega)
    (nBit M c side hk 6) (by have := nBit_le M c side hk 6; omega)
    (nBit M c side hk 7) (by have := nBit_le M c side hk 7; omega)).2.2.1
  have hiff := ext_mem_iff_nIdx hx ht M c side hk .w
  rw [card_term_w] at hiff
  unfold nRow
  rw [hb]
  simp only [hiff]

theorem expo_bit_x {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (CC5NeutralCert.expo (nRow M c side hk)) 3 =
      if d5lExtEdge_proved x y t c side .x ∈ M.val then 1 else 0 := by
  have hb := (expo_bit_enc8 (nBit M c side hk 0) (by have := nBit_le M c side hk 0; omega)
    (nBit M c side hk 1) (by have := nBit_le M c side hk 1; omega)
    (nBit M c side hk 2) (by have := nBit_le M c side hk 2; omega)
    (nBit M c side hk 3) (by have := nBit_le M c side hk 3; omega)
    (nBit M c side hk 4) (by have := nBit_le M c side hk 4; omega)
    (nBit M c side hk 5) (by have := nBit_le M c side hk 5; omega)
    (nBit M c side hk 6) (by have := nBit_le M c side hk 6; omega)
    (nBit M c side hk 7) (by have := nBit_le M c side hk 7; omega)).2.2.2.1
  have hiff := ext_mem_iff_nIdx hx ht M c side hk .x
  rw [card_term_x] at hiff
  unfold nRow
  rw [hb]
  simp only [hiff]

theorem expo_bit_y {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (CC5NeutralCert.expo (nRow M c side hk)) 4 =
      if d5lExtEdge_proved x y t c side .y ∈ M.val then 1 else 0 := by
  have hb := (expo_bit_enc8 (nBit M c side hk 0) (by have := nBit_le M c side hk 0; omega)
    (nBit M c side hk 1) (by have := nBit_le M c side hk 1; omega)
    (nBit M c side hk 2) (by have := nBit_le M c side hk 2; omega)
    (nBit M c side hk 3) (by have := nBit_le M c side hk 3; omega)
    (nBit M c side hk 4) (by have := nBit_le M c side hk 4; omega)
    (nBit M c side hk 5) (by have := nBit_le M c side hk 5; omega)
    (nBit M c side hk 6) (by have := nBit_le M c side hk 6; omega)
    (nBit M c side hk 7) (by have := nBit_le M c side hk 7; omega)).2.2.2.2
  have hiff := ext_mem_iff_nIdx hx ht M c side hk .y
  rw [card_term_y] at hiff
  unfold nRow
  rw [hb]
  simp only [hiff]

/-- Five exposure conditions packed as a mask. -/
theorem mask5_eq (P1 P2 P3 P4 P5 : Prop) [Decidable P1] [Decidable P2] [Decidable P3]
    [Decidable P4] [Decidable P5] :
    UInt32.ofNat ((if P1 then 1 else 0) + (if P2 then 2 else 0) + (if P3 then 4 else 0) +
        (if P4 then 8 else 0) + (if P5 then 16 else 0)) =
      ((if P1 then 1 else 0) ||| (if P2 then 2 else 0) ||| (if P3 then 4 else 0) |||
        (if P4 then 8 else 0) ||| (if P5 then 16 else 0) : UInt32) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> by_cases h4 : P4 <;>
    by_cases h5 : P5 <;> simp only [h1, h2, h3, h4, h5, ite_true, ite_false] <;> rfl

theorem d5lAMask_eq_nRow {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral) :
    d5lAMask_proved x y t M c = UInt32.ofNat (CC5NeutralCert.expo (nRow M c .A hk)) := by
  rw [expo_nRow]
  have hu := ext_mem_iff_nIdx hx ht M c .A hk .u
  have hv := ext_mem_iff_nIdx hx ht M c .A hk .v
  have hw := ext_mem_iff_nIdx hx ht M c .A hk .w
  have hxx := ext_mem_iff_nIdx hx ht M c .A hk .x
  have hy := ext_mem_iff_nIdx hx ht M c .A hk .y
  rw [card_term_u] at hu
  rw [card_term_v] at hv
  rw [card_term_w] at hw
  rw [card_term_x] at hxx
  rw [card_term_y] at hy
  unfold d5lAMask_proved
  simp only [← hu, ← hv, ← hw, ← hxx, ← hy, decide_eq_true_eq]
  exact (mask5_eq _ _ _ _ _).symm

theorem d5lBMask_eq_nRow {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral) :
    d5lBMask_proved x y t M c = UInt32.ofNat (CC5NeutralCert.expo (nRow M c .B hk)) := by
  rw [expo_nRow]
  have hu := ext_mem_iff_nIdx hx ht M c .B hk .u
  have hv := ext_mem_iff_nIdx hx ht M c .B hk .v
  have hw := ext_mem_iff_nIdx hx ht M c .B hk .w
  have hxx := ext_mem_iff_nIdx hx ht M c .B hk .x
  have hy := ext_mem_iff_nIdx hx ht M c .B hk .y
  rw [card_term_u] at hu
  rw [card_term_v] at hv
  rw [card_term_w] at hw
  rw [card_term_x] at hxx
  rw [card_term_y] at hy
  unfold d5lBMask_proved
  simp only [← hu, ← hv, ← hw, ← hxx, ← hy, decide_eq_true_eq]
  exact (mask5_eq _ _ _ _ _).symm

/-! ## Bit facts for the uncovered count -/

theorem bitAt_eq_ite (n k : Nat) : CC5NeutralCert.bitAt n k = if n.testBit k then 1 else 0 := by
  unfold CC5NeutralCert.bitAt
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : n / 2 ^ k % 2 = 1
  · simp [h]
  · simp only [h, ite_false, decide_eq_true_eq]
    omega

theorem bitAt_or (x y k : Nat) : CC5NeutralCert.bitAt (x ||| y) k = CC5NeutralCert.bitAt x k ||| CC5NeutralCert.bitAt y k := by
  rw [bitAt_eq_ite, bitAt_eq_ite, bitAt_eq_ite, Nat.testBit_or]
  cases x.testBit k <;> cases y.testBit k <;> decide

theorem popc_eq (n : Nat) : CC5NeutralCert.popc n = CC5NeutralCert.bitAt n 0 + CC5NeutralCert.bitAt n 1 + CC5NeutralCert.bitAt n 2 + CC5NeutralCert.bitAt n 3 +
    CC5NeutralCert.bitAt n 4 + CC5NeutralCert.bitAt n 5 + CC5NeutralCert.bitAt n 6 + CC5NeutralCert.bitAt n 7 := by
  unfold CC5NeutralCert.popc
  simp [List.range_succ]

theorem bitAt_enc8_5 (n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (h0 : n0 ≤ 1) (h1 : n1 ≤ 1) (h2 : n2 ≤ 1) (h3 : n3 ≤ 1) (h4 : n4 ≤ 1) (h5 : n5 ≤ 1) :
    CC5NeutralCert.bitAt (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 5 = n5 := by
  unfold CC5NeutralCert.bitAt enc8; omega

theorem bitAt_enc8_6 (n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (h0 : n0 ≤ 1) (h1 : n1 ≤ 1) (h2 : n2 ≤ 1) (h3 : n3 ≤ 1) (h4 : n4 ≤ 1) (h5 : n5 ≤ 1) (h6 : n6 ≤ 1) :
    CC5NeutralCert.bitAt (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 6 = n6 := by
  unfold CC5NeutralCert.bitAt enc8; omega

theorem bitAt_enc8_7 (n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (h0 : n0 ≤ 1) (h1 : n1 ≤ 1) (h2 : n2 ≤ 1) (h3 : n3 ≤ 1) (h4 : n4 ≤ 1) (h5 : n5 ≤ 1) (h6 : n6 ≤ 1) (h7 : n7 ≤ 1) :
    CC5NeutralCert.bitAt (enc8 n0 n1 n2 n3 n4 n5 n6 n7) 7 = n7 := by
  unfold CC5NeutralCert.bitAt enc8; omega

theorem bitAt_nRow_0 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (nRow M c side hk) 0 = nBit M c side hk 0 := by
  unfold nRow
  exact bitAt_enc8_0 _ _ _ _ _ _ _ _ (nBit_le M c side hk 0)

theorem bitAt_nRow_1 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (nRow M c side hk) 1 = nBit M c side hk 1 := by
  unfold nRow
  exact bitAt_enc8_1 _ _ _ _ _ _ _ _ (nBit_le M c side hk 0) (nBit_le M c side hk 1)

theorem bitAt_nRow_2 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (nRow M c side hk) 2 = nBit M c side hk 2 := by
  unfold nRow
  exact bitAt_enc8_2 _ _ _ _ _ _ _ _ (nBit_le M c side hk 0) (nBit_le M c side hk 1) (nBit_le M c side hk 2)

theorem bitAt_nRow_3 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (nRow M c side hk) 3 = nBit M c side hk 3 := by
  unfold nRow
  exact bitAt_enc8_3 _ _ _ _ _ _ _ _ (nBit_le M c side hk 0) (nBit_le M c side hk 1) (nBit_le M c side hk 2) (nBit_le M c side hk 3)

theorem bitAt_nRow_4 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (nRow M c side hk) 4 = nBit M c side hk 4 := by
  unfold nRow
  exact bitAt_enc8_4 _ _ _ _ _ _ _ _ (nBit_le M c side hk 0) (nBit_le M c side hk 1) (nBit_le M c side hk 2) (nBit_le M c side hk 3) (nBit_le M c side hk 4)

theorem bitAt_nRow_5 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (nRow M c side hk) 5 = nBit M c side hk 5 := by
  unfold nRow
  exact bitAt_enc8_5 _ _ _ _ _ _ _ _ (nBit_le M c side hk 0) (nBit_le M c side hk 1) (nBit_le M c side hk 2) (nBit_le M c side hk 3) (nBit_le M c side hk 4) (nBit_le M c side hk 5)

theorem bitAt_nRow_6 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (nRow M c side hk) 6 = nBit M c side hk 6 := by
  unfold nRow
  exact bitAt_enc8_6 _ _ _ _ _ _ _ _ (nBit_le M c side hk 0) (nBit_le M c side hk 1) (nBit_le M c side hk 2) (nBit_le M c side hk 3) (nBit_le M c side hk 4) (nBit_le M c side hk 5) (nBit_le M c side hk 6)

theorem bitAt_nRow_7 {x y t : Nat}
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.bitAt (nRow M c side hk) 7 = nBit M c side hk 7 := by
  unfold nRow
  exact bitAt_enc8_7 _ _ _ _ _ _ _ _ (nBit_le M c side hk 0) (nBit_le M c side hk 1) (nBit_le M c side hk 2) (nBit_le M c side hk 3) (nBit_le M c side hk 4) (nBit_le M c side hk 5) (nBit_le M c side hk 6) (nBit_le M c side hk 7)

/-- The three matchings jointly cover internal edge `k` of a side. -/
theorem nBit_or3 {x y t : Nat}
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) (k : Fin 8) :
    nBit M0 c side hk k ||| nBit M1 c side hk k ||| nBit M2 c side hk k =
      if nEdge c side hk k ∈ M0.val ∪ M1.val ∪ M2.val then 1 else 0 := by
  unfold nBit
  by_cases h0 : nEdge c side hk k ∈ M0.val <;> by_cases h1 : nEdge c side hk k ∈ M1.val <;>
    by_cases h2 : nEdge c side hk k ∈ M2.val <;> simp [h0, h1, h2]

/-- Row-OR bit `k` equals the union coverage of edge `k`. -/
theorem bitAt_rowOr {x y t : Nat}
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) (k : Fin 8) (j : Nat)
    (hj : CC5NeutralCert.bitAt (nRow M0 c side hk) j = nBit M0 c side hk k)
    (hj1 : CC5NeutralCert.bitAt (nRow M1 c side hk) j = nBit M1 c side hk k)
    (hj2 : CC5NeutralCert.bitAt (nRow M2 c side hk) j = nBit M2 c side hk k) :
    CC5NeutralCert.bitAt (nRow M0 c side hk ||| nRow M1 c side hk ||| nRow M2 c side hk) j =
      if nEdge c side hk k ∈ M0.val ∪ M1.val ∪ M2.val then 1 else 0 := by
  rw [bitAt_or, bitAt_or, hj, hj1, hj2, nBit_or3]

theorem ite_not_add (P : Prop) [Decidable P] :
    (if ¬P then 1 else 0) + (if P then 1 else 0) = (1 : Nat) := by
  by_cases h : P <;> simp [h]

/-- Per-side uncovered internal count, as a sum over the eight internal edges. -/
theorem card_IA_sdiff {x y t : Nat}
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) (c : Fin (cc5DilutionColumnCount x y t))
    (side : CC5Side) (hk : cc5DilutionWord x y t c = .neutral) :
    (cc5D5LInternalSide_proved x y t c side \ (M0.val ∪ M1.val ∪ M2.val)).card =
      8 - CC5NeutralCert.popc (nRow M0 c side hk ||| nRow M1 c side hk ||| nRow M2 c side hk) := by
  have hpiece : cc5D5LInternalSide_proved x y t c side \ (M0.val ∪ M1.val ∪ M2.val) =
      (Finset.univ.filter fun k : Fin 8 => nEdge c side hk k ∉ M0.val ∪ M1.val ∪ M2.val).image
        (nEdge c side hk) := by
    ext e
    constructor
    · intro he
      rw [Finset.mem_sdiff] at he
      obtain ⟨k, rfl⟩ := (mem_internalSide_iff c side hk e).1 he.1
      exact Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, he.2⟩, rfl⟩
    · intro he
      obtain ⟨k, hk', rfl⟩ := Finset.mem_image.1 he
      rw [Finset.mem_filter] at hk'
      exact Finset.mem_sdiff.2 ⟨(mem_internalSide_iff c side hk _).2 ⟨k, rfl⟩, hk'.2⟩
  rw [hpiece, Finset.card_image_of_injective _ (nEdge_injective c side hk), Finset.card_filter,
    Fin.sum_univ_eight, popc_eq]
  have e0 := bitAt_rowOr M0 M1 M2 c side hk 0 0 (bitAt_nRow_0 M0 c side hk)
    (bitAt_nRow_0 M1 c side hk) (bitAt_nRow_0 M2 c side hk)
  have e1 := bitAt_rowOr M0 M1 M2 c side hk 1 1 (bitAt_nRow_1 M0 c side hk)
    (bitAt_nRow_1 M1 c side hk) (bitAt_nRow_1 M2 c side hk)
  have e2 := bitAt_rowOr M0 M1 M2 c side hk 2 2 (bitAt_nRow_2 M0 c side hk)
    (bitAt_nRow_2 M1 c side hk) (bitAt_nRow_2 M2 c side hk)
  have e3 := bitAt_rowOr M0 M1 M2 c side hk 3 3 (bitAt_nRow_3 M0 c side hk)
    (bitAt_nRow_3 M1 c side hk) (bitAt_nRow_3 M2 c side hk)
  have e4 := bitAt_rowOr M0 M1 M2 c side hk 4 4 (bitAt_nRow_4 M0 c side hk)
    (bitAt_nRow_4 M1 c side hk) (bitAt_nRow_4 M2 c side hk)
  have e5 := bitAt_rowOr M0 M1 M2 c side hk 5 5 (bitAt_nRow_5 M0 c side hk)
    (bitAt_nRow_5 M1 c side hk) (bitAt_nRow_5 M2 c side hk)
  have e6 := bitAt_rowOr M0 M1 M2 c side hk 6 6 (bitAt_nRow_6 M0 c side hk)
    (bitAt_nRow_6 M1 c side hk) (bitAt_nRow_6 M2 c side hk)
  have e7 := bitAt_rowOr M0 M1 M2 c side hk 7 7 (bitAt_nRow_7 M0 c side hk)
    (bitAt_nRow_7 M1 c side hk) (bitAt_nRow_7 M2 c side hk)
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  have f0 := ite_not_add (nEdge c side hk 0 ∈ M0.val ∪ M1.val ∪ M2.val)
  have f1 := ite_not_add (nEdge c side hk 1 ∈ M0.val ∪ M1.val ∪ M2.val)
  have f2 := ite_not_add (nEdge c side hk 2 ∈ M0.val ∪ M1.val ∪ M2.val)
  have f3 := ite_not_add (nEdge c side hk 3 ∈ M0.val ∪ M1.val ∪ M2.val)
  have f4 := ite_not_add (nEdge c side hk 4 ∈ M0.val ∪ M1.val ∪ M2.val)
  have f5 := ite_not_add (nEdge c side hk 5 ∈ M0.val ∪ M1.val ∪ M2.val)
  have f6 := ite_not_add (nEdge c side hk 6 ∈ M0.val ∪ M1.val ∪ M2.val)
  have f7 := ite_not_add (nEdge c side hk 7 ∈ M0.val ∪ M1.val ∪ M2.val)
  omega

/-! ## Rung, lanes and the charged decomposition -/

theorem bitAt_comb (p q r s : Nat) (hp : p < 2) (hq : q < 2) (hr : r < 2) (hs : s < 2) :
    CC5NeutralCert.bitAt (p + 2 * q + 4 * r + 8 * s) 0 = p ∧
    CC5NeutralCert.bitAt (p + 2 * q + 4 * r + 8 * s) 1 = q ∧
    CC5NeutralCert.bitAt (p + 2 * q + 4 * r + 8 * s) 2 = r ∧
    CC5NeutralCert.bitAt (p + 2 * q + 4 * r + 8 * s) 3 = s := by
  unfold CC5NeutralCert.bitAt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Output-lane bits are exposure bits: lanes 0,1 read side `A`, lanes 2,3 read side `B`. -/
theorem outNib_bits (ra rb : Nat) :
    CC5NeutralCert.bitAt (CC5NeutralCert.outNib ra rb) 0 = CC5NeutralCert.bitAt (CC5NeutralCert.expo ra) 0 ∧
    CC5NeutralCert.bitAt (CC5NeutralCert.outNib ra rb) 1 = CC5NeutralCert.bitAt (CC5NeutralCert.expo ra) 1 ∧
    CC5NeutralCert.bitAt (CC5NeutralCert.outNib ra rb) 2 = CC5NeutralCert.bitAt (CC5NeutralCert.expo rb) 4 ∧
    CC5NeutralCert.bitAt (CC5NeutralCert.outNib ra rb) 3 = CC5NeutralCert.bitAt (CC5NeutralCert.expo rb) 0 := by
  unfold CC5NeutralCert.outNib
  exact bitAt_comb _ _ _ _ (CC5NeutralCert.bitAt_lt _ _ |> fun h => by omega)
    (by have := CC5NeutralCert.bitAt_lt (CC5NeutralCert.expo ra) 1; omega)
    (by have := CC5NeutralCert.bitAt_lt (CC5NeutralCert.expo rb) 4; omega)
    (by have := CC5NeutralCert.bitAt_lt (CC5NeutralCert.expo rb) 0; omega)

theorem ite_lane (P0 P1 P2 : Prop) [Decidable P0] [Decidable P1] [Decidable P2] :
    (if ((if P0 then 1 else 0 : Nat) == 0 && (if P1 then 1 else 0 : Nat) == 0 &&
        (if P2 then 1 else 0 : Nat) == 0) = true then (1 : Nat) else 0) =
      if P0 ∨ P1 ∨ P2 then 0 else 1 := by
  by_cases h0 : P0 <;> by_cases h1 : P1 <;> by_cases h2 : P2 <;> simp [h0, h1, h2]

/-- Rung edge: its two endpoints are the `w` terminals of the two sides. -/
theorem rung_mem_side {x y t : Nat} (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) :
    ∃ z ∈ cc5DilutionRungEdge x y t c, z.2.1 = side := by
  cases side
  · exact ⟨⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩,
      Sym2.mem_mk_left _ _, rfl⟩
  · exact ⟨⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩,
      Sym2.mem_mk_right _ _, rfl⟩

theorem rung_other_side {x y t : Nat} (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) :
    ∃ z ∈ cc5DilutionRungEdge x y t c, z.2.1 ≠ side := by
  cases side
  · obtain ⟨z, hz, hzs⟩ := rung_mem_side c .B
    exact ⟨z, hz, by rw [hzs]; decide⟩
  · obtain ⟨z, hz, hzs⟩ := rung_mem_side c .A
    exact ⟨z, hz, by rw [hzs]; decide⟩

theorem rung_col {x y t : Nat} (c : Fin (cc5DilutionColumnCount x y t)) :
    ∀ z ∈ cc5DilutionRungEdge x y t c, z.1 = c := by
  intro z hz
  unfold cc5DilutionRungEdge at hz
  rcases Sym2.mem_iff.1 hz with rfl | rfl <;> rfl

theorem card_rung_sdiff {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral) :
    ({cc5DilutionRungEdge x y t c} \ (M0.val ∪ M1.val ∪ M2.val)).card =
      if CC5NeutralCert.wBit (nRow M0 c .A hk) + CC5NeutralCert.wBit (nRow M1 c .A hk) +
          CC5NeutralCert.wBit (nRow M2 c .A hk) == 0 then 1 else 0 := by
  have hw : ∀ M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t),
      CC5NeutralCert.wBit (nRow M c .A hk) =
        if cc5DilutionRungEdge x y t c ∈ M.val then 1 else 0 := by
    intro M
    unfold CC5NeutralCert.wBit
    rw [expo_bit_w hx ht M c .A hk, d5lExtEdge_rungA_proved]
  rw [hw, hw, hw]
  have key : ({cc5DilutionRungEdge x y t c} \ (M0.val ∪ M1.val ∪ M2.val)).card =
      if cc5DilutionRungEdge x y t c ∈ M0.val ∪ M1.val ∪ M2.val then 0 else 1 := by
    split_ifs with h
    · rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
      exact h
    · rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.2 h),
        Finset.card_singleton]
  rw [key]
  by_cases h0 : cc5DilutionRungEdge x y t c ∈ M0.val <;>
    by_cases h1 : cc5DilutionRungEdge x y t c ∈ M1.val <;>
    by_cases h2 : cc5DilutionRungEdge x y t c ∈ M2.val <;>
    simp [h0, h1, h2, Finset.mem_union]

/-- Column-`c` endpoint signature of the four output lanes. -/
def laneSig : Fin 4 → CC5Side × DTerminal :=
  ![(.A, .u), (.A, .v), (.B, .y), (.B, .u)]

theorem laneSig_injective : Function.Injective laneSig := by
  decide

theorem sameIdx {x y t : Nat} {c : Fin (cc5DilutionColumnCount x y t)} (σ σ' : CC5Side)
    (s s' : DTerminal)
    (h : (⟨c, (σ, cc5DilutionTerminal (cc5DilutionWord x y t c) s)⟩ :
        CC5DilutionVertex x y t) = ⟨c, (σ', cc5DilutionTerminal (cc5DilutionWord x y t c) s')⟩) :
    σ = σ' ∧ s = s' := by
  have h2 := eq_of_heq (PSigma.mk.inj h).2
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  exact ⟨h3, cc5DilutionTerminal_injective _ h4⟩

/-- Each output lane has a column-`c` endpoint given by `laneSig`, and its other
endpoint lies in the next column. -/
theorem lane_first {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    ∃ w : CC5DilutionVertex x y t, w.1 = cc5DilutionNext x y t c ∧
      cc5DilutionLaneEdge x y t c l = s(⟨c, ((laneSig l).1,
        cc5DilutionTerminal (cc5DilutionWord x y t c) (laneSig l).2)⟩, w) := by
  fin_cases l
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

theorem lane_injective {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (c : Fin (cc5DilutionColumnCount x y t)) :
    Function.Injective (cc5DilutionLaneEdge x y t c) := by
  have hnext := cc5D5LNext_ne_proved x y t hx ht c
  intro l1 l2 h
  obtain ⟨w1, hw1, e1⟩ := lane_first c l1
  obtain ⟨w2, hw2, e2⟩ := lane_first c l2
  rw [e1, e2, Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · apply laneSig_injective
    exact Prod.ext (sameIdx _ _ _ _ h1).1 (sameIdx _ _ _ _ h1).2
  · exact absurd (hw2.symm.trans (congrArg PSigma.fst h1).symm) hnext

theorem card_lanes_sdiff {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    (cc5D5LChargedLanes_proved x y t c \ (M0.val ∪ M1.val ∪ M2.val)).card =
      (if cc5DilutionLaneEdge x y t c 0 ∈ M0.val ∪ M1.val ∪ M2.val then 0 else 1) +
      (if cc5DilutionLaneEdge x y t c 1 ∈ M0.val ∪ M1.val ∪ M2.val then 0 else 1) +
      (if cc5DilutionLaneEdge x y t c 2 ∈ M0.val ∪ M1.val ∪ M2.val then 0 else 1) +
      (if cc5DilutionLaneEdge x y t c 3 ∈ M0.val ∪ M1.val ∪ M2.val then 0 else 1) := by
  have hpiece : cc5D5LChargedLanes_proved x y t c \ (M0.val ∪ M1.val ∪ M2.val) =
      (Finset.univ.filter fun l : Fin 4 =>
        cc5DilutionLaneEdge x y t c l ∉ M0.val ∪ M1.val ∪ M2.val).image
        (cc5DilutionLaneEdge x y t c) := by
    ext e
    constructor
    · intro he
      rw [Finset.mem_sdiff] at he
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 he.1
      exact Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, he.2⟩, rfl⟩
    · intro he
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 he
      rw [Finset.mem_filter] at hl
      exact Finset.mem_sdiff.2 ⟨Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩, hl.2⟩
  rw [hpiece, Finset.card_image_of_injective _ (lane_injective hx ht c), Finset.card_filter,
    Fin.sum_univ_four]
  simp only [ite_not]

/-- A conditional increment as a sum of indicators. -/
theorem foldl_range4_indicator (p : ℕ → Bool) :
    (List.range 4).foldl (fun acc l => if p l = true then acc + 1 else acc) 0 =
      (if p 0 = true then 1 else 0) + (if p 1 = true then 1 else 0) +
      (if p 2 = true then 1 else 0) + (if p 3 = true then 1 else 0) := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldl_cons, List.foldl_nil]
  split_ifs <;> omega

/-- The lane term of `uncovCount` on the rows of the three matchings. -/
theorem uncov_lanes {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral) :
    (List.range 4).foldl (fun acc l =>
        if CC5NeutralCert.bitAt (CC5NeutralCert.outNib (nRow M0 c .A hk) (nRow M0 c .B hk)) l == 0 &&
            CC5NeutralCert.bitAt (CC5NeutralCert.outNib (nRow M1 c .A hk) (nRow M1 c .B hk)) l == 0 &&
            CC5NeutralCert.bitAt (CC5NeutralCert.outNib (nRow M2 c .A hk) (nRow M2 c .B hk)) l == 0
        then acc + 1 else acc) 0 =
      (if cc5DilutionLaneEdge x y t c 0 ∈ M0.val ∪ M1.val ∪ M2.val then 0 else 1) +
      (if cc5DilutionLaneEdge x y t c 1 ∈ M0.val ∪ M1.val ∪ M2.val then 0 else 1) +
      (if cc5DilutionLaneEdge x y t c 2 ∈ M0.val ∪ M1.val ∪ M2.val then 0 else 1) +
      (if cc5DilutionLaneEdge x y t c 3 ∈ M0.val ∪ M1.val ∪ M2.val then 0 else 1) := by
  rw [foldl_range4_indicator]
  simp only [outNib_bits, expo_bit_u hx ht, expo_bit_v hx ht, expo_bit_y hx ht,
    d5lExtEdge_out0_proved, d5lExtEdge_out1_proved, d5lExtEdge_out2_proved,
    d5lExtEdge_out3_proved, Finset.mem_union, or_assoc]
  simp only [ite_lane]

theorem mem_IA_props {x y t : Nat}
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (hk : cc5DilutionWord x y t c = .neutral) (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ cc5D5LInternalSide_proved x y t c side) (z : CC5DilutionVertex x y t)
    (hz : z ∈ e) : z.1 = c ∧ z.2.1 = side := by
  obtain ⟨k, rfl⟩ := (mem_internalSide_iff c side hk e).1 he
  unfold nEdge at hz
  obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 hz
  exact ⟨rfl, rfl⟩

theorem disjoint_IA_sides {x y t : Nat}
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral) :
    Disjoint (cc5D5LInternalSide_proved x y t c .A)
      (cc5D5LInternalSide_proved x y t c .B) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨p, q, rfl⟩ := sym2_exists e
  have hA := (mem_IA_props c .A hk _ h1 p (Sym2.mem_mk_left p q)).2
  have hB := (mem_IA_props c .B hk _ h2 p (Sym2.mem_mk_left p q)).2
  exact absurd (hA.symm.trans hB) (by decide)

theorem disjoint_IA_rung {x y t : Nat}
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (hk : cc5DilutionWord x y t c = .neutral) :
    Disjoint (cc5D5LInternalSide_proved x y t c side) {cc5DilutionRungEdge x y t c} := by
  rw [Finset.disjoint_left]
  intro e he h
  rw [Finset.mem_singleton] at h
  obtain ⟨z, hz, hzs⟩ := rung_other_side c side
  rw [h] at he
  exact hzs (mem_IA_props c side hk _ he z hz).2

theorem lane_has_next {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    ∃ w ∈ cc5DilutionLaneEdge x y t c l, w.1 = cc5DilutionNext x y t c := by
  obtain ⟨w, hw, he⟩ := lane_first c l
  exact ⟨w, by rw [he]; exact Sym2.mem_mk_right _ _, hw⟩

theorem disjoint_IA_lanes {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side)
    (hk : cc5DilutionWord x y t c = .neutral) :
    Disjoint (cc5D5LInternalSide_proved x y t c side) (cc5D5LChargedLanes_proved x y t c) := by
  rw [Finset.disjoint_left]
  intro e he hl
  unfold cc5D5LChargedLanes_proved at hl
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨w, hw, hwn⟩ := lane_has_next c l
  have hc := (mem_IA_props c side hk _ he w hw).1
  exact cc5D5LNext_ne_proved x y t hx ht c (hwn.symm.trans hc)

theorem disjoint_rung_lanes {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (c : Fin (cc5DilutionColumnCount x y t)) :
    Disjoint ({cc5DilutionRungEdge x y t c} : Finset (Sym2 (CC5DilutionVertex x y t)))
      (cc5D5LChargedLanes_proved x y t c) := by
  rw [Finset.disjoint_left]
  intro e he hl
  rw [Finset.mem_singleton] at he
  unfold cc5D5LChargedLanes_proved at hl
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨w, hw, hwn⟩ := lane_has_next c l
  rw [he] at hw
  exact cc5D5LNext_ne_proved x y t hx ht c (hwn.symm.trans (rung_col c w hw))

theorem disjoint_sdiff_of {α : Type*} [DecidableEq α] {S T U : Finset α}
    (h : Disjoint S T) : Disjoint (S \ U) (T \ U) :=
  Finset.disjoint_of_subset_left Finset.sdiff_subset
    (Finset.disjoint_of_subset_right Finset.sdiff_subset h)

theorem charged_sdiff_eq {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) (U : Finset (Sym2 (CC5DilutionVertex x y t))) :
    cc5D5LChargedCol_proved x y t c \ U =
      (((cc5D5LInternalSide_proved x y t c .A \ U) ∪ (cc5D5LInternalSide_proved x y t c .B \ U)) ∪
        ({cc5DilutionRungEdge x y t c} \ U)) ∪ (cc5D5LChargedLanes_proved x y t c \ U) := by
  unfold cc5D5LChargedCol_proved
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  tauto

theorem wBit_nRow_A {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.wBit (nRow M c .A hk) =
      if cc5DilutionRungEdge x y t c ∈ M.val then 1 else 0 := by
  unfold CC5NeutralCert.wBit
  rw [expo_bit_w hx ht M c .A hk, d5lExtEdge_rungA_proved]

theorem wBit_nRow_B {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral) :
    CC5NeutralCert.wBit (nRow M c .B hk) =
      if cc5DilutionRungEdge x y t c ∈ M.val then 1 else 0 := by
  unfold CC5NeutralCert.wBit
  rw [expo_bit_w hx ht M c .B hk, d5lExtEdge_rungB_proved]

theorem card_charged_sdiff {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral) :
    (cc5D5LChargedCol_proved x y t c \ (M0.val ∪ M1.val ∪ M2.val)).card =
      CC5NeutralCert.uncovCount
        (nRow M0 c .A hk, nRow M1 c .A hk, nRow M2 c .A hk)
        (nRow M0 c .B hk, nRow M1 c .B hk, nRow M2 c .B hk) := by
  rw [charged_sdiff_eq]
  have hd1 := disjoint_sdiff_of (S := cc5D5LInternalSide_proved x y t c .A)
    (T := cc5D5LInternalSide_proved x y t c .B) (U := M0.val ∪ M1.val ∪ M2.val)
    (disjoint_IA_sides c hk)
  have hd2 : Disjoint ((cc5D5LInternalSide_proved x y t c .A \ (M0.val ∪ M1.val ∪ M2.val)) ∪
      (cc5D5LInternalSide_proved x y t c .B \ (M0.val ∪ M1.val ∪ M2.val)))
      ({cc5DilutionRungEdge x y t c} \ (M0.val ∪ M1.val ∪ M2.val)) :=
    Finset.disjoint_union_left.2
      ⟨disjoint_sdiff_of (disjoint_IA_rung c .A hk), disjoint_sdiff_of (disjoint_IA_rung c .B hk)⟩
  have hd3 : Disjoint (((cc5D5LInternalSide_proved x y t c .A \ (M0.val ∪ M1.val ∪ M2.val)) ∪
      (cc5D5LInternalSide_proved x y t c .B \ (M0.val ∪ M1.val ∪ M2.val))) ∪
      ({cc5DilutionRungEdge x y t c} \ (M0.val ∪ M1.val ∪ M2.val)))
      (cc5D5LChargedLanes_proved x y t c \ (M0.val ∪ M1.val ∪ M2.val)) :=
    Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2
        ⟨disjoint_sdiff_of (disjoint_IA_lanes hx ht c .A hk),
          disjoint_sdiff_of (disjoint_IA_lanes hx ht c .B hk)⟩,
        disjoint_sdiff_of (disjoint_rung_lanes hx ht c)⟩
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, card_IA_sdiff M0 M1 M2 c .A hk,
    card_IA_sdiff M0 M1 M2 c .B hk, card_rung_sdiff hx ht M0 M1 M2 c hk,
    card_lanes_sdiff hx ht M0 M1 M2 c]
  unfold CC5NeutralCert.uncovCount CC5NeutralCert.sideUncov
  dsimp only
  rw [uncov_lanes hx ht M0 M1 M2 c hk]

end CC5NeutralColumn

/-- Exposure mask triple of the three matchings on the two sides of a neutral
column (the masks of `d5lAMask_proved` and `d5lBMask_proved`). -/
def neutralMasks_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) : D5LColMasks_proved :=
  { a0 := d5lAMask_proved x y t M0 c, a1 := d5lAMask_proved x y t M1 c,
    a2 := d5lAMask_proved x y t M2 c, b0 := d5lBMask_proved x y t M0 c,
    b1 := d5lBMask_proved x y t M1 c, b2 := d5lBMask_proved x y t M2 c }

open CC5NeutralColumn

theorem d5lColIn_eq_stIn {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral) :
    d5lColIn_proved (neutralMasks_proved x y t M0 M1 M2 c) =
      CC5NeutralCert.stIn (nRow M0 c .A hk, nRow M1 c .A hk, nRow M2 c .A hk)
        (nRow M0 c .B hk, nRow M1 c .B hk, nRow M2 c .B hk) := by
  simp only [d5lColIn_proved, d5lColInNib_proved, certBoundary12Pack, neutralMasks_proved]
  rw [d5lAMask_eq_nRow hx ht M0 c hk, d5lAMask_eq_nRow hx ht M1 c hk,
    d5lAMask_eq_nRow hx ht M2 c hk, d5lBMask_eq_nRow hx ht M0 c hk,
    d5lBMask_eq_nRow hx ht M1 c hk, d5lBMask_eq_nRow hx ht M2 c hk,
    inputLane4_enc _ (expo_lt _) _ (expo_lt _),
    inputLane4_enc _ (expo_lt _) _ (expo_lt _),
    inputLane4_enc _ (expo_lt _) _ (expo_lt _)]
  simp only [CC5NeutralCert.stIn, CC5NeutralCert.inNib]

theorem d5lColOut_eq_stOut {x y t : Nat} [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x)
    (ht : 0 < t) (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (hk : cc5DilutionWord x y t c = .neutral) :
    d5lColOut_proved (neutralMasks_proved x y t M0 M1 M2 c) =
      CC5NeutralCert.stOut (nRow M0 c .A hk, nRow M1 c .A hk, nRow M2 c .A hk)
        (nRow M0 c .B hk, nRow M1 c .B hk, nRow M2 c .B hk) := by
  simp only [d5lColOut_proved, d5lColOutNib_proved, certBoundary12Pack, neutralMasks_proved]
  rw [d5lAMask_eq_nRow hx ht M0 c hk, d5lAMask_eq_nRow hx ht M1 c hk,
    d5lAMask_eq_nRow hx ht M2 c hk, d5lBMask_eq_nRow hx ht M0 c hk,
    d5lBMask_eq_nRow hx ht M1 c hk, d5lBMask_eq_nRow hx ht M2 c hk,
    outputLane4_enc _ (expo_lt _) _ (expo_lt _),
    outputLane4_enc _ (expo_lt _) _ (expo_lt _),
    outputLane4_enc _ (expo_lt _) _ (expo_lt _)]
  simp only [CC5NeutralCert.stOut, CC5NeutralCert.outNib]

theorem d5lPotAt_eq_potLookup (s : Nat) (hs : s < 4096) :
    d5lPotAt_proved s = CC5NeutralCert.potLookup s := by
  unfold d5lPotAt_proved
  exact f5b_pot_getD s hs

/-- Neutral-column transition bound on the exact uncovered charged count of three
matchings, in the seam-potential form of the CC5 dilution. -/
theorem cc5NeutralColumn_potential_bound (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .neutral) :
    0 ≤ 2 * (((cc5D5LChargedCol_proved x y t c) \ (M0.val ∪ M1.val ∪ M2.val)).card : Int)
      + d5lPotAt_proved (d5lColIn_proved (neutralMasks_proved x y t M0 M1 M2 c))
      - d5lPotAt_proved (d5lColOut_proved (neutralMasks_proved x y t M0 M1 M2 c)) := by
  have ha : (nRow M0 c .A hk, nRow M1 c .A hk, nRow M2 c .A hk) ∈ CC5NeutralCert.validTriples :=
    CC5NeutralCert.mem_validTriples_of _ _ _
      ⟨nRow_lt _ _ _ _, rowValid_nRow hx ht _ _ _ _⟩
      ⟨nRow_lt _ _ _ _, rowValid_nRow hx ht _ _ _ _⟩
      ⟨nRow_lt _ _ _ _, rowValid_nRow hx ht _ _ _ _⟩
  have hb : (nRow M0 c .B hk, nRow M1 c .B hk, nRow M2 c .B hk) ∈ CC5NeutralCert.validTriples :=
    CC5NeutralCert.mem_validTriples_of _ _ _
      ⟨nRow_lt _ _ _ _, rowValid_nRow hx ht _ _ _ _⟩
      ⟨nRow_lt _ _ _ _, rowValid_nRow hx ht _ _ _ _⟩
      ⟨nRow_lt _ _ _ _, rowValid_nRow hx ht _ _ _ _⟩
  have hw : CC5NeutralCert.wCons (nRow M0 c .A hk, nRow M1 c .A hk, nRow M2 c .A hk)
      (nRow M0 c .B hk, nRow M1 c .B hk, nRow M2 c .B hk) = true := by
    unfold CC5NeutralCert.wCons
    simp only [wBit_nRow_A hx ht, wBit_nRow_B hx ht,
      beq_self_eq_true, Bool.and_self]
  have hcell := CC5NeutralCert.cell_bound _ _ ha hb hw
  have hcard := card_charged_sdiff hx ht M0 M1 M2 c hk
  rw [d5lColIn_eq_stIn hx ht M0 M1 M2 c hk,
    d5lColOut_eq_stOut hx ht M0 M1 M2 c hk,
    d5lPotAt_eq_potLookup _ (CC5NeutralCert.stIn_lt _ _),
    d5lPotAt_eq_potLookup _ (CC5NeutralCert.stOut_lt _ _), hcard]
  exact hcell

end SnarkBounds
