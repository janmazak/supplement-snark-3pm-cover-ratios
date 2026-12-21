module

public import SnarkBounds.CC5MatchingCertificateReflection
public import Cubic.Matching.External.Edmonds

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph

theorem c5e_internal_edges_eq_pv_image
    (n : Nat) (c : Fin (4 * n)) (side : CC5Side) :
    cc5ColInternalEdges n c side =
      (Finset.univ : Finset (Fin 35)).image (pvEdge n c side) := by
  unfold cc5ColInternalEdges pvEdge
  rw [certEdgeFun_image_eq.symm]
  simp only [Finset.image_image, Function.comp_def, pvEmb]

theorem c5e_pvSelSet_eq_inter
    (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) :
    pvSelSet n M c side =
      M.val.filter
        (fun e => Membership.mem (cc5ColInternalEdges n c side) e) := by
  apply Finset.Subset.antisymm
  next =>
    intro e he
    exact Finset.mem_filter.mpr
      (And.intro (pvSelSet_sub n M c side he)
        (pvSelSet_internal n M c side he))
  next =>
    intro e he
    have heM := (Finset.mem_filter.mp he).1
    have hint := (Finset.mem_filter.mp he).2
    exact Exists.elim (pv_internal_selected n M c side e hint heM)
      (fun k hk => by
        simp only [pvSelSet, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Exists.intro k (And.intro hk.1 hk.2))

theorem c5e_rung_mem_iff_mask_w
    (n : Nat) (hn : 2 <= n)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (mask : UInt32)
    (hmask : attemptMaskMatches n M c .A mask) :
    Membership.mem M.val (cc5ColRungEdge n c) <->
      ((mask >>> (certTerminalBitIndex .w).val.toUInt32) &&&
        (1 : UInt32)) = 1 := by
  exact (pv_w_exposed_iff_rung_A n hn M c).symm.trans (hmask .w).symm

theorem c5e_Au_mem_iff_mask
    (n : Nat) (hn : 2 <= n) [NeZero (4 * n)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (mask : UInt32)
    (hmask : attemptMaskMatches n M c .A mask) :
    Membership.mem M.val
      s(((c, .A, dTerminalVertex .u) : CC5Vertex n),
        ((cc5Next n c, .B, dTerminalVertex .v) : CC5Vertex n)) <->
      ((mask >>> (certTerminalBitIndex .u).val.toUInt32) &&&
        (1 : UInt32)) = 1 := by
  have h := pv_exposed_iff_boundary_A n hn M c .u
    (pv_seamAu_not_internal n hn c)
  exact h.symm.trans (hmask .u).symm

theorem c5e_Av_mem_iff_mask
    (n : Nat) (hn : 2 <= n) [NeZero (4 * n)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (mask : UInt32)
    (hmask : attemptMaskMatches n M c .A mask) :
    Membership.mem M.val
      s(((c, .A, dTerminalVertex .v) : CC5Vertex n),
        ((cc5Next n c, .B, dTerminalVertex .x) : CC5Vertex n)) <->
      ((mask >>> (certTerminalBitIndex .v).val.toUInt32) &&&
        (1 : UInt32)) = 1 := by
  have h := pv_exposed_iff_boundary_A n hn M c .v
    (pv_seamAv_not_internal n hn c)
  exact h.symm.trans (hmask .v).symm

theorem c5e_By_mem_iff_mask
    (n : Nat) (hn : 2 <= n) [NeZero (4 * n)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (mask : UInt32)
    (hmask : attemptMaskMatches n M c .B mask) :
    Membership.mem M.val
      s(((c, .B, dTerminalVertex .y) : CC5Vertex n),
        ((cc5Next n c, .A, dTerminalVertex .x) : CC5Vertex n)) <->
      ((mask >>> (certTerminalBitIndex .y).val.toUInt32) &&&
        (1 : UInt32)) = 1 := by
  have h := pv_exposed_iff_boundary_B n hn M c .y
    (pv_seamBy_not_internal n hn c)
  exact h.symm.trans (hmask .y).symm

theorem c5e_Bu_mem_iff_mask
    (n : Nat) (hn : 2 <= n) [NeZero (4 * n)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (mask : UInt32)
    (hmask : attemptMaskMatches n M c .B mask) :
    Membership.mem M.val
      s(((c, .B, dTerminalVertex .u) : CC5Vertex n),
        ((cc5Next n c, .A, dTerminalVertex .y) : CC5Vertex n)) <->
      ((mask >>> (certTerminalBitIndex .u).val.toUInt32) &&&
        (1 : UInt32)) = 1 := by
  have h := pv_exposed_iff_boundary_B n hn M c .u
    (pv_seamBu_not_internal n hn c)
  exact h.symm.trans (hmask .u).symm

theorem c5e_internal_A_B_disjoint
    (n : Nat) (c : Fin (4 * n)) :
    Disjoint (cc5ColInternalEdges n c .A)
      (cc5ColInternalEdges n c .B) := by
  rw [Finset.disjoint_left]
  intro e heA heB
  rw [cc5ColInternalEdges, Finset.mem_image] at heA heB
  obtain ⟨eA, _, heA⟩ := heA
  obtain ⟨eB, _, heB⟩ := heB
  obtain ⟨x, y, rfl⟩ := sym2_exists eA
  obtain ⟨x', y', rfl⟩ := sym2_exists eB
  obtain ⟨p, q, rfl⟩ := sym2_exists e
  simp only [Sym2.map_mk] at heA heB
  rw [Sym2.eq_iff] at heA heB
  rcases heA with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> rcases heB with ⟨g1, _⟩ | ⟨g1, g2⟩
  · have hcon := cc5Side_eq_of_eq (h1.trans g1.symm)
    cases hcon
  · have hcon := cc5Side_eq_of_eq (h1.trans g2.symm)
    cases hcon
  · have hcon := cc5Side_eq_of_eq (h2.trans g1.symm)
    cases hcon
  · have hcon := cc5Side_eq_of_eq (h1.trans g1.symm)
    cases hcon

theorem c5e_pvBits_high_bits_zero
    (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) :
    pvBits n M c side >>> 35 = 0 := by
  have hPow : ∀ k : Fin 35, (2 ^ k.val : Nat) < 2 ^ 35 :=
    fun k => Nat.pow_lt_pow_right (by norm_num) k.isLt
  have hStep : ∀ (acc : Nat), acc < 2 ^ 35 → ∀ k : Fin 35,
      (if pvSel n M c side k then acc ||| 2 ^ k.val else acc) < 2 ^ 35 := by
    intro acc hacc k
    by_cases h : pvSel n M c side k = true
    · rw [ite_eq_left h]
      exact Nat.or_lt_two_pow hacc (hPow k)
    · rw [ite_eq_right h]
      exact hacc
  have hFold : ∀ (l : List (Fin 35)) (acc : Nat), acc < 2 ^ 35 →
      (l.foldl (fun acc k => if pvSel n M c side k then acc ||| 2 ^ k.val else acc)
        acc) < 2 ^ 35 := by
    intro l
    induction l with
    | nil =>
      intro acc hacc
      rw [List.foldl_nil]
      exact hacc
    | cons hd tl ih =>
      intro acc hacc
      rw [List.foldl_cons]
      exact ih _ (hStep acc hacc hd)
  have hNat : pvNat n M c side < 2 ^ 35 := by
    unfold pvNat
    exact hFold (List.finRange 35) 0 (by norm_num)
  have hNat64 : pvNat n M c side < 2 ^ 64 := by
    calc pvNat n M c side < 2 ^ 35 := hNat
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight]
  have h35 : (35 : UInt64).toNat = 35 := by decide
  rw [h35]
  have hMod64 : 35 % 64 = 35 := by decide
  rw [hMod64]
  have hBits : (pvBits n M c side).toNat = pvNat n M c side := by
    unfold pvBits
    rw [pv_ofNat_toNat, Nat.mod_eq_of_lt hNat64]
  rw [hBits, Nat.shiftRight_eq_div_pow]
  have hZero : (0 : UInt64).toNat = 0 := by decide
  rw [hZero]
  exact Nat.div_eq_of_lt hNat

/-! ## Indexed forms used by the remaining local cost proof -/

def c5fSelIdx (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) : Finset (Fin 35) :=
  (Finset.univ : Finset (Fin 35)).filter
    (fun k => pvSel n M c side k)

def c5fBitsIdx (bits : UInt64) : Finset (Fin 35) :=
  (Finset.univ : Finset (Fin 35)).filter
    (fun k =>
      (((bits >>> k.val.toUInt64) &&& (1 : UInt64)) != 0) = true)

theorem c5fSelIdx_mem_iff
    (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (k : Fin 35) :
    k ∈ c5fSelIdx n M c side ↔ pvSel n M c side k = true := by
  simp [c5fSelIdx]

theorem c5f_pvSelSet_eq_image
    (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) :
    pvSelSet n M c side =
      (c5fSelIdx n M c side).image (pvEdge n c side) := by
  rfl

theorem c5fBitsIdx_mem_iff (bits : UInt64) (k : Fin 35) :
    k ∈ c5fBitsIdx bits ↔
      (((bits >>> k.val.toUInt64) &&& (1 : UInt64)) != 0) = true := by
  simp [c5fBitsIdx]

theorem c5f_selIdx_eq_bitsIdx_pvBits
    (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) :
    c5fSelIdx n M c side = c5fBitsIdx (pvBits n M c side) := by
  ext k
  rw [c5fSelIdx_mem_iff, c5fBitsIdx_mem_iff]
  exact (pv_row_test n M c side k.val k.isLt).symm

theorem c5f_internal_edges_card
    (n : Nat) (c : Fin (4 * n)) (side : CC5Side) :
    (cc5ColInternalEdges n c side).card = 35 := by
  rw [c5e_internal_edges_eq_pv_image,
    Finset.card_image_of_injective _ (pvEdge_injective n c side)]
  simp

end SnarkBounds
