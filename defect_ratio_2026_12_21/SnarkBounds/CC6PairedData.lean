module

public import SnarkBounds.CC6PairedRepair

@[expose] public section


open SnarkBounds

namespace SnarkBounds.CC6PairedData

open Cubic.CircuitSuperposition

theorem p3_injective_proved : Function.Injective cc6P3CircuitVertex := by
  intro a b h
  fin_cases a <;> fin_cases b <;> revert h <;> decide

theorem active_val_proved (k l : Nat) (hk : 0 < k)
    (i : Fin (cc6PairedLength k l))
    (hj : i.val % cc6PairedHalfLength k l < 10 * k) :
    (cc6PairedCircuitVertex k l hk i).val =
    9 * ((i.val / cc6PairedHalfLength k l) * (2 * k) + (i.val % cc6PairedHalfLength k l) / 5) +
    (cc6P3CircuitVertex ⟨(i.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).val := by
  unfold cc6PairedCircuitVertex
  dsimp only
  rw [dite_eq_left hj]
  dsimp only [cc6ActiveBaseVertex]

theorem neutral_val_proved (k l : Nat) (hk : 0 < k)
    (i : Fin (cc6PairedLength k l))
    (hj : ¬ i.val % cc6PairedHalfLength k l < 10 * k) :
    (cc6PairedCircuitVertex k l hk i).val =
    9 * cc6ActiveCellCount (2 * k) 1 +
    ((i.val / cc6PairedHalfLength k l) * (2 * l) + (i.val % cc6PairedHalfLength k l - 10 * k)) := by
  unfold cc6PairedCircuitVertex
  dsimp only
  rw [dite_eq_right hj]
  dsimp only [cc6NeutralBaseVertex]

theorem half_eq_proved (k l : Nat) :
    cc6PairedHalfLength k l = 10 * k + 2 * l := by
  dsimp [cc6PairedHalfLength]

theorem active_count_eq_proved (k : Nat) :
    cc6ActiveCellCount (2 * k) 1 = 4 * k := by
  dsimp [cc6ActiveCellCount]
  ring

theorem bound_active_quot_proved (k l : Nat) (_hk : 0 < k)
    (i : Fin (cc6PairedLength k l))
    (hj : i.val % cc6PairedHalfLength k l < 10 * k) :
    (i.val % cc6PairedHalfLength k l) / 5 < 2 * k := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).2
  omega

theorem half_cases_proved (k l : Nat) (hk : 0 < k)
    (i : Fin (cc6PairedLength k l)) :
    i.val / cc6PairedHalfLength k l = 0 ∨
      i.val / cc6PairedHalfLength k l = 1 := by
  have hh := cc6PairedCircuitHalf_lt_two k l hk i
  exact Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (by simpa using hh))

theorem neutral_ge_proved (k l : Nat) (_hk : 0 < k)
    (i : Fin (cc6PairedLength k l))
    (hj_neg : ¬ i.val % cc6PairedHalfLength k l < 10 * k) :
    10 * k ≤ i.val % cc6PairedHalfLength k l :=
  Nat.le_of_not_gt hj_neg

theorem neutral_pos_proved (k l : Nat)
    (i : Fin (cc6PairedLength k l))
    (hj_ge : 10 * k ≤ i.val % cc6PairedHalfLength k l)
    (hjH : i.val % cc6PairedHalfLength k l < cc6PairedHalfLength k l)
    (hH : cc6PairedHalfLength k l = 10 * k + 2 * l) :
    0 < l := by
  omega

theorem neutral_sub_lt_proved (k l : Nat)
    (i : Fin (cc6PairedLength k l))
    (hj_ge : 10 * k ≤ i.val % cc6PairedHalfLength k l)
    (hjH : i.val % cc6PairedHalfLength k l < cc6PairedHalfLength k l)
    (hH : cc6PairedHalfLength k l = 10 * k + 2 * l) :
    i.val % cc6PairedHalfLength k l - 10 * k < 2 * l := by
  omega

theorem cell_active_lt_proved (k l : Nat) (hk : 0 < k)
    (i : Fin (cc6PairedLength k l))
    (hj : i.val % cc6PairedHalfLength k l < 10 * k) :
    (i.val / cc6PairedHalfLength k l) * (2 * k) +
      (i.val % cc6PairedHalfLength k l) / 5 < 4 * k := by
  have hq : (i.val % cc6PairedHalfLength k l) / 5 < 2 * k :=
    bound_active_quot_proved k l hk i hj
  have h01 := half_cases_proved k l hk i
  rcases h01 with h10 | h11
  · rw [h10]
    simp only [zero_mul, zero_add]
    clear h10 hj
    have h2k : 2 * k ≤ 4 * k := by omega
    exact Nat.lt_of_lt_of_le hq h2k
  · rw [h11]
    simp only [one_mul]
    clear h11 hj
    omega

theorem active_label_bound_proved (k : Nat) (c p : Nat)
    (hc : c < 4 * k) (hp : p < 9) : 9 * c + p < 36 * k := by
  omega

theorem neutral_label_bound_proved (k : Nat) (d : Nat) :
    36 * k ≤ 9 * (4 * k) + d := by
  omega

theorem active_active_test_proved (k l : Nat) (hk : 0 < k)
    (i1 i2 : Fin (cc6PairedLength k l))
    (hj1 : i1.val % cc6PairedHalfLength k l < 10 * k)
    (hj2 : i2.val % cc6PairedHalfLength k l < 10 * k)
    (hVal : (cc6PairedCircuitVertex k l hk i1).val =
      (cc6PairedCircuitVertex k l hk i2).val) :
    i1.val / cc6PairedHalfLength k l = i2.val / cc6PairedHalfLength k l ∧
      i1.val % cc6PairedHalfLength k l = i2.val % cc6PairedHalfLength k l := by
  have e1 := active_val_proved k l hk i1 hj1
  have e2 := active_val_proved k l hk i2 hj2
  rw [e1, e2] at hVal
  have hp1_lt : (cc6P3CircuitVertex ⟨(i1.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).val < 9 :=
    (cc6P3CircuitVertex ⟨(i1.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).isLt
  have hp2_lt : (cc6P3CircuitVertex ⟨(i2.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).val < 9 :=
    (cc6P3CircuitVertex ⟨(i2.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).isLt
  set c1 := (i1.val / cc6PairedHalfLength k l) * (2 * k) +
    (i1.val % cc6PairedHalfLength k l) / 5 with c1_def
  set c2 := (i2.val / cc6PairedHalfLength k l) * (2 * k) +
    (i2.val % cc6PairedHalfLength k l) / 5 with c2_def
  set p1 := (cc6P3CircuitVertex ⟨(i1.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).val with p1_def
  set p2 := (cc6P3CircuitVertex ⟨(i2.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).val with p2_def
  have hc : c1 = c2 := by omega
  have hp : p1 = p2 := by omega
  have hP3val : (cc6P3CircuitVertex ⟨(i1.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).val =
      (cc6P3CircuitVertex ⟨(i2.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).val := by
    rw [← p1_def, ← p2_def, hp]
  have hP3 : cc6P3CircuitVertex ⟨(i1.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩ =
      cc6P3CircuitVertex ⟨(i2.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext hP3val
  have hrFin := p3_injective_proved hP3
  have hr : (i1.val % cc6PairedHalfLength k l) % 5 =
      (i2.val % cc6PairedHalfLength k l) % 5 := congrArg Fin.val hrFin
  have hcell : (i1.val / cc6PairedHalfLength k l) * (2 * k) +
      (i1.val % cc6PairedHalfLength k l) / 5 =
      (i2.val / cc6PairedHalfLength k l) * (2 * k) +
      (i2.val % cc6PairedHalfLength k l) / 5 := by
    rw [← c1_def, ← c2_def, hc]
  have hq1 : (i1.val % cc6PairedHalfLength k l) / 5 < 2 * k :=
    bound_active_quot_proved k l hk i1 hj1
  have hq2 : (i2.val % cc6PairedHalfLength k l) / 5 < 2 * k :=
    bound_active_quot_proved k l hk i2 hj2
  have h01 := half_cases_proved k l hk i1
  have h02 := half_cases_proved k l hk i2
  have hh_eq : i1.val / cc6PairedHalfLength k l = i2.val / cc6PairedHalfLength k l := by
    rcases h01 with h10 | h11 <;> rcases h02 with h20 | h21
    · rw [h10, h20]
    · exfalso
      rw [h10, h21] at hcell
      simp only [zero_mul, zero_add, one_mul] at hcell
      clear h10 h21 hj1 hj2
      omega
    · exfalso
      rw [h11, h20] at hcell
      simp only [one_mul, zero_mul, zero_add] at hcell
      clear h11 h20 hj1 hj2
      omega
    · rw [h11, h21]
  have hq_eq : (i1.val % cc6PairedHalfLength k l) / 5 =
      (i2.val % cc6PairedHalfLength k l) / 5 := by
    rcases h01 with h10 | h11 <;> rcases h02 with h20 | h21
    · rw [h10, h20] at hcell
      simp only [zero_mul, zero_add] at hcell
      exact hcell
    · exfalso
      rw [h10, h21] at hcell
      simp only [zero_mul, zero_add, one_mul] at hcell
      clear h10 h21 hj1 hj2
      omega
    · exfalso
      rw [h11, h20] at hcell
      simp only [one_mul, zero_mul, zero_add] at hcell
      clear h11 h20 hj1 hj2
      omega
    · rw [h11, h21] at hcell
      simp only [one_mul] at hcell
      clear h11 h21 hj1 hj2 hh_eq
      omega
  have hj_eq : i1.val % cc6PairedHalfLength k l = i2.val % cc6PairedHalfLength k l := by
    have e1mod := Nat.div_add_mod (i1.val % cc6PairedHalfLength k l) 5
    have e2mod := Nat.div_add_mod (i2.val % cc6PairedHalfLength k l) 5
    clear h01 h02 hj1 hj2 hcell hc hp hP3val hP3 hrFin
    omega
  exact ⟨hh_eq, hj_eq⟩

theorem neutral_neutral_test_proved (k l : Nat) (hk : 0 < k)
    (i1 i2 : Fin (cc6PairedLength k l))
    (hj1_neg : ¬ i1.val % cc6PairedHalfLength k l < 10 * k)
    (hj2_neg : ¬ i2.val % cc6PairedHalfLength k l < 10 * k)
    (hVal : (cc6PairedCircuitVertex k l hk i1).val =
      (cc6PairedCircuitVertex k l hk i2).val) :
    i1.val / cc6PairedHalfLength k l = i2.val / cc6PairedHalfLength k l ∧
      i1.val % cc6PairedHalfLength k l = i2.val % cc6PairedHalfLength k l := by
  have hj_ge1 : 10 * k ≤ i1.val % cc6PairedHalfLength k l :=
    neutral_ge_proved k l hk i1 hj1_neg
  have hj_ge2 : 10 * k ≤ i2.val % cc6PairedHalfLength k l :=
    neutral_ge_proved k l hk i2 hj2_neg
  have hjH1 : i1.val % cc6PairedHalfLength k l < cc6PairedHalfLength k l :=
    cc6PairedCircuitLocal_lt_half k l hk i1
  have hjH2 : i2.val % cc6PairedHalfLength k l < cc6PairedHalfLength k l :=
    cc6PairedCircuitLocal_lt_half k l hk i2
  have hH : cc6PairedHalfLength k l = 10 * k + 2 * l := half_eq_proved k l
  have hl : 0 < l := neutral_pos_proved k l i1 hj_ge1 hjH1 hH
  have hs1_lt : i1.val % cc6PairedHalfLength k l - 10 * k < 2 * l :=
    neutral_sub_lt_proved k l i1 hj_ge1 hjH1 hH
  have hs2_lt : i2.val % cc6PairedHalfLength k l - 10 * k < 2 * l :=
    neutral_sub_lt_proved k l i2 hj_ge2 hjH2 hH
  have h2l : 0 < 2 * l := by omega
  have e1 := neutral_val_proved k l hk i1 hj1_neg
  have e2 := neutral_val_proved k l hk i2 hj2_neg
  rw [e1, e2] at hVal
  have hAC : cc6ActiveCellCount (2 * k) 1 = 4 * k := active_count_eq_proved k
  rw [hAC] at hVal
  set d1 := (i1.val / cc6PairedHalfLength k l) * (2 * l) +
    (i1.val % cc6PairedHalfLength k l - 10 * k) with d1_def
  set d2 := (i2.val / cc6PairedHalfLength k l) * (2 * l) +
    (i2.val % cc6PairedHalfLength k l - 10 * k) with d2_def
  have hd : d1 = d2 := by omega
  have hcell : (i1.val / cc6PairedHalfLength k l) * (2 * l) +
      (i1.val % cc6PairedHalfLength k l - 10 * k) =
      (i2.val / cc6PairedHalfLength k l) * (2 * l) +
      (i2.val % cc6PairedHalfLength k l - 10 * k) := by
    rw [← d1_def, ← d2_def, hd]
  have h01 := half_cases_proved k l hk i1
  have h02 := half_cases_proved k l hk i2
  have hh_eq : i1.val / cc6PairedHalfLength k l = i2.val / cc6PairedHalfLength k l := by
    rcases h01 with h10 | h11 <;> rcases h02 with h20 | h21
    · rw [h10, h20]
    · exfalso
      rw [h10, h21] at hcell
      simp only [zero_mul, zero_add, one_mul] at hcell
      clear h10 h21 hj1_neg hj2_neg hj_ge1 hj_ge2 hjH1 hjH2 hH e1 e2 hAC hd
      omega
    · exfalso
      rw [h11, h20] at hcell
      simp only [one_mul, zero_mul, zero_add] at hcell
      clear h11 h20 hj1_neg hj2_neg hj_ge1 hj_ge2 hjH1 hjH2 hH e1 e2 hAC hd
      omega
    · rw [h11, h21]
  have hs_eq : i1.val % cc6PairedHalfLength k l - 10 * k =
      i2.val % cc6PairedHalfLength k l - 10 * k := by
    rcases h01 with h10 | h11 <;> rcases h02 with h20 | h21
    · rw [h10, h20] at hcell
      simp only [zero_mul, zero_add] at hcell
      exact hcell
    · exfalso
      rw [h10, h21] at hcell
      simp only [zero_mul, zero_add, one_mul] at hcell
      clear h10 h21 hj1_neg hj2_neg hj_ge1 hj_ge2 hjH1 hjH2 hH e1 e2 hAC hd
      omega
    · exfalso
      rw [h11, h20] at hcell
      simp only [one_mul, zero_mul, zero_add] at hcell
      clear h11 h20 hj1_neg hj2_neg hj_ge1 hj_ge2 hjH1 hjH2 hH e1 e2 hAC hd
      omega
    · rw [h11, h21] at hcell
      simp only [one_mul] at hcell
      clear h11 h21 hj1_neg hj2_neg hj_ge1 hj_ge2 hjH1 hjH2 hH e1 e2 hAC hd hh_eq
      omega
  have hj_eq : i1.val % cc6PairedHalfLength k l = i2.val % cc6PairedHalfLength k l := by
    clear h01 h02 hcell hd e1 e2 hAC hjH1 hjH2 hH hs1_lt hs2_lt hl h2l hh_eq
    omega
  exact ⟨hh_eq, hj_eq⟩

theorem cross_test_proved (k l : Nat) (hk : 0 < k)
    (i1 i2 : Fin (cc6PairedLength k l))
    (hj1 : i1.val % cc6PairedHalfLength k l < 10 * k)
    (hj2_neg : ¬ i2.val % cc6PairedHalfLength k l < 10 * k)
    (hVal : (cc6PairedCircuitVertex k l hk i1).val =
      (cc6PairedCircuitVertex k l hk i2).val) :
    False := by
  have e1 := active_val_proved k l hk i1 hj1
  have e2 := neutral_val_proved k l hk i2 hj2_neg
  rw [e1, e2] at hVal
  have hAC : cc6ActiveCellCount (2 * k) 1 = 4 * k := active_count_eq_proved k
  rw [hAC] at hVal
  have hcA : (i1.val / cc6PairedHalfLength k l) * (2 * k) +
      (i1.val % cc6PairedHalfLength k l) / 5 < 4 * k :=
    cell_active_lt_proved k l hk i1 hj1
  have hp_lt : (cc6P3CircuitVertex ⟨(i1.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).val < 9 :=
    (cc6P3CircuitVertex ⟨(i1.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).isLt
  have hLT : 9 * ((i1.val / cc6PairedHalfLength k l) * (2 * k) +
      (i1.val % cc6PairedHalfLength k l) / 5) +
      (cc6P3CircuitVertex ⟨(i1.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).val < 36 * k :=
    active_label_bound_proved k _ _ hcA hp_lt
  have hGE : 36 * k ≤ 9 * (4 * k) +
      ((i2.val / cc6PairedHalfLength k l) * (2 * l) +
      (i2.val % cc6PairedHalfLength k l - 10 * k)) :=
    neutral_label_bound_proved k _
  set A := 9 * ((i1.val / cc6PairedHalfLength k l) * (2 * k) +
    (i1.val % cc6PairedHalfLength k l) / 5) +
    (cc6P3CircuitVertex ⟨(i1.val % cc6PairedHalfLength k l) % 5, Nat.mod_lt _ (by decide)⟩).val with A_def
  set N := 9 * (4 * k) + ((i2.val / cc6PairedHalfLength k l) * (2 * l) +
    (i2.val % cc6PairedHalfLength k l - 10 * k)) with N_def
  have hVal2 : A = N := hVal
  have hLT2 : A < 36 * k := hLT
  have hGE2 : 36 * k ≤ N := hGE
  clear hVal hLT hGE e1 e2 hAC hcA hp_lt hj1 hj2_neg
  omega

theorem index_eq_proved (k l : Nat) (hk : 0 < k)
    (i1 i2 : Fin (cc6PairedLength k l))
    (hh_eq : i1.val / cc6PairedHalfLength k l = i2.val / cc6PairedHalfLength k l)
    (hj_eq : i1.val % cc6PairedHalfLength k l = i2.val % cc6PairedHalfLength k l) :
    i1 = i2 := by
  have h01 := half_cases_proved k l hk i1
  rcases h01 with h10 | h11
  · have h20 : i2.val / cc6PairedHalfLength k l = 0 := by
      rw [← hh_eq, h10]
    have e1 := Nat.div_add_mod i1.val (cc6PairedHalfLength k l)
    have e2 := Nat.div_add_mod i2.val (cc6PairedHalfLength k l)
    rw [h10] at e1
    rw [h20] at e2
    simp only [mul_zero, zero_add] at e1 e2
    have hi_val : i1.val = i2.val := by
      clear h10 h20 hh_eq
      omega
    exact Fin.ext hi_val
  · have h21 : i2.val / cc6PairedHalfLength k l = 1 := by
      rw [← hh_eq, h11]
    have e1 := Nat.div_add_mod i1.val (cc6PairedHalfLength k l)
    have e2 := Nat.div_add_mod i2.val (cc6PairedHalfLength k l)
    rw [h11] at e1
    rw [h21] at e2
    simp only [mul_one] at e1 e2
    have hi_val : i1.val = i2.val := by
      clear h11 h21 hh_eq
      omega
    exact Fin.ext hi_val

theorem length_ge_two_proved (k l : Nat) (hk : 0 < k) :
    2 ≤ cc6PairedLength k l := by
  have h_eq := cc6PairedLength_eq k l
  omega

theorem finNext_ne_aux_proved (n : Nat) (hn2 : 2 ≤ n) [NeZero n]
    (i : Fin n) : circuitNext n i ≠ i := by
  intro h_eq
  have hval := congrArg Fin.val h_eq
  dsimp [circuitNext] at hval
  have hi_lt := i.isLt
  by_cases h_mod : i.val + 1 = n
  · rw [h_mod, Nat.mod_self] at hval
    omega
  · have h_lt : i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt h_lt] at hval
    omega

theorem p6Injective_proved (k l : Nat) (hk : 0 < k) :
    cc6PairedCircuitVertex_injective_goal k l hk := by
  dsimp [cc6PairedCircuitVertex_injective_goal]
  intro i1 i2 hEq
  have hVal := congrArg Fin.val hEq
  by_cases hj1 : i1.val % cc6PairedHalfLength k l < 10 * k
  · by_cases hj2 : i2.val % cc6PairedHalfLength k l < 10 * k
    · obtain ⟨hh_eq, hj_eq⟩ :=
        active_active_test_proved k l hk i1 i2 hj1 hj2 hVal
      exact index_eq_proved k l hk i1 i2 hh_eq hj_eq
    · exfalso
      exact cross_test_proved k l hk i1 i2 hj1 hj2 hVal
  · by_cases hj2 : i2.val % cc6PairedHalfLength k l < 10 * k
    · exfalso
      exact cross_test_proved k l hk i2 i1 hj2 hj1 hVal.symm
    · obtain ⟨hh_eq, hj_eq⟩ :=
        neutral_neutral_test_proved k l hk i1 i2 hj1 hj2 hVal
      exact index_eq_proved k l hk i1 i2 hh_eq hj_eq

theorem p6Adj_proved (k l : Nat) (hk : 0 < k) :
    cc6PairedCircuitAdj_goal k l hk := by
  dsimp [cc6PairedCircuitAdj_goal]
  intro i
  have hL_pos := cc6PairedLength_pos k l hk
  have h2 := length_ge_two_proved k l hk
  have : NeZero (cc6PairedLength k l) := ⟨Nat.ne_of_gt hL_pos⟩
  have hInj := p6Injective_proved k l hk
  dsimp [cc6PairedCircuitVertex_injective_goal] at hInj
  have hNe : cc6PairedCircuitVertex k l hk i ≠
      cc6PairedCircuitVertex k l hk (circuitNext (cc6PairedLength k l) i) := by
    intro h_eq
    have hi_eq := hInj h_eq
    exact finNext_ne_aux_proved (cc6PairedLength k l) h2 i hi_eq.symm
  have hRel : cc6PairedBaseRel k l hk
      (cc6PairedCircuitVertex k l hk i)
      (cc6PairedCircuitVertex k l hk (circuitNext (cc6PairedLength k l) i)) := by
    exact Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
  dsimp [cc6PairedBaseGraph]
  rw [dite_eq_left hL_pos]
  rw [SimpleGraph.fromRel_adj]
  exact ⟨hNe, Or.inl hRel⟩

theorem p6CircuitData_proved (k l : Nat) (hk : 0 < k) :
    cc6PairedCircuitData_goal k l hk := by
  dsimp [cc6PairedCircuitData_goal]
  exact ⟨p6Injective_proved k l hk, p6Adj_proved k l hk⟩





end SnarkBounds.CC6PairedData

namespace SnarkBounds

open Cubic.CircuitSuperposition

/-- The reordered circuit is injective and consists of actual base edges. -/
theorem cc6PairedCircuitData_proved (k l : Nat) (hk : 0 < k) :
    cc6PairedCircuitData_goal k l hk :=
  CC6PairedData.p6CircuitData_proved k l hk


end SnarkBounds
