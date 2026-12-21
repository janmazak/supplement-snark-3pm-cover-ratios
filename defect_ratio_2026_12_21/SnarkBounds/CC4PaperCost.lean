module

public import SnarkBounds.CC4PaperCostSearch
public import SnarkBounds.CC4SevenAttainLocal
public import SnarkBounds.CC4SevenChargeLabels
public import SnarkBounds.CC4SevenChargeWords

@[expose] public section

namespace SnarkBounds.CC4PaperCost

open Finset SimpleGraph CC4SevenCharge CC4SevenChargeWords CC4SevenQTriple

abbrev edgeCount : CC4SevenLetter → Nat
  | .Q => 50
  | .N => 14

/-- Link positions followed by the four dangling edges, in connector order. -/
abbrev EdgeIndex (L : CC4SevenLetter) := Fin (edgeCount L)

private theorem edgeCount_eq (L : CC4SevenLetter) : edgeCount L = nInt L + 4 := by
  cases L <;> rfl

def linkAt (L : CC4SevenLetter) (i : Fin (nInt L)) :
    ↥(cc4SevenPole L).graph.edgeFinset :=
  ⟨s(vtx L (endA L i), vtx L (endB L i)), edge_mem L i i.isLt⟩

theorem linkAt_bijective (L : CC4SevenLetter) : Function.Bijective (linkAt L) := by
  constructor
  · intro i j h
    exact Fin.ext (edge_inj L i j i.isLt j.isLt (congrArg Subtype.val h))
  · intro e
    obtain ⟨k, hk, he⟩ := edge_cover L e.val e.property
    exact ⟨⟨k, hk⟩, Subtype.ext he.symm⟩

def danglingAt (L : CC4SevenLetter) (i : Fin 4) : EdgeIndex L :=
  ⟨nInt L + i, by rw [edgeCount_eq]; omega⟩

/-- Incidence with a vertex of the 4-pole. The dangling-edge indices distinguish
the edges from their end-vertices. -/
def incidentB (L : CC4SevenLetter) (v : (cc4SevenPole L).Vertex) (i : EdgeIndex L) : Bool :=
  if h : i.val < nInt L then decide (v ∈ (linkAt L ⟨i, h⟩).val)
  else if i.val < nInt L + 2 then
    decide (v = (cc4SevenPole L).left (Fin.ofNat 2 (i.val - nInt L)))
  else decide (v = (cc4SevenPole L).right (Fin.ofNat 2 (i.val - (nInt L + 2))))

def IsPerfectMatching (L : CC4SevenLetter) (M : Finset (EdgeIndex L)) : Prop :=
  ∀ v : (cc4SevenPole L).Vertex, (M.filter (fun i => incidentB L v i = true)).card = 1

def assigned (L : CC4SevenLetter) : Finset (EdgeIndex L) :=
  univ.filter fun i => i.val < nInt L ∨ nInt L + 2 ≤ i.val

def excess (L : CC4SevenLetter) (a b c : Finset (EdgeIndex L)) : Nat :=
  ((assigned L).filter (fun i => i ∈ a ∧ i ∈ b)).card +
    ((assigned L).filter (fun i => (i ∈ a ∨ i ∈ b) ∧ i ∈ c)).card

theorem excess_eq_multiplicity (L : CC4SevenLetter) (a b c : Finset (EdgeIndex L)) :
    excess L a b c = ∑ i ∈ assigned L,
      ((if i ∈ a then 1 else 0) + (if i ∈ b then 1 else 0) + (if i ∈ c then 1 else 0) - 1) := by
  simp only [excess, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> by_cases hc : i ∈ c <;>
    simp [ha, hb, hc]

def uncovered (L : CC4SevenLetter) (a b c : Finset (EdgeIndex L)) : Nat :=
  ((assigned L) \ (a ∪ b ∪ c)).card

def HasAttainingLabelling (L : CC4SevenLetter) (cost : Nat) : Prop :=
  ∃ M : Fin 3 → Finset (EdgeIndex L), (∀ k, IsPerfectMatching L (M k)) ∧
    (∀ i : Fin 4, danglingAt L i ∈ M 0 ∧ danglingAt L i ∉ M 1 ∧
      danglingAt L i ∉ M 2) ∧ uncovered L (M 0) (M 1) (M 2) = cost

private def qBits (S : Finset (Fin 50)) : BitVec 50 :=
  BitVec.ofNat 50 (bitWord (fun i => if h : i < 50 then decide (⟨i, h⟩ ∈ S) else false) 50)

private theorem qBits_get (S : Finset (Fin 50)) (i : Fin 50) :
    (qBits S).getLsbD i.val = decide (i ∈ S) := by
  rw [qBits, BitVec.getLsbD_ofNat, testBit_bitWord]
  simp [i.isLt]

private def rowFinset (row : Nat × Nat × Nat) : Finset (Fin 50) :=
  {Fin.ofNat 50 row.1, Fin.ofNat 50 row.2.1, Fin.ofNat 50 row.2.2}

private theorem q_incident_row (v : Fin 32) (i : Fin 50) :
    incidentB .Q v i = decide (i ∈ rowFinset (qIncidence.getD v.val (0,0,0))) := by
  have h : (List.finRange 32).all (fun v => (List.finRange 50).all fun i =>
      incidentB .Q v i == decide (i ∈ rowFinset (qIncidence.getD v.val (0,0,0)))) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h v (List.mem_finRange v)) i
    (List.mem_finRange i))

private theorem q_incident_row_bounds (row : Nat × Nat × Nat) (hr : row ∈ qIncidence) :
    row.1 < 50 ∧ row.2.1 < 50 ∧ row.2.2 < 50 ∧
      row.1 ≠ row.2.1 ∧ row.1 ≠ row.2.2 ∧ row.2.1 ≠ row.2.2 := by
  have h : qIncidence.all (fun row => decide (row.1 < 50 ∧ row.2.1 < 50 ∧ row.2.2 < 50 ∧
      row.1 ≠ row.2.1 ∧ row.1 ≠ row.2.2 ∧ row.2.1 ≠ row.2.2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h row hr)

private theorem q_matching_sound (S : Finset (EdgeIndex .Q)) (hS : IsPerfectMatching .Q S) :
    qMatchingBV (qBits S) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j,k⟩ hr
  obtain ⟨v,hv,he⟩ := List.mem_iff_getElem.mp hr
  let vertex : Fin 32 := ⟨v, by simpa [qIncidence] using hv⟩
  obtain ⟨hi, hj, hk, hij, hik, hjk⟩ := q_incident_row_bounds (i,j,k) hr
  let a : Fin 50 := ⟨i,hi⟩
  let b : Fin 50 := ⟨j,hj⟩
  let c : Fin 50 := ⟨k,hk⟩
  have hab : a ≠ b := fun h => hij (congrArg Fin.val h)
  have hac : a ≠ c := fun h => hik (congrArg Fin.val h)
  have hbc : b ≠ c := fun h => hjk (congrArg Fin.val h)
  have hrow : qIncidence.getD vertex.val (0,0,0) = (i,j,k) := by
    simpa [vertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv] using he
  have hactual : (S.filter (fun i => incidentB .Q vertex i = true)) =
      ({a,b,c} : Finset (Fin 50)).filter (· ∈ S) := by
    ext e
    have ha' : Fin.ofNat 50 i = a := Fin.ext (Nat.mod_eq_of_lt hi)
    have hb' : Fin.ofNat 50 j = b := Fin.ext (Nat.mod_eq_of_lt hj)
    have hc' : Fin.ofNat 50 k = c := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [Finset.mem_filter, Finset.mem_filter, q_incident_row, hrow, rowFinset, ha', hb', hc']
    rw [decide_eq_true_eq]
    exact and_comm
  have hcard := hS vertex
  rw [hactual] at hcard
  change exactlyOne ((qBits S).getLsbD a.val) ((qBits S).getLsbD b.val)
    ((qBits S).getLsbD c.val) = true
  rw [qBits_get S a, qBits_get S b, qBits_get S c]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    simp [exactlyOne, ha, hb, hc, hab, hac, hbc, Finset.card_filter] at hcard ⊢

private theorem countBits_eq (w : BitVec 50) (n : Nat) :
    countBits w n = BitVec.ofNat 7 (∑ i ∈ range n, if w.getLsbD i then 1 else 0) := by
  induction n with
  | zero => simp [countBits]
  | succ n ih =>
      rw [countBits, ih, Finset.sum_range_succ, BitVec.ofNat_add]
      cases w.getLsbD n <;> rfl

private theorem countBits_card (w : BitVec 50) :
    (countBits w 50).toNat = ((univ : Finset (Fin 50)).filter (fun i : Fin 50 =>
      w.getLsbD i.val = true)).card := by
  rw [countBits_eq, ← Fin.sum_univ_eq_sum_range, Finset.sum_boole, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  exact lt_of_le_of_lt (Finset.card_filter_le _ _) (by decide : (univ : Finset (Fin 50)).card < 2^7)

private theorem assignedMask_spec : ∀ i : Fin 50,
    assignedMask.getLsbD i.val = decide (i ∈ assigned .Q) := by
  decide +kernel

private theorem q_excess_reflect (a b c : Finset (EdgeIndex .Q)) :
    (excessBV (qBits a) (qBits b) (qBits c)).toNat = excess .Q a b c := by
  let u := qBits a &&& qBits b &&& assignedMask
  let v := (qBits a ||| qBits b) &&& qBits c &&& assignedMask
  have hu : ((univ : Finset (Fin 50)).filter (fun i : Fin 50 => u.getLsbD i.val = true)) =
      (assigned .Q).filter (fun i => i ∈ a ∧ i ∈ b) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, u, BitVec.getLsbD_and,
      qBits_get, assignedMask_spec, Bool.and_eq_true, decide_eq_true_eq]
    tauto
  have hv : ((univ : Finset (Fin 50)).filter (fun i : Fin 50 => v.getLsbD i.val = true)) =
      (assigned .Q).filter (fun i => (i ∈ a ∨ i ∈ b) ∧ i ∈ c) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, v, BitVec.getLsbD_and,
      BitVec.getLsbD_or, qBits_get, assignedMask_spec, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq]
    tauto
  have hbound (w : BitVec 50) : (countBits w 50).toNat ≤ 50 := by
    rw [countBits_card]
    simpa using Finset.card_filter_le (univ : Finset (Fin 50)) (fun i : Fin 50 => w.getLsbD i.val = true)
  change (countBits u 50 + countBits v 50).toNat = _
  rw [BitVec.toNat_add_of_lt (by have := hbound u; have := hbound v; omega),
    countBits_card, countBits_card, hu, hv]
  rfl

private theorem assignedWord_bit (w i : Nat) : (assignedWord w).testBit i =
    if i < 46 then w.testBit i else w.testBit (i + 2) := by
  rw [assignedWord, Nat.testBit_or, Nat.testBit_and,
    show M46 = 2 ^ 46 - 1 from rfl, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < 46
  · simp [hi, show ¬ 46 ≤ i by omega]
  · have h : 48 + (i - 46) = i + 2 := by omega
    simp [hi, h, show 46 ≤ i by omega]

private theorem assignedWord_and (a b : Nat) :
    assignedWord (a &&& b) = assignedWord a &&& assignedWord b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, assignedWord_bit]
  split <;> simp_all

private theorem assignedWord_or (a b : Nat) :
    assignedWord (a ||| b) = assignedWord a ||| assignedWord b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, assignedWord_bit]
  split <;> simp_all

private theorem packed_count (w : BitVec 50) :
    pc48 (assignedWord w.toNat) = (countBits (w &&& assignedMask) 50).toNat := by
  let f (i : Nat) : Nat := if (assignedWord w.toNat).testBit i then 1 else 0
  let g (i : Nat) : Nat := if (w &&& assignedMask).getLsbD i then 1 else 0
  have hsum : (∑ i ∈ range 50, g i) < 2 ^ 7 := by
    dsimp only [g]
    rw [Finset.sum_boole]
    exact lt_of_le_of_lt (Finset.card_filter_le _ _) (by decide : (range 50).card < 2 ^ 7)
  rw [pc48_spec, popcountFuel_eq_sum, countBits_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  change (∑ i ∈ range 48, f i) = ∑ i ∈ range 50, g i
  have hpref : (∑ i ∈ range 46, f i) = ∑ i ∈ range 46, g i := by
    apply Finset.sum_congr rfl
    intro i hi'
    have hi := Finset.mem_range.mp hi'
    have hmask : assignedMask.getLsbD i = true := by
      have h := assignedMask_spec ⟨i, by omega⟩
      rw [h]
      simp [assigned, nInt_Q, hi]
    dsimp only [f, g]
    rw [assignedWord_bit, ite_eq_left hi, BitVec.getLsbD_and, hmask, Bool.and_true]
    rfl
  have h46 : assignedMask.getLsbD 46 = false := by decide
  have h47 : assignedMask.getLsbD 47 = false := by decide
  have h48 : assignedMask.getLsbD 48 = true := by decide
  have h49 : assignedMask.getLsbD 49 = true := by decide
  have hf : (∑ i ∈ range 2, f (46+i)) =
      (if w.toNat.testBit 48 then 1 else 0) + (if w.toNat.testBit 49 then 1 else 0) := by
    rw [show 2 = 1 + 1 by decide, Finset.sum_range_succ, Finset.sum_range_one]
    change f 46 + f 47 = _
    dsimp only [f]
    rw [assignedWord_bit, assignedWord_bit]
    rfl
  have hg : (∑ i ∈ range 4, g (46+i)) =
      (if w.toNat.testBit 48 then 1 else 0) + (if w.toNat.testBit 49 then 1 else 0) := by
    rw [show 4 = 3 + 1 by decide, Finset.sum_range_succ, show 3 = 2 + 1 by decide,
      Finset.sum_range_succ, show 2 = 1 + 1 by decide, Finset.sum_range_succ,
      Finset.sum_range_one]
    change g 46 + g 47 + g 48 + g 49 = _
    simp only [g, BitVec.getLsbD_and, h46, h47, h48, h49, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rfl
  rw [show 48 = 46 + 2 by decide, Finset.sum_range_add,
    show 50 = 46 + 4 by decide, Finset.sum_range_add, hpref, hf, hg]

private theorem packed_excess_eq (a b c : BitVec 50) :
    packedExcess (assignedWord a.toNat) (assignedWord b.toNat) (assignedWord c.toNat) =
      (excessBV a b c).toNat := by
  unfold packedExcess excessBV
  rw [← assignedWord_and, ← assignedWord_or, ← assignedWord_and,
    ← BitVec.toNat_and, ← BitVec.toNat_or, ← BitVec.toNat_and, packed_count, packed_count]
  symm
  apply BitVec.toNat_add_of_lt
  rw [countBits_card, countBits_card]
  have h₁ := Finset.card_filter_le (univ : Finset (Fin 50))
    (fun i : Fin 50 => (a &&& b &&& assignedMask).getLsbD i.val = true)
  have h₂ := Finset.card_filter_le (univ : Finset (Fin 50))
    (fun i : Fin 50 => ((a ||| b) &&& c &&& assignedMask).getLsbD i.val = true)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.reducePow] at h₁ h₂ ⊢
  omega

private theorem assignedIndex (w : BitVec 50) (h : qMatchingBV w = true) :
    ∃ i < 208, assignedWords.getD i 0 = assignedWord w.toNat := by
  obtain ⟨i, hi, hvalue⟩ := List.mem_iff_getElem.mp (fullWords_complete w h)
  refine ⟨i, by simpa [fullWords] using hi, ?_⟩
  rw [assignedWords_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi]
  simp [hvalue]

theorem q_excess_ge_six_of_rows (rows : ∀ i < 208, checkRow i = true)
    (a b c : Finset (EdgeIndex .Q))
    (ha : IsPerfectMatching .Q a) (hb : IsPerfectMatching .Q b)
    (hc : IsPerfectMatching .Q c) : 6 ≤ excess .Q a b c := by
  obtain ⟨i, hi, hia⟩ := assignedIndex (qBits a) (q_matching_sound a ha)
  obtain ⟨j, hj, hjb⟩ := assignedIndex (qBits b) (q_matching_sound b hb)
  obtain ⟨k, hk, hkc⟩ := assignedIndex (qBits c) (q_matching_sound c hc)
  have ordered : (i ≤ j ∧ j ≤ k) ∨ (i ≤ k ∧ k ≤ j) ∨ (j ≤ i ∧ i ≤ k) ∨
      (j ≤ k ∧ k ≤ i) ∨ (k ≤ i ∧ i ≤ j) ∨ (k ≤ j ∧ j ≤ i) := by omega
  rcases ordered with h | h | h | h | h | h
  · have h' := checkRow_sound (rows i hi) h.1 h.2 hk
    simpa only [hia, hjb, hkc, packed_excess_eq, q_excess_reflect] using h'
  · have h' := checkRow_sound (rows i hi) h.1 h.2 hj
    simpa only [hia, hjb, hkc, packed_excess_eq, q_excess_reflect, excess_eq_multiplicity,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h'
  · have h' := checkRow_sound (rows j hj) h.1 h.2 hk
    simpa only [hia, hjb, hkc, packed_excess_eq, q_excess_reflect, excess_eq_multiplicity,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h'
  · have h' := checkRow_sound (rows j hj) h.1 h.2 hi
    simpa only [hia, hjb, hkc, packed_excess_eq, q_excess_reflect, excess_eq_multiplicity,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h'
  · have h' := checkRow_sound (rows k hk) h.1 h.2 hj
    simpa only [hia, hjb, hkc, packed_excess_eq, q_excess_reflect, excess_eq_multiplicity,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h'
  · have h' := checkRow_sound (rows k hk) h.1 h.2 hi
    simpa only [hia, hjb, hkc, packed_excess_eq, q_excess_reflect, excess_eq_multiplicity,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h'

private def witnessLinks : (L : CC4SevenLetter) → Fin 3 → Finset (Sym2 (cc4SevenPole L).Vertex)
  | .Q => CC4SevenAttainLocal.qAttain
  | .N => CC4SevenAttainLocal.nAttain

private def witness (L : CC4SevenLetter) (k : Fin 3) : Finset (EdgeIndex L) :=
  univ.filter fun i =>
    if h : i.val < nInt L then (linkAt L ⟨i,h⟩).val ∈ witnessLinks L k else k = 0

instance (L : CC4SevenLetter) (M : Finset (EdgeIndex L)) : Decidable (IsPerfectMatching L M) := by
  unfold IsPerfectMatching
  infer_instance

private theorem witness_check (L : CC4SevenLetter) :
    (∀ k, IsPerfectMatching L (witness L k)) ∧
    (∀ i : Fin 4, danglingAt L i ∈ witness L 0 ∧ danglingAt L i ∉ witness L 1 ∧
      danglingAt L i ∉ witness L 2) ∧
    uncovered L (witness L 0) (witness L 1) (witness L 2) = (match L with | .Q => 6 | .N => 0) := by
  cases L <;> decide +kernel

/-- The lower bound and both attaining labellings in the paper's CC4 cost lemma. -/
theorem cc4_cost_and_attainment_of_rows (rows : ∀ i < 208, checkRow i = true) :
    (∀ a b c : Finset (EdgeIndex .Q), IsPerfectMatching .Q a → IsPerfectMatching .Q b →
      IsPerfectMatching .Q c → 6 ≤ excess .Q a b c) ∧
    HasAttainingLabelling .Q 6 ∧ HasAttainingLabelling .N 0 :=
  ⟨q_excess_ge_six_of_rows rows, ⟨witness .Q, witness_check .Q⟩, ⟨witness .N, witness_check .N⟩⟩

end SnarkBounds.CC4PaperCost
