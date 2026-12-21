module
public import SnarkBounds.DefectRatio.CC6BlockBounds
public import SnarkBounds.DefectRatio.PetersenCOddFactors
public import SnarkBounds.DefectRatio.CC6Unit
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph Cubic.Petersen

/-! ## 7. Explicit attaining `common.json` witnesses (`[4, 2, 4]`, cost `3` / `0`) -/

instance : NeZero (cc6PoleSize .P) := ⟨by decide⟩
instance : NeZero (cc6PoleSize .N) := ⟨by decide⟩

def witSym2 {n : Nat} [NeZero n] (p : Nat × Nat) : Sym2 (Fin n) :=
  s(Fin.ofNat n p.1, Fin.ofNat n p.2)

def p6LinksCanon : List Nat := p6Links.map (canonPairNat 118)
def n6LinksCanon : List Nat := n6Links.map (canonPairNat 58)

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

private lemma sym2_mem_edgeFinset_of_canon {N : Nat} [NeZero N] (es : List (Nat × Nat))
    (G : SimpleGraph (Fin N)) [Fintype G.edgeSet] (E : Finset (Sym2 (Fin N)))
    (hG : G.edgeFinset = E)
    (hE : E = (es.map fun e => s(Fin.ofNat N e.1, Fin.ofNat N e.2)).toFinset)
    (hbnd : ∀ e ∈ es, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2)
    (p : Nat × Nat) (hp : p.1 < N ∧ p.2 < N)
    (hcanon : (es.map (canonPairNat N)).any (· == canonPairNat N p) = true) :
    s(Fin.ofNat N p.1, Fin.ofNat N p.2) ∈ G.edgeFinset := by
  obtain ⟨c, hc_mem, hc_eq⟩ := List.any_eq_true.mp hcanon
  obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp hc_mem
  have hq := hbnd q hq_mem
  have h12 := canonPairNat_eq_iff ⟨hq.1, hq.2.1⟩ hp (beq_iff_eq.mp hc_eq)
  have hsym : s(Fin.ofNat N p.1, Fin.ofNat N p.2) = s(Fin.ofNat N q.1, Fin.ofNat N q.2) := by
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [← h1, ← h2, Sym2.eq_swap]
  rw [hsym, hG, hE, List.mem_toFinset, List.mem_map]
  exact ⟨q, hq_mem, rfl⟩

def listCheckOpenP (es : List (Nat × Nat)) (lD rD : Fin 3 → Bool) : Bool :=
  es.all (fun p => decide (p.1 < 118 ∧ p.2 < 118 ∧ p.1 ≠ p.2) &&
    p6LinksCanon.any (· == canonPairNat 118 p)) &&
  (es.map (canonPairNat 118)).Nodup &&
  (List.finRange (cc6PoleSize .P)).all fun v =>
    let dInt := (es.filter fun p => p.1 == v.val || p.2 == v.val).length
    let dL := (List.finRange 3).countP fun j => lD j && decide (cc6Left .P j = v)
    let dR := (List.finRange 3).countP fun j => rD j && decide (cc6Right .P j = v)
    dInt + dL + dR == 1

def listCheckOpenN (es : List (Nat × Nat)) (lD rD : Fin 3 → Bool) : Bool :=
  es.all (fun p => decide (p.1 < 58 ∧ p.2 < 58 ∧ p.1 ≠ p.2) &&
    n6LinksCanon.any (· == canonPairNat 58 p)) &&
  (es.map (canonPairNat 58)).Nodup &&
  (List.finRange (cc6PoleSize .N)).all fun v =>
    let dInt := (es.filter fun p => p.1 == v.val || p.2 == v.val).length
    let dL := (List.finRange 3).countP fun j => lD j && decide (cc6Left .N j = v)
    let dR := (List.finRange 3).countP fun j => rD j && decide (cc6Right .N j = v)
    dInt + dL + dR == 1

private lemma countP_eq_sum_fin3 (p : Fin 3 → Bool) :
    (List.finRange 3).countP p = ∑ j : Fin 3, if p j = true then 1 else 0 := by
  simp only [List.countP_eq_length_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    List.finRange_succ, List.finRange_zero, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  by_cases b0 : p 0 <;> by_cases b1 : p 1 <;> by_cases b2 : p 2 <;> simp [b0, b1, b2]

/-- Membership in a witness edge as a Boolean identity on `Fin n` (used for the `deg_one` proofs). -/
private lemma witSym2_mem_decide {n : Nat} [NeZero n] (v : Fin n) (p : Nat × Nat)
    (ha : p.1 < n) (hb : p.2 < n) :
    decide (v ∈ witSym2 (n := n) p) = (p.1 == v.val || p.2 == v.val) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
  unfold witSym2
  rw [Sym2.mem_iff, Fin.ext_iff, Fin.ext_iff, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

def mkOpenP (es : List (Nat × Nat)) (lD rD : Fin 3 → Bool)
    (hok : listCheckOpenP es lD rD = true) : OpenBlockPM .P :=
  let intern : Finset (Sym2 (Fin (cc6PoleSize .P))) :=
    (es.map (@witSym2 (cc6PoleSize .P) _)).toFinset
  { intern := intern
    intern_sub := by
      have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hok).1).1
      intro e he
      rw [List.mem_toFinset, List.mem_map] at he
      obtain ⟨p, hp, rfl⟩ := he
      have h2 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h1 p hp)
      have hb := of_decide_eq_true h2.1
      exact sym2_mem_edgeFinset_of_canon p6Links p6Graph p6EdgesFinset
        p6Graph_edgeFinset p6EdgesFinset_eq_map p6Links_bnd p ⟨hb.1, hb.2.1⟩ h2.2
    leftD := lD
    rightD := rD
    deg_one := by
      intro v
      have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hok).1).1
      have hnd_canon : (es.map (canonPairNat 118)).Nodup :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hok).1).2
      have hnodup : (es.map (@witSym2 (cc6PoleSize .P) _)).Nodup :=
        map_sym2_nodup_of_canon (fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h1 p hp)).1)
          hnd_canon
      have hall := ((Bool.and_eq_true _ _).mp hok).2
      have hdeg := beq_iff_eq.mp (List.all_eq_true.mp hall v (List.mem_finRange v))
      have hint : (intern.filter (fun e => v ∈ e)).card =
          (es.filter fun p => p.1 == v.val || p.2 == v.val).length := by
        have hfilt : intern.filter (fun e => v ∈ e) =
            ((es.map (@witSym2 (cc6PoleSize .P) _)).filter (fun e => decide (v ∈ e))).toFinset := by
          ext e
          simp only [intern, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        rw [hfilt, List.toFinset_card_of_nodup (hnodup.filter _), List.filter_map, List.length_map]
        congr 1
        apply List.filter_congr
        intro p hp
        have hb := of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h1 p hp)).1
        exact witSym2_mem_decide v p hb.1 hb.2.1
      have hL : (List.finRange 3).countP (fun j => lD j && decide (cc6Left .P j = v)) =
          ∑ j : Fin 3, if lD j = true ∧ cc6Left .P j = v then 1 else 0 := by
        rw [countP_eq_sum_fin3]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Bool.and_eq_true, decide_eq_true_eq]
      have hR : (List.finRange 3).countP (fun j => rD j && decide (cc6Right .P j = v)) =
          ∑ j : Fin 3, if rD j = true ∧ cc6Right .P j = v then 1 else 0 := by
        rw [countP_eq_sum_fin3]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Bool.and_eq_true, decide_eq_true_eq]
      rw [hint, ← hL, ← hR]
      exact hdeg }

def mkOpenN (es : List (Nat × Nat)) (lD rD : Fin 3 → Bool)
    (hok : listCheckOpenN es lD rD = true) : OpenBlockPM .N :=
  let intern : Finset (Sym2 (Fin (cc6PoleSize .N))) :=
    (es.map (@witSym2 (cc6PoleSize .N) _)).toFinset
  { intern := intern
    intern_sub := by
      have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hok).1).1
      intro e he
      rw [List.mem_toFinset, List.mem_map] at he
      obtain ⟨p, hp, rfl⟩ := he
      have h2 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h1 p hp)
      have hb := of_decide_eq_true h2.1
      exact sym2_mem_edgeFinset_of_canon n6Links n6Graph n6EdgesFinset
        n6Graph_edgeFinset n6EdgesFinset_eq_map n6Links_bnd p ⟨hb.1, hb.2.1⟩ h2.2
    leftD := lD
    rightD := rD
    deg_one := by
      intro v
      have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hok).1).1
      have hnd_canon : (es.map (canonPairNat 58)).Nodup :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hok).1).2
      have hnodup : (es.map (@witSym2 (cc6PoleSize .N) _)).Nodup :=
        map_sym2_nodup_of_canon (fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h1 p hp)).1)
          hnd_canon
      have hall := ((Bool.and_eq_true _ _).mp hok).2
      have hdeg := beq_iff_eq.mp (List.all_eq_true.mp hall v (List.mem_finRange v))
      have hint : (intern.filter (fun e => v ∈ e)).card =
          (es.filter fun p => p.1 == v.val || p.2 == v.val).length := by
        have hfilt : intern.filter (fun e => v ∈ e) =
            ((es.map (@witSym2 (cc6PoleSize .N) _)).filter (fun e => decide (v ∈ e))).toFinset := by
          ext e
          simp only [intern, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        rw [hfilt, List.toFinset_card_of_nodup (hnodup.filter _), List.filter_map, List.length_map]
        congr 1
        apply List.filter_congr
        intro p hp
        have hb := of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h1 p hp)).1
        exact witSym2_mem_decide v p hb.1 hb.2.1
      have hL : (List.finRange 3).countP (fun j => lD j && decide (cc6Left .N j = v)) =
          ∑ j : Fin 3, if lD j = true ∧ cc6Left .N j = v then 1 else 0 := by
        rw [countP_eq_sum_fin3]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Bool.and_eq_true, decide_eq_true_eq]
      have hR : (List.finRange 3).countP (fun j => rD j && decide (cc6Right .N j = v)) =
          ∑ j : Fin 3, if rD j = true ∧ cc6Right .N j = v then 1 else 0 := by
        rw [countP_eq_sum_fin3]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Bool.and_eq_true, decide_eq_true_eq]
      rw [hint, ← hL, ← hR]
      exact hdeg }

/-- Shared boundary mask `[false, false, false]` for layer 0 in `common.json` (`[4, 2, 4]`). -/
def sigma0 : Fin 3 → Bool := fun _ => false

/-- Shared boundary mask `[false, true, false]` for layer 1 in `common.json` (`[4, 2, 4]`). -/
def sigma1 : Fin 3 → Bool
  | 0 => false
  | 1 => true
  | 2 => false

/-- Shared boundary mask `[true, false, true]` for layer 2 in `common.json` (`[4, 2, 4]`). -/
def sigma2 : Fin 3 → Bool
  | 0 => true
  | 1 => false
  | 2 => true

def p6WitEs0 : List (Nat × Nat) :=
  [(0,4),(1,23),(2,24),(3,59),(5,7),(6,9),(8,77),
   (10,18),(11,25),(12,26),(13,27),(14,15),(16,17),(19,20),(21,22),
   (28,36),(29,30),(31,45),(32,41),(33,34),(35,44),(37,42),(38,43),(39,40),
   (46,54),(47,76),(48,49),(50,51),(52,61),(53,62),(55,60),(56,57),(58,63),
   (64,91),(65,94),(66,67),(68,69),(70,71),(72,81),(73,78),(74,79),(75,80),
   (82,95),(83,97),(84,98),(85,86),(87,96),(88,89),(90,99),(92,93),
   (100,113),(101,102),(103,104),(105,114),(106,115),(107,116),(108,117),(109,110),(111,112)]

def p6WitEs1 : List (Nat × Nat) :=
  [(0,113),(1,6),(2,41),(3,4),(5,78),(7,9),(8,60),
   (10,37),(11,12),(13,27),(14,23),(15,16),(17,18),(19,24),(20,25),(21,26),
   (28,55),(29,58),(30,44),(31,32),(33,42),(34,43),(35,36),(38,39),(40,45),
   (46,73),(47,48),(49,63),(50,59),(51,52),(53,54),(56,61),(57,62),
   (64,77),(65,79),(66,80),(67,68),(69,70),(71,72),(74,75),(76,81),
   (82,90),(83,84),(85,99),(86,95),(87,88),(89,98),(91,96),(92,97),(93,94),
   (100,108),(102,103),(104,105),(106,107),(109,114),(110,115),(111,116),(112,117)]

def p6WitEs2 : List (Nat × Nat) :=
  [(0,96),(2,7),(3,42),(4,9),(5,95),(6,8),
   (10,18),(11,40),(12,13),(14,23),(15,24),(16,25),(17,26),(20,21),(22,27),
   (28,41),(29,43),(30,31),(32,33),(34,35),(36,45),(37,38),(39,44),
   (46,59),(47,61),(48,62),(49,50),(51,60),(52,53),(54,63),(55,56),(57,58),
   (64,72),(65,66),(67,81),(68,77),(69,78),(70,79),(71,80),(73,74),(75,76),
   (82,109),(83,112),(84,85),(86,87),(88,97),(89,90),(91,92),(93,98),(94,99),
   (101,115),(102,116),(103,117),(104,113),(105,106),(107,108),(110,111)]

def n6WitEs0 : List (Nat × Nat) :=
  [(0,3),(1,53),(2,35),(4,12),(5,19),(6,7),(8,17),(9,18),(10,11),(13,14),(15,20),(16,21),
   (22,49),(23,24),(25,26),(27,28),(29,38),(30,39),(31,36),(32,37),(33,34),
   (40,48),(41,42),(43,44),(45,54),(46,47),(50,55),(51,56),(52,57)]

def n6WitEs1 : List (Nat × Nat) :=
  [(0,17),(1,36),(2,3),(4,31),(5,34),(6,20),(7,21),(8,9),(10,19),(11,12),(13,18),(14,15),
   (22,35),(23,52),(24,38),(25,39),(26,27),(28,37),(29,30),(32,33),
   (40,53),(42,56),(43,57),(44,45),(46,55),(47,48),(49,54),(50,51)]

def n6WitEs2 : List (Nat × Nat) :=
  [(1,3),(2,18),(4,17),(5,6),(7,8),(9,10),(11,20),(12,21),(14,19),(15,16),
   (22,30),(23,37),(24,25),(26,35),(27,36),(28,29),(31,32),(33,38),(34,39),
   (41,55),(42,43),(44,53),(45,46),(47,56),(48,57),(49,50),(51,52)]

theorem p6Wit0_ok : listCheckOpenP p6WitEs0 sigma0 sigma0 = true := by decide +kernel
theorem p6Wit1_ok : listCheckOpenP p6WitEs1 sigma1 sigma1 = true := by decide +kernel
theorem p6Wit2_ok : listCheckOpenP p6WitEs2 sigma2 sigma2 = true := by decide +kernel
theorem n6Wit0_ok : listCheckOpenN n6WitEs0 sigma0 sigma0 = true := by decide +kernel
theorem n6Wit1_ok : listCheckOpenN n6WitEs1 sigma1 sigma1 = true := by decide +kernel
theorem n6Wit2_ok : listCheckOpenN n6WitEs2 sigma2 sigma2 = true := by decide +kernel

/-- Attaining `P_6` open-block matchings from `common.json` (`bound = 3`). -/
def p6Wit0 : OpenBlockPM .P := mkOpenP p6WitEs0 sigma0 sigma0 p6Wit0_ok
def p6Wit1 : OpenBlockPM .P := mkOpenP p6WitEs1 sigma1 sigma1 p6Wit1_ok
def p6Wit2 : OpenBlockPM .P := mkOpenP p6WitEs2 sigma2 sigma2 p6Wit2_ok

/-- Attaining `N_6` open-block matchings from `common.json` (`bound = 0`). -/
def n6Wit0 : OpenBlockPM .N := mkOpenN n6WitEs0 sigma0 sigma0 n6Wit0_ok
def n6Wit1 : OpenBlockPM .N := mkOpenN n6WitEs1 sigma1 sigma1 n6Wit1_ok
def n6Wit2 : OpenBlockPM .N := mkOpenN n6WitEs2 sigma2 sigma2 n6Wit2_ok

end SnarkBounds.DefectRatio
