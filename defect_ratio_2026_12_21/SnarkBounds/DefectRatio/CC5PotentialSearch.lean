module

public import SnarkBounds.DefectRatio.BitMask
public import SnarkBounds.DefectRatio.CC5PotentialData

@[expose] public section

/-!
# Symmetric triple checker for the 27-vertex 5-pole `P` (`cl:cc5potential`)

Checks `cl:cc5potential` across all unordered triples `(x, y, z)` from `pWords`:
- `cov2 = cov2Of (x ||| y ||| z) <= 76` (`5 <= d(P, phi)`),
- if `cov2 = 76` (`d = 5`), then `leftType = (0, 2)` or `rightType = (2, 0)`,
- if `leftType = (2, 0)` or `rightType = (0, 2)`, then `cov2 <= 73` (`8 <= d`).

Uses byte-level `cov2Of`, pure `Nat.ble`/`Nat.beq`, hoisted pair terms, and
the exact constant `cov2Of z = 27` (`pWords_cov2_eq`) to skip pairs with
`cov2Of (x ||| y) <= 46`.
-/

namespace SnarkBounds.DefectRatio

/-- Mask of the `38` internal links (`0 .. 37`). -/
def M38 : Nat := 2 ^ 38 - 1

/-- Check `cl:cc5potential` on `(x, y, z)` using pure `Nat.ble`/`Nat.beq`. -/
def ok3Pair (ab l1ab l2ab r1ab r2ab z : Nat) : Bool :=
  let cov2 := cov2Of (ab ||| z)
  let l1 := l1ab + ((z >>> 38) &&& 1)
  let l2 := l2ab + ((z >>> 39) &&& 1)
  let r1 := r1ab + ((z >>> 40) &&& 1)
  let r2 := r2ab + ((z >>> 41) &&& 1)
  let left20 := Nat.beq l1 2 && Nat.beq l2 0
  let right02 := Nat.beq r1 0 && Nat.beq r2 2
  let left02 := Nat.beq l1 0 && Nat.beq l2 2
  let right20 := Nat.beq r1 2 && Nat.beq r2 0
  let lim := if left20 || right02 then 73 else if left02 || right20 then 76 else 75
  Nat.ble cov2 lim

/-- Direct triple form of `ok3Pair`. -/
def ok3P (x y z : Nat) : Bool :=
  ok3Pair (x ||| y)
    (((x >>> 38) &&& 1) + ((y >>> 38) &&& 1))
    (((x >>> 39) &&& 1) + ((y >>> 39) &&& 1))
    (((x >>> 40) &&& 1) + ((y >>> 40) &&& 1))
    (((x >>> 41) &&& 1) + ((y >>> 41) &&& 1))
    z

theorem ok3P_comm12 (x y z : Nat) : ok3P x y z = ok3P y x z := by
  unfold ok3P ok3Pair
  have hu : x ||| y = y ||| x := Nat.or_comm x y
  have h1 : ((x >>> 38) &&& 1) + ((y >>> 38) &&& 1) = ((y >>> 38) &&& 1) + ((x >>> 38) &&& 1) := by omega
  have h2 : ((x >>> 39) &&& 1) + ((y >>> 39) &&& 1) = ((y >>> 39) &&& 1) + ((x >>> 39) &&& 1) := by omega
  have h3 : ((x >>> 40) &&& 1) + ((y >>> 40) &&& 1) = ((y >>> 40) &&& 1) + ((x >>> 40) &&& 1) := by omega
  have h4 : ((x >>> 41) &&& 1) + ((y >>> 41) &&& 1) = ((y >>> 41) &&& 1) + ((x >>> 41) &&& 1) := by omega
  rw [hu, h1, h2, h3, h4]

theorem ok3P_comm23 (x y z : Nat) : ok3P x y z = ok3P x z y := by
  unfold ok3P ok3Pair
  have hu : ((x ||| y) ||| z) = ((x ||| z) ||| y) := by
    rw [Nat.or_assoc, Nat.or_comm y z, ← Nat.or_assoc]
  have h1 : ((x >>> 38) &&& 1) + ((y >>> 38) &&& 1) + ((z >>> 38) &&& 1) =
      ((x >>> 38) &&& 1) + ((z >>> 38) &&& 1) + ((y >>> 38) &&& 1) := by omega
  have h2 : ((x >>> 39) &&& 1) + ((y >>> 39) &&& 1) + ((z >>> 39) &&& 1) =
      ((x >>> 39) &&& 1) + ((z >>> 39) &&& 1) + ((y >>> 39) &&& 1) := by omega
  have h3 : ((x >>> 40) &&& 1) + ((y >>> 40) &&& 1) + ((z >>> 40) &&& 1) =
      ((x >>> 40) &&& 1) + ((z >>> 40) &&& 1) + ((y >>> 40) &&& 1) := by omega
  have h4 : ((x >>> 41) &&& 1) + ((y >>> 41) &&& 1) + ((z >>> 41) &&& 1) =
      ((x >>> 41) &&& 1) + ((z >>> 41) &&& 1) + ((y >>> 41) &&& 1) := by omega
  simp only [hu, h1, h2, h3, h4]

theorem pWords_cov2_eq : ∀ z ∈ pWords, cov2Of z = 27 := by
  decide +kernel

def checkPairWith (a b : Nat) (cs : List Nat) : Bool :=
  let ab := a ||| b
  Nat.ble (cov2Of ab) 46 ||
    cs.all (ok3Pair ab
      (((a >>> 38) &&& 1) + ((b >>> 38) &&& 1))
      (((a >>> 39) &&& 1) + ((b >>> 39) &&& 1))
      (((a >>> 40) &&& 1) + ((b >>> 40) &&& 1))
      (((a >>> 41) &&& 1) + ((b >>> 41) &&& 1)))

def checkTailP (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => checkPairWith a b (b :: bs) && checkTailP a bs

def checkRowP (i : Nat) : Bool :=
  match pWords.drop i with
  | [] => true
  | a :: tail => checkTailP a (a :: tail)

def checkRowsP (start count : Nat) : Bool :=
  (List.range count).all fun i => checkRowP (start + i)

theorem checkRowsP_sound (start count i : Nat) (hc : checkRowsP start count = true)
    (hi : start ≤ i) (hi' : i < start + count) : checkRowP i = true := by
  have h := List.all_eq_true.mp hc (i - start) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hi] using h

private theorem ok3Pair_of_cov2_le_46 (a b z : Nat) (hab : cov2Of (a ||| b) ≤ 46)
    (hz : z ∈ pWords) : ok3P a b z = true := by
  have hcovz : cov2Of z = 27 := pWords_cov2_eq z hz
  have hle : cov2Of ((a ||| b) ||| z) ≤ 73 :=
    (cov2Of_or_le (a ||| b) z).trans (by omega)
  unfold ok3P ok3Pair
  rw [Nat.ble_eq]
  split_ifs <;> omega

private theorem checkTailP_sound (a : Nat) (bs : List Nat)
    (hbs : ∀ z ∈ bs, z ∈ pWords) (h : checkTailP a bs = true)
    (j k : Nat) (hjk : j ≤ k) (hk : k < bs.length) :
    ok3P a (bs.getD j 0) (bs.getD k 0) = true := by
  induction bs generalizing j k with
  | nil => simp at hk
  | cons b tail ih =>
      simp only [checkTailP, Bool.and_eq_true] at h
      cases j with
      | zero =>
          rw [List.getD_cons_zero]
          have hmem : (b :: tail).getD k 0 ∈ b :: tail := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
            exact List.getElem_mem hk
          have hpair := h.1
          simp only [checkPairWith, Bool.or_eq_true, Nat.ble_eq] at hpair
          rcases hpair with h46 | hall
          · exact ok3Pair_of_cov2_le_46 a b _ h46 (hbs _ hmem)
          · exact List.all_eq_true.mp hall _ hmem
      | succ j =>
          cases k with
          | zero => omega
          | succ k =>
              rw [List.getD_cons_succ, List.getD_cons_succ]
              exact ih (fun z hz => hbs z (List.mem_cons_of_mem b hz)) h.2 j k (by omega) (by simpa using hk)

theorem checkRowP_sound {i j k : Nat} (h : checkRowP i = true)
    (hij : i ≤ j) (hjk : j ≤ k) (hk : k < 192) :
    ok3P (pWords.getD i 0) (pWords.getD j 0) (pWords.getD k 0) = true := by
  have hlen : k - i < (pWords.drop i).length := by
    rw [List.length_drop, pWords_length]
    omega
  have get (t : Nat) (ht : i ≤ t) : (pWords.drop i).getD (t - i) 0 = pWords.getD t 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_of_le ht]
  unfold checkRowP at h
  cases hs : pWords.drop i with
  | nil => simp [hs] at hlen
  | cons a tail =>
      rw [hs] at h
      have hdrop : ∀ z ∈ a :: tail, z ∈ pWords := by
        intro z hz
        rw [← hs] at hz
        exact List.mem_of_mem_drop hz
      have ha := get i (Nat.le_refl i)
      simp only [Nat.sub_self, hs, List.getD_cons_zero] at ha
      have hb := get j hij
      have hc := get k (Nat.le_trans hij hjk)
      rw [hs] at hb hc
      have res := checkTailP_sound a (a :: tail) hdrop h (j - i) (k - i) (by omega)
        (by simpa only [hs] using hlen)
      rw [hb, hc, ha] at res
      exact res

private theorem mem_pWords_index (x : Nat) (hx : x ∈ pWords) :
    ∃ i, i < 192 ∧ pWords.getD i 0 = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨i, by rw [← pWords_length]; exact hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem ok3P_all_of_rows (rows : ∀ i, i < 192 → checkRowP i = true)
    (x y z : Nat) (hx : x ∈ pWords) (hy : y ∈ pWords) (hz : z ∈ pWords) :
    ok3P x y z = true := by
  obtain ⟨i, hi, rfl⟩ := mem_pWords_index x hx
  obtain ⟨j, hj, rfl⟩ := mem_pWords_index y hy
  obtain ⟨k, hk, rfl⟩ := mem_pWords_index z hz
  have ordered : (i ≤ j ∧ j ≤ k) ∨ (i ≤ k ∧ k ≤ j) ∨ (j ≤ i ∧ i ≤ k) ∨
      (j ≤ k ∧ k ≤ i) ∨ (k ≤ i ∧ i ≤ j) ∨ (k ≤ j ∧ j ≤ i) := by omega
  rcases ordered with h | h | h | h | h | h
  · exact checkRowP_sound (rows i hi) h.1 h.2 hk
  · rw [ok3P_comm23]
    exact checkRowP_sound (rows i hi) h.1 h.2 hj
  · rw [ok3P_comm12]
    exact checkRowP_sound (rows j hj) h.1 h.2 hk
  · rw [ok3P_comm12, ok3P_comm23]
    exact checkRowP_sound (rows j hj) h.1 h.2 hi
  · rw [ok3P_comm23, ok3P_comm12]
    exact checkRowP_sound (rows k hk) h.1 h.2 hj
  · rw [ok3P_comm12, ok3P_comm23, ok3P_comm12]
    exact checkRowP_sound (rows k hk) h.1 h.2 hi

theorem ok3P_spec (x y z : Nat) (h : ok3P x y z = true) :
    let cov2 := cov2Of (x ||| y ||| z)
    let l1 := ((x >>> 38) &&& 1) + ((y >>> 38) &&& 1) + ((z >>> 38) &&& 1)
    let l2 := ((x >>> 39) &&& 1) + ((y >>> 39) &&& 1) + ((z >>> 39) &&& 1)
    let r1 := ((x >>> 40) &&& 1) + ((y >>> 40) &&& 1) + ((z >>> 40) &&& 1)
    let r2 := ((x >>> 41) &&& 1) + ((y >>> 41) &&& 1) + ((z >>> 41) &&& 1)
    cov2 ≤ 76 ∧
      (cov2 = 76 → (l1 = 0 ∧ l2 = 2) ∨ (r1 = 2 ∧ r2 = 0)) ∧
      (((l1 = 2 ∧ l2 = 0) ∨ (r1 = 0 ∧ r2 = 2)) → cov2 ≤ 73) := by
  unfold ok3P ok3Pair at h
  simp only [Nat.ble_eq] at h
  dsimp only
  split_ifs at h with hlong hshort
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hlong
    refine ⟨by omega, fun h76 => by omega, fun _ => h⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hlong hshort
    refine ⟨h, fun _ => hshort, fun htr => False.elim (hlong htr)⟩
  · refine ⟨by omega, fun h76 => by omega, fun htr => by
      exfalso; apply hlong; simpa only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] using htr⟩

end SnarkBounds.DefectRatio
