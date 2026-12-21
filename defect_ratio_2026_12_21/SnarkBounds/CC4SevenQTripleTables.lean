module

public import SnarkBounds.CC4SevenQLocal
public import SnarkBounds.CC4SevenQTriplePacked
public import SnarkBounds.CC5Popcount

@[expose] public section


/-!
# Triple check of the local potential for `Q`

For three local matchings `x, y, z` of `Q` (words of `CC4SevenQLocal.qLocal`) the
local coverage and boundary states are computed from the terminal signatures:

* `cov = popcount (x ||| y ||| z) + [μ(20) ≠ 0] + [μ(30) ≠ 0]`, where `μ(v)` is the
  3-bit mask of the members missing terminal `v`;
* `s = 8 μ(2) + μ(9)`, `t = 8 μ(20) + μ(30)`;
* the potential inequality `cov + h(s) ≤ 42 + h(t)` (`T_Q(s,t) ≤ 42 + h(t) - h(s)`
  for the local maxima `T_Q`).

`ok3` evaluates this on packed entries.  `rowOK i` checks the triple inequality for
the first matching `qEntry i` and all pairs `y, z` of entries, and the module
`CC4SevenQTripleRows*` proves `rowOK i = true` for every `i < 208`.
-/

namespace SnarkBounds.CC4SevenQTriple

open SnarkBounds SnarkBounds.CC4SevenBits

/-- Low 46 bits. -/
def M46 : Nat := 2 ^ 46 - 1

/-- Low 50 bits. -/
def M50 : Nat := 2 ^ 50 - 1

/-- Packed entry `i`: the local matching in the low 46 bits, the signature above. -/
def qEntry (i : Nat) : Nat := (qPack >>> (50 * i)) &&& M50

/-- Popcount of a byte, read from `qPackPC`. -/
def pcb (b : Nat) : Nat := (qPackPC >>> (4 * b)) &&& 15

/-- Popcount of a 48-bit word, by bytes. -/
def pc48 (u : Nat) : Nat :=
  pcb (u &&& 255) + pcb ((u >>> 8) &&& 255) + pcb ((u >>> 16) &&& 255) +
    pcb ((u >>> 24) &&& 255) + pcb ((u >>> 32) &&& 255) + pcb ((u >>> 40) &&& 255)

/-- The potential `h` on a boundary state, read from `qPackH`. -/
def hv (s : Nat) : Nat := (qPackH >>> (2 * s)) &&& 3

/-- The potential inequality for one triple, `sx, sy, sz` the terminal signatures. -/
def ok3 (x sx y sy z sz : Nat) : Bool :=
  let f2 := (sx &&& 1) + 2 * (sy &&& 1) + 4 * (sz &&& 1)
  let f9 := ((sx >>> 1) &&& 1) + 2 * ((sy >>> 1) &&& 1) + 4 * ((sz >>> 1) &&& 1)
  let f20 := ((sx >>> 2) &&& 1) + 2 * ((sy >>> 2) &&& 1) + 4 * ((sz >>> 2) &&& 1)
  let f30 := ((sx >>> 3) &&& 1) + 2 * ((sy >>> 3) &&& 1) + 4 * ((sz >>> 3) &&& 1)
  let s := 8 * f2 + f9
  let t := 8 * f20 + f30
  let cov := pc48 (x ||| y ||| z) + (if f20 = 0 then 0 else 1) + (if f30 = 0 then 0 else 1)
  decide (cov + hv s ≤ 42 + hv t)

/-- The inequality for `x` against all packed entries `z` from index `j`. -/
def rowZ (x sx y sy : Nat) (j : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
      let e := qEntry j
      ok3 x sx y sy (e &&& M46) (e >>> 46) && rowZ x sx y sy (j + 1) n

/-- The inequality for `x` against all pairs of packed entries from index `j`. -/
def rowY (x sx : Nat) (j : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
      let e := qEntry j
      rowZ x sx (e &&& M46) (e >>> 46) 0 208 && rowY x sx (j + 1) n

/-- Row `i`: the potential inequality for the first matching `qEntry i` and all pairs. -/
def rowOK (i : Nat) : Bool :=
  rowY (qEntry i &&& M46) (qEntry i >>> 46) 0 208

/-- The potential `h` of `lem:potential` on the 64 boundary states (certificate `h`). -/
def hList : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 2, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 2, 1, 1, 0, 0, 1, 1, 1, 1, 2, 1, 0, 0, 0, 1, 0, 1, 1, 1]

/-! ## Semantics of the packed constants -/

theorem pcb_spec : ∀ b, b < 256 → pcb b = popcountFuel 8 b := by
  decide +kernel

theorem hv_spec : ∀ s, s < 64 → hv s = hList.getD s 0 := by
  decide +kernel

theorem pcb_and (v : Nat) : pcb (v &&& 255) = popcountFuel 8 v := by
  have hlt : v &&& 255 < 256 := by
    have := Nat.and_le_right (n := v) (m := 255)
    omega
  rw [pcb_spec _ hlt]
  have e : v &&& 255 = v &&& (2 ^ 8 - 1) := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod, ← popcountFuel_eight_mod]

theorem pc_split8 (k u : Nat) : popcountFuel (8 + k) u = popcountFuel 8 u + popcountFuel k (u >>> 8) := by
  rw [popcountFuel_add, Nat.shiftRight_eq_div_pow]

theorem pc48_spec (u : Nat) : pc48 u = popcountFuel 48 u := by
  have hA : ∀ k v, popcountFuel (8 + k) v = popcountFuel 8 v + popcountFuel k (v >>> 8) :=
    fun k v => pc_split8 k v
  have s2 : (u >>> 8) >>> 8 = u >>> 16 := (Nat.shiftRight_add u 8 8).symm
  have s3 : (u >>> 16) >>> 8 = u >>> 24 := (Nat.shiftRight_add u 16 8).symm
  have s4 : (u >>> 24) >>> 8 = u >>> 32 := (Nat.shiftRight_add u 24 8).symm
  have s5 : (u >>> 32) >>> 8 = u >>> 40 := (Nat.shiftRight_add u 32 8).symm
  have e1 : popcountFuel 48 u = popcountFuel 8 u + popcountFuel 40 (u >>> 8) := hA 40 u
  have e2 : popcountFuel 40 (u >>> 8) = popcountFuel 8 (u >>> 8) + popcountFuel 32 (u >>> 16) := by
    have h := hA 32 (u >>> 8)
    rw [s2] at h
    exact h
  have e3 : popcountFuel 32 (u >>> 16) = popcountFuel 8 (u >>> 16) + popcountFuel 24 (u >>> 24) := by
    have h := hA 24 (u >>> 16)
    rw [s3] at h
    exact h
  have e4 : popcountFuel 24 (u >>> 24) = popcountFuel 8 (u >>> 24) + popcountFuel 16 (u >>> 32) := by
    have h := hA 16 (u >>> 24)
    rw [s4] at h
    exact h
  have e5 : popcountFuel 16 (u >>> 32) = popcountFuel 8 (u >>> 32) + popcountFuel 8 (u >>> 40) := by
    have h := hA 8 (u >>> 32)
    rw [s5] at h
    exact h
  unfold pc48
  rw [pcb_and, pcb_and, pcb_and, pcb_and, pcb_and, pcb_and, e1, e2, e3, e4, e5]
  omega

/-! ## Linking the packed entries to `qLocal` -/

/-- Positions of the internal edges at a terminal `v` of `Q`. -/
def qTermPos (v : Nat) : List Nat := (SnarkBounds.CC4SevenQLocal.qCons.getD v ([], true)).1

/-- The terminal `v` is missed by the matching `x` (its connector edge lies in the member). -/
def missBit (x v : Nat) : Nat := if cntB x (qTermPos v) = 0 then 1 else 0

/-- The terminal signature of a matching: bit `0, 1, 2, 3` for the terminals `2, 9, 20, 30`. -/
def tSig (x : Nat) : Nat := missBit x 2 + 2 * missBit x 9 + 4 * missBit x 20 + 8 * missBit x 30

theorem missBit_le (x v : Nat) : missBit x v ≤ 1 := by
  unfold missBit
  split <;> omega

theorem tSig_bits_key : ∀ a < 2, ∀ b < 2, ∀ c < 2, ∀ d < 2,
    ((a + 2 * b + 4 * c + 8 * d) &&& 1 = a) ∧ (((a + 2 * b + 4 * c + 8 * d) >>> 1) &&& 1 = b) ∧
      (((a + 2 * b + 4 * c + 8 * d) >>> 2) &&& 1 = c) ∧
      (((a + 2 * b + 4 * c + 8 * d) >>> 3) &&& 1 = d) := by
  decide

theorem tSig_b0 (x : Nat) : tSig x &&& 1 = missBit x 2 :=
  (tSig_bits_key _ (by have := missBit_le x 2; omega) _ (by have := missBit_le x 9; omega)
    _ (by have := missBit_le x 20; omega) _ (by have := missBit_le x 30; omega)).1

theorem tSig_b1 (x : Nat) : (tSig x >>> 1) &&& 1 = missBit x 9 :=
  (tSig_bits_key _ (by have := missBit_le x 2; omega) _ (by have := missBit_le x 9; omega)
    _ (by have := missBit_le x 20; omega) _ (by have := missBit_le x 30; omega)).2.1

theorem tSig_b2 (x : Nat) : (tSig x >>> 2) &&& 1 = missBit x 20 :=
  (tSig_bits_key _ (by have := missBit_le x 2; omega) _ (by have := missBit_le x 9; omega)
    _ (by have := missBit_le x 20; omega) _ (by have := missBit_le x 30; omega)).2.2.1

theorem tSig_b3 (x : Nat) : (tSig x >>> 3) &&& 1 = missBit x 30 :=
  (tSig_bits_key _ (by have := missBit_le x 2; omega) _ (by have := missBit_le x 9; omega)
    _ (by have := missBit_le x 20; omega) _ (by have := missBit_le x 30; omega)).2.2.2

/-- The packed signature of entry `i` is the signature of `qLocal[i]`, and the packed
matching is `qLocal[i]`, for every `i < 208`. -/
theorem qEntry_link : ∀ i, i < 208 →
    qEntry i &&& M46 = SnarkBounds.CC4SevenQLocal.qLocal.getD i 0 ∧
      qEntry i >>> 46 = tSig (SnarkBounds.CC4SevenQLocal.qLocal.getD i 0) := by
  have h : (List.range 208).all (fun i =>
      decide (qEntry i &&& M46 = SnarkBounds.CC4SevenQLocal.qLocal.getD i 0) &&
        decide (qEntry i >>> 46 = tSig (SnarkBounds.CC4SevenQLocal.qLocal.getD i 0))) = true := by
    decide +kernel
  intro i hi
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-! ## From the row checks to the potential inequality -/

theorem rowZ_spec (x sx y sy : Nat) : ∀ n j, rowZ x sx y sy j n = true →
    ∀ k, j ≤ k → k < j + n → ok3 x sx y sy (qEntry k &&& M46) (qEntry k >>> 46) = true
  | 0, j, _, k, _, hk => by omega
  | n + 1, j, h, k, hjk, hkn => by
      simp only [rowZ, Bool.and_eq_true] at h
      by_cases hkj : k = j
      · subst hkj
        exact h.1
      · exact rowZ_spec x sx y sy n (j + 1) h.2 k (by omega) (by omega)

theorem rowY_spec (x sx : Nat) : ∀ n j, rowY x sx j n = true →
    ∀ k, j ≤ k → k < j + n → rowZ x sx (qEntry k &&& M46) (qEntry k >>> 46) 0 208 = true
  | 0, j, _, k, _, hk => by omega
  | n + 1, j, h, k, hjk, hkn => by
      simp only [rowY, Bool.and_eq_true] at h
      by_cases hkj : k = j
      · subst hkj
        exact h.1
      · exact rowY_spec x sx n (j + 1) h.2 k (by omega) (by omega)

theorem qLocal_length : SnarkBounds.CC4SevenQLocal.qLocal.length = 208 := by
  decide +kernel

/-- Every local matching lies at an index of the packed table. -/
theorem mem_qLocal_index (x : Nat) (hx : x ∈ SnarkBounds.CC4SevenQLocal.qLocal) :
    ∃ i, i < 208 ∧ SnarkBounds.CC4SevenQLocal.qLocal.getD i 0 = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨i, by rw [← qLocal_length]; exact hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Signature-valued misses at the terminals, for three matchings. -/
def qMu (x y z v : Nat) : Nat := missBit x v + 2 * missBit y v + 4 * missBit z v

/-- The row checks give the local triple inequality for all triples of local matchings:
`cov + h(s) ≤ 42 + h(t)`, with `cov = popcount(x ∪ y ∪ z) + [μ(20) ≠ 0] + [μ(30) ≠ 0]`,
`s = 8 μ(2) + μ(9)`, `t = 8 μ(20) + μ(30)`, and `μ(v)` the 3-bit mask of the members of
the triple missing the terminal `v`. -/
theorem qTriple_potential_of_rows (hrows : ∀ i, i < 208 → rowOK i = true)
    (x y z : Nat) (hx : x ∈ SnarkBounds.CC4SevenQLocal.qLocal)
    (hy : y ∈ SnarkBounds.CC4SevenQLocal.qLocal) (hz : z ∈ SnarkBounds.CC4SevenQLocal.qLocal) :
    pc48 (x ||| y ||| z) + (if qMu x y z 20 = 0 then 0 else 1) + (if qMu x y z 30 = 0 then 0 else 1)
        + hv (8 * qMu x y z 2 + qMu x y z 9) ≤
      42 + hv (8 * qMu x y z 20 + qMu x y z 30) := by
  obtain ⟨i, hi, rfl⟩ := mem_qLocal_index x hx
  obtain ⟨j, hj, rfl⟩ := mem_qLocal_index y hy
  obtain ⟨k, hk, rfl⟩ := mem_qLocal_index z hz
  obtain ⟨hxi, hsi⟩ := qEntry_link i hi
  obtain ⟨hxj, hsj⟩ := qEntry_link j hj
  obtain ⟨hxk, hsk⟩ := qEntry_link k hk
  have hrow := hrows i hi
  unfold rowOK at hrow
  rw [hxi, hsi] at hrow
  have hY := rowY_spec _ _ 208 0 hrow j (Nat.zero_le _) hj
  rw [hxj, hsj] at hY
  have hZ := rowZ_spec _ _ _ _ 208 0 hY k (Nat.zero_le _) hk
  rw [hxk, hsk] at hZ
  unfold ok3 at hZ
  simp only [tSig_b0, tSig_b1, tSig_b2, tSig_b3] at hZ
  exact of_decide_eq_true hZ

/-- The same inequality with the potential read from the certificate list `hList`. -/
theorem qTriple_potential_list (hrows : ∀ i, i < 208 → rowOK i = true)
    (x y z : Nat) (hx : x ∈ SnarkBounds.CC4SevenQLocal.qLocal)
    (hy : y ∈ SnarkBounds.CC4SevenQLocal.qLocal) (hz : z ∈ SnarkBounds.CC4SevenQLocal.qLocal) :
    pc48 (x ||| y ||| z) + (if qMu x y z 20 = 0 then 0 else 1) + (if qMu x y z 30 = 0 then 0 else 1)
        + hList.getD (8 * qMu x y z 2 + qMu x y z 9) 0 ≤
      42 + hList.getD (8 * qMu x y z 20 + qMu x y z 30) 0 := by
  have hs : 8 * qMu x y z 2 + qMu x y z 9 < 64 := by
    unfold qMu
    have := missBit_le x 2
    have := missBit_le y 2
    have := missBit_le z 2
    have := missBit_le x 9
    have := missBit_le y 9
    have := missBit_le z 9
    omega
  have ht : 8 * qMu x y z 20 + qMu x y z 30 < 64 := by
    unfold qMu
    have := missBit_le x 20
    have := missBit_le y 20
    have := missBit_le z 20
    have := missBit_le x 30
    have := missBit_le y 30
    have := missBit_le z 30
    omega
  rw [← hv_spec _ hs, ← hv_spec _ ht]
  exact qTriple_potential_of_rows hrows x y z hx hy hz

end SnarkBounds.CC4SevenQTriple
