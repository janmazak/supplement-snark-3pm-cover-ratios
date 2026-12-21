module

public import SnarkBounds.TransferTBRR
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Cases
public import SnarkBounds.TBRRPackedData

@[expose] public section


namespace SnarkBounds

/-! A direct, executable version of the four-terminal column enumerator used by
`ladder3`.  The entries are intentionally small natural masks: the proof below
is a finite reflection theorem, not a theorem about an externally supplied
integer array. -/

structure LocalLink where
  index : Nat
  left : Nat
  right : Nat
deriving DecidableEq

structure LocalStub where
  vertex : Nat
  bit : Nat
deriving DecidableEq

structure LocalPole where
  vertexCount : Nat
  links : List LocalLink
  stubs : List LocalStub
deriving DecidableEq

structure LocalMatching where
  linkMask : Nat
  boundaryMask : Nat
deriving DecidableEq

def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseNat x ys

def edgeChoices (v : Nat) (remaining : List Nat) (links : List LocalLink) :
    List (Nat × Nat) :=
  links.filterMap fun e =>
    if e.left = v ∧ e.right ∈ remaining then
      some (e.right, e.index)
    else if e.right = v ∧ e.left ∈ remaining then
      some (e.left, e.index)
    else
      none

def stubChoices (v : Nat) (stubs : List LocalStub) : List Nat :=
  (stubs.filter (fun s => s.vertex = v)).map (fun s => s.bit)

def enumerateAux : Nat → List Nat → List LocalLink → List LocalStub →
    Nat → Nat → List LocalMatching
  | 0, _, _, _, _, _ => []
  | _fuel + 1, [], _, _, linkMask, boundaryMask =>
      [{ linkMask := linkMask, boundaryMask := boundaryMask }]
  | fuel + 1, v :: rest, links, stubs, linkMask, boundaryMask =>
      let byStub := (stubChoices v stubs).flatMap fun bit =>
        enumerateAux fuel rest links stubs linkMask (boundaryMask ||| (2 ^ bit))
      let byEdge := (edgeChoices v rest links).flatMap fun choice =>
        enumerateAux fuel (eraseNat choice.1 rest) links stubs
          (linkMask ||| (2 ^ choice.2)) boundaryMask
      byStub ++ byEdge

def enumerateLocal (P : LocalPole) : List LocalMatching :=
  enumerateAux (P.vertexCount + 1) (List.range P.vertexCount)
    P.links P.stubs 0 0

lemma eraseNat_length_le (x : Nat) (ys : List Nat) : (eraseNat x ys).length ≤ ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
      dsimp [eraseNat]
      split_ifs
      · omega
      · dsimp; omega

lemma enumerateAux_fuel_invar (fuel1 fuel2 : Nat) (remaining : List Nat)
    (links : List LocalLink) (stubs : List LocalStub) (lmask bmask : Nat)
    (h1 : remaining.length < fuel1) (h2 : remaining.length < fuel2) :
    enumerateAux fuel1 remaining links stubs lmask bmask =
      enumerateAux fuel2 remaining links stubs lmask bmask := by
  induction' hlen : remaining.length using Nat.strong_induction_on with n ih generalizing fuel1 fuel2 remaining lmask bmask
  cases remaining with
  | nil =>
      cases fuel1 with | zero => omega | succ f1 =>
      cases fuel2 with | zero => omega | succ f2 =>
      rfl
  | cons v rest =>
      cases fuel1 with | zero => omega | succ f1 =>
      cases fuel2 with | zero => omega | succ f2 =>
      dsimp [enumerateAux]
      have hrest_len : rest.length < n := by dsimp at hlen; omega
      have hf1 : rest.length < f1 := by dsimp at h1; omega
      have hf2 : rest.length < f2 := by dsimp at h2; omega
      congr 1
      · apply List.flatMap_congr
        intro bit _
        exact ih rest.length hrest_len f1 f2 rest lmask (bmask ||| 2 ^ bit) hf1 hf2 rfl
      · apply List.flatMap_congr
        intro choice _
        have hchoice_len : (eraseNat choice.1 rest).length < n := by
          have hle := eraseNat_length_le choice.1 rest
          dsimp at hlen; omega
        have hchoice_f1 : (eraseNat choice.1 rest).length < f1 := by
          have hle := eraseNat_length_le choice.1 rest; omega
        have hchoice_f2 : (eraseNat choice.1 rest).length < f2 := by
          have hle := eraseNat_length_le choice.1 rest; omega
        exact ih (eraseNat choice.1 rest).length hchoice_len f1 f2 (eraseNat choice.1 rest)
          (lmask ||| 2 ^ choice.2) bmask hchoice_f1 hchoice_f2 rfl

/-- Named fuel-sufficiency theorem: any fuel strictly greater than remaining.length
    computes the identical result to remaining.length + 1. -/
theorem enumerateAux_fuel_sufficient (fuel : Nat) (remaining : List Nat)
    (links : List LocalLink) (stubs : List LocalStub) (lmask bmask : Nat)
    (hfuel : remaining.length < fuel) :
    enumerateAux fuel remaining links stubs lmask bmask =
      enumerateAux (remaining.length + 1) remaining links stubs lmask bmask :=
  enumerateAux_fuel_invar fuel (remaining.length + 1) remaining links stubs lmask bmask hfuel (by omega)

/-- Fuel sufficiency for full pole enumeration: fuel = P.vertexCount + 1 is sufficient. -/
theorem enumerateLocal_fuel_sufficient (P : LocalPole) (fuel : Nat) (hfuel : P.vertexCount < fuel) :
    enumerateAux fuel (List.range P.vertexCount) P.links P.stubs 0 0 = enumerateLocal P := by
  have hlen : (List.range P.vertexCount).length = P.vertexCount := by simp
  rw [enumerateLocal]
  have h := enumerateAux_fuel_sufficient fuel (List.range P.vertexCount) P.links P.stubs 0 0 (by rw [hlen]; exact hfuel)
  rw [hlen] at h
  exact h

def aLinks : List LocalLink :=
  [ { index := 0, left := 0, right := 1 },
    { index := 1, left := 1, right := 2 },
    { index := 2, left := 2, right := 3 },
    { index := 3, left := 0, right := 5 },
    { index := 4, left := 1, right := 6 },
    { index := 5, left := 2, right := 7 },
    { index := 6, left := 3, right := 8 },
    { index := 7, left := 4, right := 6 },
    { index := 8, left := 6, right := 8 },
    { index := 9, left := 8, right := 5 },
    { index := 10, left := 5, right := 7 },
    { index := 11, left := 7, right := 4 } ]

def tPole : LocalPole :=
  { vertexCount := 10
    links := aLinks ++ [{ index := 12, left := 0, right := 9 }]
    stubs := [ { vertex := 4, bit := 0 }, { vertex := 3, bit := 2 },
               { vertex := 9, bit := 1 }, { vertex := 9, bit := 3 } ] }

def bPole : LocalPole :=
  { vertexCount := 10
    links := aLinks.map (fun e =>
      { index := e.index, left := e.left + 1, right := e.right + 1 }) ++
      [{ index := 12, left := 0, right := 1 }]
    stubs := [ { vertex := 0, bit := 0 }, { vertex := 0, bit := 2 },
               { vertex := 4, bit := 1 }, { vertex := 5, bit := 3 } ] }

def rPole : LocalPole :=
  { vertexCount := 2
    links := [{ index := 0, left := 0, right := 1 }]
    stubs := [ { vertex := 0, bit := 0 }, { vertex := 0, bit := 2 },
               { vertex := 1, bit := 1 }, { vertex := 1, bit := 3 } ] }

def popcountNat (x : Nat) : Nat :=
  (Finset.range 64).filter (fun i => (x / (2 ^ i)) % 2 = 1) |>.card

def bitAt (x k : Nat) : Nat := (x / (2 ^ k)) % 2

lemma bitAt_le_one (x k : Nat) : bitAt x k ≤ 1 := by
  dsimp [bitAt]
  omega

lemma bitAt_eq_one_iff_testBit (x k : Nat) :
    bitAt x k = 1 ↔ x.testBit k = true := by
  dsimp [bitAt, Nat.testBit]
  simp [Nat.shiftRight_eq_div_pow]

lemma bitAt_or_eq_one_iff (x y k : Nat) :
    bitAt (x ||| y) k = 1 ↔ bitAt x k = 1 ∨ bitAt y k = 1 := by
  rw [bitAt_eq_one_iff_testBit, Nat.testBit_or]
  simp [bitAt_eq_one_iff_testBit]

lemma bitAt_pow_eq_one_iff (i k : Nat) :
    bitAt (2 ^ i) k = 1 ↔ i = k := by
  rw [bitAt_eq_one_iff_testBit, Nat.testBit_two_pow]
  simp

lemma foldl_or_pow_bitAt_acc (xs : List LocalLink) (acc k : Nat) :
    bitAt (xs.foldl (fun z e => z ||| (2 ^ e.index)) acc) k = 1 ↔
      bitAt acc k = 1 ∨ ∃ e ∈ xs, e.index = k := by
  induction xs generalizing acc with
  | nil => simp
  | cons e es ih =>
      simp only [List.foldl_cons]
      rw [ih]
      rw [bitAt_or_eq_one_iff, bitAt_pow_eq_one_iff]
      simp [List.mem_cons, or_assoc, or_left_comm, or_comm]

lemma foldl_or_pow_bitAt (xs : List LocalLink) (k : Nat) :
    bitAt (xs.foldl (fun z e => z ||| (2 ^ e.index)) 0) k = 1 ↔
      ∃ e ∈ xs, e.index = k := by
  simpa [bitAt] using (foldl_or_pow_bitAt_acc xs 0 k)

lemma foldl_or_stub_bitAt_acc (xs : List LocalStub) (acc k : Nat) :
    bitAt (xs.foldl (fun z s => z ||| (2 ^ s.bit)) acc) k = 1 ↔
      bitAt acc k = 1 ∨ ∃ s ∈ xs, s.bit = k := by
  induction xs generalizing acc with
  | nil => simp
  | cons s ss ih =>
      simp only [List.foldl_cons]
      rw [ih]
      rw [bitAt_or_eq_one_iff, bitAt_pow_eq_one_iff]
      simp [List.mem_cons, or_assoc, or_left_comm, or_comm]

lemma foldl_or_stub_bitAt (xs : List LocalStub) (k : Nat) :
    bitAt (xs.foldl (fun z s => z ||| (2 ^ s.bit)) 0) k = 1 ↔
      ∃ s ∈ xs, s.bit = k := by
  simpa [bitAt] using (foldl_or_stub_bitAt_acc xs 0 k)

def fieldMask (d₁ d₂ d₃ k : Nat) : Nat :=
  bitAt d₁ k ||| (2 * bitAt d₂ k) ||| (4 * bitAt d₃ k)

def transferState (d₁ d₂ d₃ : Nat) : Nat × Nat :=
  let f₀ := fieldMask d₁ d₂ d₃ 0
  let f₁ := fieldMask d₁ d₂ d₃ 1
  let f₂ := fieldMask d₁ d₂ d₃ 2
  let f₃ := fieldMask d₁ d₂ d₃ 3
  (f₀ ||| (f₁ * 8), f₂ ||| (f₃ * 8))

def localCoverage (m₁ m₂ m₃ : LocalMatching) : Nat :=
  popcountNat (m₁.linkMask ||| m₂.linkMask ||| m₃.linkMask) +
    (if fieldMask m₁.boundaryMask m₂.boundaryMask m₃.boundaryMask 2 ≠ 0 then 1 else 0) +
    (if fieldMask m₁.boundaryMask m₂.boundaryMask m₃.boundaryMask 3 ≠ 0 then 1 else 0)

def triples (xs : List LocalMatching) : List (LocalMatching × LocalMatching × LocalMatching) :=
  xs.flatMap fun x => xs.flatMap fun y => xs.map fun z => (x, y, z)

def stateList : List (Fin 64) := List.ofFn (fun i : Fin 64 => i)

theorem tPole_matching_count : (enumerateLocal tPole).length = 12 := by
  decide +kernel

theorem bPole_matching_count : (enumerateLocal bPole).length = 12 := by
  decide +kernel

theorem rPole_matching_count : (enumerateLocal rPole).length = 5 := by
  decide +kernel

/-! ### 2.1 Local enumerator semantics -/

def selectedLinks (P : LocalPole) (m : LocalMatching) : List LocalLink :=
  P.links.filter (fun e => bitAt m.linkMask e.index == 1)

def selectedStubs (P : LocalPole) (m : LocalMatching) : List LocalStub :=
  P.stubs.filter (fun s => bitAt m.boundaryMask s.bit == 1)

/-- A local matching is a local perfect matching if:
    - every selected internal link belongs to P.links;
    - every selected boundary stub belongs to P.stubs;
    - every internal vertex is incident with exactly one selected link or stub. -/
def isLocalPerfectMatchingB (P : LocalPole) (m : LocalMatching) : Bool :=
  (List.range 64).all (fun i => bitAt m.linkMask i == 0 || P.links.any (fun e => e.index == i)) &&
  (List.range 64).all (fun b => bitAt m.boundaryMask b == 0 || P.stubs.any (fun s => s.bit == b)) &&
  (List.range P.vertexCount).all (fun v =>
    (P.links.filter (fun e => bitAt m.linkMask e.index == 1 && (e.left == v || e.right == v))).length +
    (P.stubs.filter (fun s => bitAt m.boundaryMask s.bit == 1 && s.vertex == v)).length == 1)

def IsLocalPerfectMatching (P : LocalPole) (m : LocalMatching) : Prop :=
  isLocalPerfectMatchingB P m = true

instance (P : LocalPole) (m : LocalMatching) : Decidable (IsLocalPerfectMatching P m) :=
  inferInstanceAs (Decidable (isLocalPerfectMatchingB P m = true))

def canonicalLinkMask (P : LocalPole) (linkMask : Nat) : Nat :=
  (P.links.filter (fun e => bitAt linkMask e.index == 1)).foldl
    (fun acc e => acc ||| (2 ^ e.index)) 0

def canonicalBoundaryMask (P : LocalPole) (boundaryMask : Nat) : Nat :=
  (P.stubs.filter (fun s => bitAt boundaryMask s.bit == 1)).foldl
    (fun acc s => acc ||| (2 ^ s.bit)) 0

/-- Projects any local matching to its canonical representative supported on P's links and stubs. -/
def CanonicalLocalMatching (P : LocalPole) (m : LocalMatching) : LocalMatching :=
  ⟨canonicalLinkMask P m.linkMask, canonicalBoundaryMask P m.boundaryMask⟩

lemma canonicalLinkMask_bitAt (P : LocalPole) (x k : Nat) :
    bitAt (canonicalLinkMask P x) k = 1 ↔
      ∃ e ∈ P.links, bitAt x e.index = 1 ∧ e.index = k := by
  unfold canonicalLinkMask
  rw [foldl_or_pow_bitAt]
  simp [List.mem_filter, bitAt]
  constructor
  · rintro ⟨e, ⟨he, hb⟩, hk⟩
    exact ⟨e, he, hb, hk⟩
  · rintro ⟨e, he, hb, hk⟩
    exact ⟨e, ⟨he, hb⟩, hk⟩

lemma canonicalBoundaryMask_bitAt (P : LocalPole) (x k : Nat) :
    bitAt (canonicalBoundaryMask P x) k = 1 ↔
      ∃ s ∈ P.stubs, bitAt x s.bit = 1 ∧ s.bit = k := by
  unfold canonicalBoundaryMask
  rw [foldl_or_stub_bitAt]
  simp [List.mem_filter, bitAt]
  constructor
  · rintro ⟨s, ⟨hs, hb⟩, hk⟩
    exact ⟨s, hs, hb, hk⟩
  · rintro ⟨s, hs, hb, hk⟩
    exact ⟨s, ⟨hs, hb⟩, hk⟩

/-- The 6-bit boundary state (left seam, right seam) associated with three local matchings. -/
def LocalBoundaryState (m1 m2 m3 : LocalMatching) : Fin 64 × Fin 64 :=
  let (s, t) := transferState m1.boundaryMask m2.boundaryMask m3.boundaryMask
  (⟨s % 64, Nat.mod_lt _ (by decide)⟩, ⟨t % 64, Nat.mod_lt _ (by decide)⟩)


theorem tPole_matching_sound :
    ∀ m ∈ enumerateLocal tPole, IsLocalPerfectMatching tPole m := by
  decide

theorem bPole_matching_sound :
    ∀ m ∈ enumerateLocal bPole, IsLocalPerfectMatching bPole m := by
  decide

theorem rPole_matching_sound :
    ∀ m ∈ enumerateLocal rPole, IsLocalPerfectMatching rPole m := by
  decide

def WellFormedLocalPole (P : LocalPole) : Prop :=
  (∀ e ∈ P.links, e.left < P.vertexCount ∧ e.right < P.vertexCount ∧ e.left ≠ e.right) ∧
  (∀ s ∈ P.stubs, s.vertex < P.vertexCount) ∧
  P.links.Nodup ∧ P.stubs.Nodup ∧
  (∀ e1 ∈ P.links, ∀ e2 ∈ P.links, e1.index = e2.index → e1 = e2) ∧
  (∀ s1 ∈ P.stubs, ∀ s2 ∈ P.stubs, s1.bit = s2.bit → s1 = s2)

theorem tPole_wellFormed : WellFormedLocalPole tPole := by
  dsimp [WellFormedLocalPole, tPole, aLinks]
  decide

theorem bPole_wellFormed : WellFormedLocalPole bPole := by
  dsimp [WellFormedLocalPole, bPole, aLinks]
  decide

theorem rPole_wellFormed : WellFormedLocalPole rPole := by
  dsimp [WellFormedLocalPole, rPole]
  decide


/-! Completeness of the enumerator: every local perfect matching whose masks use only
the links and stubs of the pole is enumerated. The proof is a structural induction on the
remaining vertices (no search over masks). -/
namespace EnumComplete

/-- Bit `i` of `x` as a `Nat` in `{0, 1}`, as an `if`. -/
lemma bitAt_eq_ite (x i : Nat) : bitAt x i = if x.testBit i then 1 else 0 := by
  by_cases h : x.testBit i
  · rw [ite_eq_left h]
    exact (bitAt_eq_one_iff_testBit x i).2 h
  · rw [ite_eq_right h]
    have hle := bitAt_le_one x i
    have hne : bitAt x i ≠ 1 := fun h1 => h ((bitAt_eq_one_iff_testBit x i).1 h1)
    omega

lemma bitAt_eq_of_testBit_eq {a b : Nat} (i : Nat) (h : a.testBit i = b.testBit i) :
    bitAt a i = bitAt b i := by
  rw [bitAt_eq_ite, bitAt_eq_ite, h]

lemma bitAt_xor_pow_of_ne (x k i : Nat) (h : i ≠ k) :
    bitAt (x ^^^ 2 ^ k) i = bitAt x i := by
  apply bitAt_eq_of_testBit_eq
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  have : decide (k = i) = false := by simp [Ne.symm h]
  rw [this]
  simp

lemma bitAt_xor_pow_self (x k : Nat) (hk : bitAt x k = 1) :
    bitAt (x ^^^ 2 ^ k) k = 0 := by
  have hx : x.testBit k = true := (bitAt_eq_one_iff_testBit x k).1 hk
  rw [bitAt_eq_ite, Nat.testBit_xor, Nat.testBit_two_pow]
  simp [hx]

lemma or_pow_xor_pow (a x k : Nat) (hk : bitAt x k = 1) :
    (a ||| 2 ^ k) ||| (x ^^^ 2 ^ k) = a ||| x := by
  have hx : x.testBit k = true := (bitAt_eq_one_iff_testBit x k).1 hk
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst h
    simp [hx]
  · have h' : decide (k = i) = false := by simp [h]
    rw [h']
    simp

lemma eq_zero_of_no_bits (x : Nat) (h : ∀ i, bitAt x i ≠ 1) : x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := h i
  rw [Nat.zero_testBit]
  cases hb : x.testBit i
  · rfl
  · exact absurd ((bitAt_eq_one_iff_testBit x i).2 hb) hi

lemma eq_of_mem_of_length_one {α : Type*} {L : List α} (h : L.length = 1) {a b : α}
    (ha : a ∈ L) (hb : b ∈ L) : a = b := by
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h
  simp at ha hb
  rw [ha, hb]

lemma mem_eraseNat_iff {u : Nat} {L : List Nat} (hnd : L.Nodup) (w : Nat) :
    w ∈ eraseNat u L ↔ w ∈ L ∧ w ≠ u := by
  induction L with
  | nil => simp [eraseNat]
  | cons y ys ih =>
    have hy : y ∉ ys := (List.nodup_cons.1 hnd).1
    have hys : ys.Nodup := (List.nodup_cons.1 hnd).2
    by_cases hu : u = y
    · simp only [eraseNat, ite_eq_left hu, List.mem_cons]
      constructor
      · intro hw
        refine ⟨Or.inr hw, fun h => ?_⟩
        exact hy (by rw [← hu, ← h]; exact hw)
      · rintro ⟨hw | hw, hne⟩
        · exact absurd (hw.trans hu.symm) hne
        · exact hw
    · simp only [eraseNat, ite_eq_right hu, List.mem_cons]
      rw [ih hys]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨Or.inl h, fun h' => hu (h'.symm.trans h)⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h | h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2⟩

lemma nodup_eraseNat (u : Nat) {L : List Nat} (hnd : L.Nodup) : (eraseNat u L).Nodup := by
  induction L with
  | nil => simp [eraseNat]
  | cons y ys ih =>
    have hy : y ∉ ys := (List.nodup_cons.1 hnd).1
    have hys : ys.Nodup := (List.nodup_cons.1 hnd).2
    by_cases hu : u = y
    · simp only [eraseNat, ite_eq_left hu]
      exact hys
    · simp only [eraseNat, ite_eq_right hu]
      refine List.nodup_cons.2 ⟨?_, ih hys⟩
      intro hmem
      exact hy ((mem_eraseNat_iff hys y).1 hmem).1


/-- Number of selected links and stubs (under masks `x`, `y`) that meet vertex `v`. -/
def coverCount (P : LocalPole) (x y v : Nat) : Nat :=
  (P.links.filter (fun e => bitAt x e.index == 1 && (e.left == v || e.right == v))).length +
    (P.stubs.filter (fun s => bitAt y s.bit == 1 && s.vertex == v)).length

/-- The masks `x` (links) and `y` (stubs) use only elements with ends in `R`, and every
vertex of `R` is met by exactly one selected element. -/
def CoversOn (P : LocalPole) (R : List Nat) (x y : Nat) : Prop :=
  (∀ i, bitAt x i = 1 → ∃ e ∈ P.links, e.index = i ∧ e.left ∈ R ∧ e.right ∈ R) ∧
  (∀ i, bitAt y i = 1 → ∃ s ∈ P.stubs, s.bit = i ∧ s.vertex ∈ R) ∧
  (∀ v ∈ R, coverCount P x y v = 1)

lemma bitAt_xor_pow_bits (x k i : Nat) (hk : bitAt x k = 1) (h : bitAt (x ^^^ 2 ^ k) i = 1) :
    i ≠ k ∧ bitAt x i = 1 := by
  by_cases hik : i = k
  · subst hik
    rw [bitAt_xor_pow_self x i hk] at h
    exact absurd h (by norm_num)
  · exact ⟨hik, by rwa [bitAt_xor_pow_of_ne x k i hik] at h⟩

lemma cover_stub_step (P : LocalPole) (hW : WellFormedLocalPole P) (v : Nat) (rest : List Nat)
    (x y : Nat) (s0 : LocalStub) (hs0 : s0 ∈ P.stubs) (hsv : s0.vertex = v)
    (hy0 : bitAt y s0.bit = 1) (hR : CoversOn P (v :: rest) x y) (hnd : (v :: rest).Nodup)
    (hAz : ∀ f ∈ P.links, bitAt x f.index = 1 → ¬ (f.left = v ∨ f.right = v))
    (hBu : ∀ s ∈ P.stubs, bitAt y s.bit = 1 → s.vertex = v → s = s0) :
    CoversOn P rest x (y ^^^ 2 ^ s0.bit) := by
  obtain ⟨hL, hS, hC⟩ := hR
  have hvrest : v ∉ rest := (List.nodup_cons.1 hnd).1
  have key : ∀ w, w ∈ v :: rest → w ≠ v → w ∈ rest := fun w hw hne =>
    (List.mem_cons.1 hw).resolve_left hne
  have hWs : ∀ s1 ∈ P.stubs, ∀ s2 ∈ P.stubs, s1.bit = s2.bit → s1 = s2 := hW.2.2.2.2.2
  have hbits : ∀ i, bitAt (y ^^^ 2 ^ s0.bit) i = 1 → i ≠ s0.bit ∧ bitAt y i = 1 :=
    fun i hi => bitAt_xor_pow_bits y s0.bit i hy0 hi
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨e, he, hei, hl, hr⟩ := hL i hi
    have hsel : bitAt x e.index = 1 := by rw [hei]; exact hi
    refine ⟨e, he, hei, key _ hl ?_, key _ hr ?_⟩
    · intro h; exact hAz e he hsel (Or.inl h)
    · intro h; exact hAz e he hsel (Or.inr h)
  · intro i hi
    obtain ⟨hne, hyi⟩ := hbits i hi
    obtain ⟨s, hs, hsb, hsv'⟩ := hS i hyi
    have hsy : bitAt y s.bit = 1 := by rw [hsb]; exact hyi
    refine ⟨s, hs, hsb, key _ hsv' ?_⟩
    intro h
    have h0 : s = s0 := hBu s hs hsy h
    exact hne (by rw [← hsb, h0])
  · intro w hw
    have hwv : w ∈ v :: rest := List.mem_cons_of_mem _ hw
    have hwne : w ≠ v := fun h => hvrest (h ▸ hw)
    have hcw := hC w hwv
    unfold coverCount at hcw ⊢
    have hstub : (P.stubs.filter (fun s => bitAt (y ^^^ 2 ^ s0.bit) s.bit == 1 && s.vertex == w)) =
        (P.stubs.filter (fun s => bitAt y s.bit == 1 && s.vertex == w)) := by
      apply List.filter_congr
      intro t ht
      by_cases hvt : t.vertex = w
      · have hbt : t.bit ≠ s0.bit := by
          intro hb
          have h1 : t = s0 := hWs t ht s0 hs0 hb
          subst h1
          exact hwne (by rw [← hvt, hsv])
        rw [bitAt_xor_pow_of_ne y s0.bit t.bit hbt]
      · have hf : (t.vertex == w) = false := by simpa using hvt
        rw [hf]
        simp
    rw [hstub]
    exact hcw

lemma cover_link_step (P : LocalPole) (hW : WellFormedLocalPole P) (v : Nat) (rest : List Nat)
    (x y u : Nat) (e0 : LocalLink) (he0 : e0 ∈ P.links) (hx0 : bitAt x e0.index = 1)
    (hu : (e0.left = v ∧ e0.right = u) ∨ (e0.right = v ∧ e0.left = u))
    (hR : CoversOn P (v :: rest) x y) (hnd : (v :: rest).Nodup)
    (hAu : ∀ f ∈ P.links, bitAt x f.index = 1 → (f.left = v ∨ f.right = v) → f = e0)
    (hBz : ∀ s ∈ P.stubs, bitAt y s.bit = 1 → s.vertex ≠ v) :
    CoversOn P (eraseNat u rest) (x ^^^ 2 ^ e0.index) y := by
  obtain ⟨hL, hS, hC⟩ := hR
  have hvrest : v ∉ rest := (List.nodup_cons.1 hnd).1
  have hrestnd : rest.Nodup := (List.nodup_cons.1 hnd).2
  have key : ∀ w, w ∈ v :: rest → w ≠ v → w ∈ rest := fun w hw hne =>
    (List.mem_cons.1 hw).resolve_left hne
  have hWidx : ∀ e1 ∈ P.links, ∀ e2 ∈ P.links, e1.index = e2.index → e1 = e2 := hW.2.2.2.2.1
  have hne0 : e0.left ≠ e0.right := (hW.1 e0 he0).2.2
  -- both ends of e0 lie in v :: rest
  have hend0 : e0.left ∈ v :: rest ∧ e0.right ∈ v :: rest := by
    obtain ⟨e, he, hei, hl, hr⟩ := hL e0.index hx0
    have : e = e0 := hWidx e he e0 he0 hei
    subst this
    exact ⟨hl, hr⟩
  have hu_mem : u ∈ v :: rest := by
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]; exact hend0.2
    · rw [← h2]; exact hend0.1
  have huv : u ≠ v := by
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]; intro h; exact hne0 (h1.trans h.symm)
    · rw [← h2]; intro h; exact hne0 (h.trans h1.symm)
  have hu_rest : u ∈ rest := key u hu_mem huv
  -- at u: the only selected link is e0, and no stub is selected
  have hLu : (P.links.filter (fun e => bitAt x e.index == 1 && (e.left == u || e.right == u))).length = 1 := by
    have hpos : 0 < (P.links.filter (fun e => bitAt x e.index == 1 && (e.left == u || e.right == u))).length := by
      apply List.length_pos_of_mem
      rw [List.mem_filter]
      refine ⟨he0, ?_⟩
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [hx0, h2]
      · simp [hx0, h2]
    have hc := hC u hu_mem
    unfold coverCount at hc
    omega
  have hAu' : ∀ f ∈ P.links, bitAt x f.index = 1 → (f.left = u ∨ f.right = u) → f = e0 := by
    intro f hf hb hfu
    apply eq_of_mem_of_length_one hLu
    · rw [List.mem_filter]
      exact ⟨hf, by simp [hb, hfu]⟩
    · rw [List.mem_filter]
      refine ⟨he0, ?_⟩
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [hx0, h2]
      · simp [hx0, h2]
  have hBu : ∀ s ∈ P.stubs, bitAt y s.bit = 1 → s.vertex ≠ u := by
    intro s hs hb hsu
    have hc := hC u hu_mem
    unfold coverCount at hc
    have hSA : (P.stubs.filter (fun s => bitAt y s.bit == 1 && s.vertex == u)).length = 0 := by
      omega
    have hmem : s ∈ P.stubs.filter (fun s => bitAt y s.bit == 1 && s.vertex == u) :=
      List.mem_filter.2 ⟨hs, by simp [hb, hsu]⟩
    rw [List.length_eq_zero_iff.1 hSA] at hmem
    cases hmem
  -- every other selected link avoids both v and u
  have hoth : ∀ e ∈ P.links, bitAt x e.index = 1 → e.index ≠ e0.index →
      ¬ (e.left = v ∨ e.right = v) ∧ ¬ (e.left = u ∨ e.right = u) := by
    intro e he hb hne
    refine ⟨fun h => hne ?_, fun h => hne ?_⟩
    · rw [hAu e he hb h]
    · rw [hAu' e he hb h]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hne, hxi⟩ := bitAt_xor_pow_bits x e0.index i hx0 hi
    obtain ⟨e, he, hei, hl, hr⟩ := hL i hxi
    have hneE : e.index ≠ e0.index := by rw [hei]; exact hne
    obtain ⟨hv', hu'⟩ := hoth e he (by rw [hei]; exact hxi) hneE
    refine ⟨e, he, hei, ?_, ?_⟩
    · exact (mem_eraseNat_iff hrestnd _).2
        ⟨key _ hl (fun h => hv' (Or.inl h)), fun h => hu' (Or.inl h)⟩
    · exact (mem_eraseNat_iff hrestnd _).2
        ⟨key _ hr (fun h => hv' (Or.inr h)), fun h => hu' (Or.inr h)⟩
  · intro i hi
    obtain ⟨s, hs, hsb, hsv⟩ := hS i hi
    have hsy : bitAt y s.bit = 1 := by rw [hsb]; exact hi
    exact ⟨s, hs, hsb, (mem_eraseNat_iff hrestnd _).2
      ⟨key _ hsv (hBz s hs hsy), hBu s hs hsy⟩⟩
  · intro w hw
    obtain ⟨hwr, hwu⟩ := (mem_eraseNat_iff hrestnd w).1 hw
    have hwv : w ∈ v :: rest := List.mem_cons_of_mem _ hwr
    have hwne : w ≠ v := fun h => hvrest (h ▸ hwr)
    have hcw := hC w hwv
    unfold coverCount at hcw ⊢
    have hlink : (P.links.filter (fun f => bitAt (x ^^^ 2 ^ e0.index) f.index == 1 &&
        (f.left == w || f.right == w))) =
        (P.links.filter (fun f => bitAt x f.index == 1 && (f.left == w || f.right == w))) := by
      apply List.filter_congr
      intro f hf
      by_cases hfi : f.index = e0.index
      · have hf0 : f = e0 := hWidx f hf e0 he0 hfi
        subst hf0
        have hnt : ¬ (f.left = w ∨ f.right = w) := by
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
        have hnt' : (f.left == w || f.right == w) = false := by
          simpa using hnt
        rw [hnt']
        simp
      · rw [bitAt_xor_pow_of_ne x e0.index f.index hfi]
    rw [hlink]
    exact hcw


lemma enum_nil (P : LocalPole) (fuel lm bm x y : Nat) (hf : 0 < fuel)
    (hC : CoversOn P [] x y) :
    ({ linkMask := lm ||| x, boundaryMask := bm ||| y } : LocalMatching) ∈
      enumerateAux fuel [] P.links P.stubs lm bm := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hx : x = 0 := eq_zero_of_no_bits x (fun i hi => by
    obtain ⟨e, _, _, hl, _⟩ := hC.1 i hi
    simp at hl)
  have hy : y = 0 := eq_zero_of_no_bits y (fun i hi => by
    obtain ⟨s, _, _, hv⟩ := hC.2.1 i hi
    simp at hv)
  subst hx
  subst hy
  simp [enumerateAux]

theorem enum_covers (P : LocalPole) (hW : WellFormedLocalPole P) :
    ∀ (n : Nat) (R : List Nat) (fuel lm bm x y : Nat), R.length ≤ n → R.Nodup →
      R.length < fuel → CoversOn P R x y →
      ({ linkMask := lm ||| x, boundaryMask := bm ||| y } : LocalMatching) ∈
        enumerateAux fuel R P.links P.stubs lm bm := by
  have hWidx : ∀ e1 ∈ P.links, ∀ e2 ∈ P.links, e1.index = e2.index → e1 = e2 := hW.2.2.2.2.1
  intro n
  induction n with
  | zero =>
    intro R fuel lm bm x y hR hnd hf hC
    have hR0 : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hR0
    exact enum_nil P fuel lm bm x y (by simp at hf; omega) hC
  | succ n ih =>
    intro R fuel lm bm x y hR hnd hf hC
    cases R with
    | nil => exact enum_nil P fuel lm bm x y (by simp at hf; omega) hC
    | cons v rest =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
      have hrest_n : rest.length ≤ n := by simp at hR; omega
      have hrest_f : rest.length < f := by simp at hf; omega
      have hvrest : v ∉ rest := (List.nodup_cons.1 hnd).1
      have hrestnd : rest.Nodup := (List.nodup_cons.1 hnd).2
      have key : ∀ w, w ∈ v :: rest → w ≠ v → w ∈ rest := fun w hw hne =>
        (List.mem_cons.1 hw).resolve_left hne
      have hcnt := hC.2.2 v (List.mem_cons_self ..)
      unfold coverCount at hcnt
      set Af := P.links.filter (fun e => bitAt x e.index == 1 && (e.left == v || e.right == v))
        with hAf
      set Bf := P.stubs.filter (fun s => bitAt y s.bit == 1 && s.vertex == v) with hBf
      have hsplit : (Af.length = 1 ∧ Bf.length = 0) ∨ (Af.length = 0 ∧ Bf.length = 1) := by
        omega
      simp only [enumerateAux]
      rcases hsplit with ⟨hA1, hB0⟩ | ⟨hA0, hB1⟩
      · -- the vertex v is met by one link e0 and by no stub
        obtain ⟨e0, he0eq⟩ := List.length_eq_one_iff.1 hA1
        have he0Af : e0 ∈ Af := by rw [he0eq]; simp
        rw [hAf, List.mem_filter] at he0Af
        obtain ⟨he0L, he0p⟩ := he0Af
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at he0p
        have hx0 : bitAt x e0.index = 1 := he0p.1
        have htouch : e0.left = v ∨ e0.right = v := he0p.2
        have hAu : ∀ f ∈ P.links, bitAt x f.index = 1 → (f.left = v ∨ f.right = v) → f = e0 := by
          intro f hf hb ht
          apply eq_of_mem_of_length_one hA1
          · rw [hAf, List.mem_filter]
            exact ⟨hf, by simp [hb, ht]⟩
          · rw [he0eq]; simp
        have hBz : ∀ s ∈ P.stubs, bitAt y s.bit = 1 → s.vertex ≠ v := by
          intro s hs hb hsv
          have hmem : s ∈ Bf := by
            rw [hBf, List.mem_filter]
            exact ⟨hs, by simp [hb, hsv]⟩
          rw [List.length_eq_zero_iff.1 hB0] at hmem
          cases hmem
        have hne0 : e0.left ≠ e0.right := (hW.1 e0 he0L).2.2
        have hu : ∃ u, (e0.left = v ∧ e0.right = u) ∨ (e0.right = v ∧ e0.left = u) := by
          rcases htouch with h | h
          · exact ⟨e0.right, Or.inl ⟨h, rfl⟩⟩
          · exact ⟨e0.left, Or.inr ⟨h, rfl⟩⟩
        obtain ⟨u, hu⟩ := hu
        have hend : e0.left ∈ v :: rest ∧ e0.right ∈ v :: rest := by
          obtain ⟨e, he, hei, hl, hr⟩ := hC.1 e0.index hx0
          have : e = e0 := hWidx e he e0 he0L hei
          subst this
          exact ⟨hl, hr⟩
        have huv : u ≠ v := by
          intro h
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne0 (by rw [h1, h2, h])
          · exact hne0 (by rw [h1, h2, h])
        have hu_rest : u ∈ rest := by
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu' : u ∈ v :: rest := h2 ▸ hend.2
            exact key u hu' huv
          · have hu' : u ∈ v :: rest := h2 ▸ hend.1
            exact key u hu' huv
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨(u, e0.index), ?_, ?_⟩
        · unfold edgeChoices
          rw [List.mem_filterMap]
          refine ⟨e0, he0L, ?_⟩
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2, hu_rest]
          · simp [h1, h2, hu_rest, huv]
        · show _ ∈ enumerateAux f (eraseNat u rest) P.links P.stubs (lm ||| 2 ^ e0.index) bm
          have hCov' := cover_link_step P hW v rest x y u e0 he0L hx0 hu hC hnd hAu hBz
          have hlen : (eraseNat u rest).length ≤ n := by
            have := eraseNat_length_le u rest
            omega
          have hlenf : (eraseNat u rest).length < f := by
            have := eraseNat_length_le u rest
            omega
          have := ih (eraseNat u rest) f (lm ||| 2 ^ e0.index) bm (x ^^^ 2 ^ e0.index) y hlen
            (nodup_eraseNat u hrestnd) hlenf hCov'
          rw [or_pow_xor_pow lm x e0.index hx0] at this
          exact this
      · -- the vertex v is met by one stub s0 and by no link
        obtain ⟨s0, hs0eq⟩ := List.length_eq_one_iff.1 hB1
        have hs0Bf : s0 ∈ Bf := by rw [hs0eq]; simp
        have hs0Bf' := hs0Bf
        rw [hBf, List.mem_filter] at hs0Bf'
        obtain ⟨hs0st, hs0p⟩ := hs0Bf'
        obtain ⟨hy0, hsv⟩ : bitAt y s0.bit = 1 ∧ s0.vertex = v := by simpa using hs0p
        have hAz : ∀ f ∈ P.links, bitAt x f.index = 1 → ¬ (f.left = v ∨ f.right = v) := by
          intro f hf hb ht
          have hmem : f ∈ Af := by
            rw [hAf, List.mem_filter]
            exact ⟨hf, by simp [hb, ht]⟩
          rw [List.length_eq_zero_iff.1 hA0] at hmem
          cases hmem
        have hBu : ∀ s ∈ P.stubs, bitAt y s.bit = 1 → s.vertex = v → s = s0 := by
          intro s hs hb hsv'
          apply eq_of_mem_of_length_one hB1
          · rw [hBf, List.mem_filter]
            exact ⟨hs, by simp [hb, hsv']⟩
          · exact hs0Bf
        apply List.mem_append_left
        rw [List.mem_flatMap]
        refine ⟨s0.bit, ?_, ?_⟩
        · unfold stubChoices
          rw [List.mem_map]
          exact ⟨s0, List.mem_filter.2 ⟨hs0st, by simp [hsv]⟩, rfl⟩
        · show _ ∈ enumerateAux f rest P.links P.stubs lm (bm ||| 2 ^ s0.bit)
          have hCov' := cover_stub_step P hW v rest x y s0 hs0st hsv hy0 hC hnd hAz hBu
          have := ih rest f lm (bm ||| 2 ^ s0.bit) x (y ^^^ 2 ^ s0.bit) hrest_n hrestnd hrest_f hCov'
          rw [or_pow_xor_pow bm y s0.bit hy0] at this
          exact this

/-- A local perfect matching of a well-formed pole that uses only pole links and stubs
is one of the enumerated local matchings. -/
theorem enumerateLocal_complete (P : LocalPole) (hW : WellFormedLocalPole P) (m : LocalMatching)
    (hm : IsLocalPerfectMatching P m)
    (hcanL : ∀ i, bitAt m.linkMask i = 1 → ∃ e ∈ P.links, e.index = i)
    (hcanB : ∀ i, bitAt m.boundaryMask i = 1 → ∃ s ∈ P.stubs, s.bit = i) :
    m ∈ enumerateLocal P := by
  have hm' := hm
  unfold IsLocalPerfectMatching isLocalPerfectMatchingB at hm'
  simp only [Bool.and_eq_true, List.all_eq_true] at hm'
  have hC3 := hm'.2
  have hcov : CoversOn P (List.range P.vertexCount) m.linkMask m.boundaryMask := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨e, he, hei⟩ := hcanL i hi
      have hl := hW.1 e he
      exact ⟨e, he, hei, List.mem_range.2 hl.1, List.mem_range.2 hl.2.1⟩
    · intro i hi
      obtain ⟨s, hs, hsi⟩ := hcanB i hi
      exact ⟨s, hs, hsi, List.mem_range.2 (hW.2.1 s hs)⟩
    · intro v hv
      have := hC3 v hv
      simpa [coverCount] using this
  have key := enum_covers P hW P.vertexCount (List.range P.vertexCount) (P.vertexCount + 1)
    0 0 m.linkMask m.boundaryMask (by simp) List.nodup_range (by simp) hcov
  unfold enumerateLocal
  rw [Nat.zero_or, Nat.zero_or] at key
  exact key

end EnumComplete

/-- Proposition-level semantics of a local perfect matching on pole P. -/
def LocalMatchingSemantics (P : LocalPole) (m : LocalMatching) : Prop :=
  (∀ i < 64, bitAt m.linkMask i = 1 → ∃ e ∈ P.links, e.index = i) ∧
  (∀ b < 64, bitAt m.boundaryMask b = 1 → ∃ s ∈ P.stubs, s.bit = b) ∧
  (∀ v < P.vertexCount,
    (P.links.filter (fun e => bitAt m.linkMask e.index = 1 ∧ (e.left = v ∨ e.right = v))).length +
    (P.stubs.filter (fun s => bitAt m.boundaryMask s.bit = 1 ∧ s.vertex = v)).length = 1)

lemma bool_link_cond (b1 : Nat) (b2 b3 : Nat) (v : Nat) :
    (b1 == 1 && (b2 == v || b3 == v)) = decide (b1 = 1 ∧ (b2 = v ∨ b3 = v)) := by
  by_cases h1 : b1 = 1 <;> by_cases h2 : b2 = v <;> by_cases h3 : b3 = v <;> simp [h1, h2, h3]

lemma bool_stub_cond (b1 : Nat) (b2 : Nat) (v : Nat) :
    (b1 == 1 && b2 == v) = decide (b1 = 1 ∧ b2 = v) := by
  by_cases h1 : b1 = 1 <;> by_cases h2 : b2 = v <;> simp [h1, h2]

theorem isLocalPerfectMatching_iff_semantics (P : LocalPole) (m : LocalMatching) :
    IsLocalPerfectMatching P m ↔ LocalMatchingSemantics P m := by
  dsimp [IsLocalPerfectMatching, isLocalPerfectMatchingB, LocalMatchingSemantics]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi hbit
      have hi_all := h1 i hi
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hi_all
      rcases hi_all with h0 | ⟨e, he, he_idx⟩
      · rw [hbit] at h0; contradiction
      · exact ⟨e, he, he_idx⟩
    · intro b hb hbit
      have hb_all := h2 b hb
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hb_all
      rcases hb_all with h0 | ⟨s, hs, hs_bit⟩
      · rw [hbit] at h0; contradiction
      · exact ⟨s, hs, hs_bit⟩
    · intro v hv
      have hv_all := beq_iff_eq.mp (h3 v hv)
      have hfilter_links : (P.links.filter (fun e => bitAt m.linkMask e.index == 1 && (e.left == v || e.right == v))) =
          (P.links.filter (fun e => decide (bitAt m.linkMask e.index = 1 ∧ (e.left = v ∨ e.right = v)))) := by
        apply List.filter_congr
        intro e _
        exact bool_link_cond (bitAt m.linkMask e.index) e.left e.right v
      have hfilter_stubs : (P.stubs.filter (fun s => bitAt m.boundaryMask s.bit == 1 && s.vertex == v)) =
          (P.stubs.filter (fun s => decide (bitAt m.boundaryMask s.bit = 1 ∧ s.vertex = v))) := by
        apply List.filter_congr
        intro s _
        exact bool_stub_cond (bitAt m.boundaryMask s.bit) s.vertex v
      rw [hfilter_links, hfilter_stubs] at hv_all
      exact hv_all
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
      by_cases hbit : bitAt m.linkMask i = 0
      · left; exact hbit
      · right
        have h1_bit : bitAt m.linkMask i = 1 := by
          have hb := bitAt_le_one m.linkMask i
          omega
        obtain ⟨e, he, he_idx⟩ := h1 i hi h1_bit
        exact ⟨e, he, he_idx⟩
    · intro b hb
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
      by_cases hbit : bitAt m.boundaryMask b = 0
      · left; exact hbit
      · right
        have h1_bit : bitAt m.boundaryMask b = 1 := by
          have hb := bitAt_le_one m.boundaryMask b
          omega
        obtain ⟨s, hs, hs_bit⟩ := h2 b hb h1_bit
        exact ⟨s, hs, hs_bit⟩
    · intro v hv
      apply beq_iff_eq.mpr
      have hfilter_links : (P.links.filter (fun e => bitAt m.linkMask e.index == 1 && (e.left == v || e.right == v))) =
          (P.links.filter (fun e => decide (bitAt m.linkMask e.index = 1 ∧ (e.left = v ∨ e.right = v)))) := by
        apply List.filter_congr
        intro e _
        exact bool_link_cond (bitAt m.linkMask e.index) e.left e.right v
      have hfilter_stubs : (P.stubs.filter (fun s => bitAt m.boundaryMask s.bit == 1 && s.vertex == v)) =
          (P.stubs.filter (fun s => decide (bitAt m.boundaryMask s.bit = 1 ∧ s.vertex = v))) := by
        apply List.filter_congr
        intro s _
        exact bool_stub_cond (bitAt m.boundaryMask s.bit) s.vertex v
      rw [hfilter_links, hfilter_stubs]
      exact h3 v hv

theorem canonicalLocalMatching_semantics (P : LocalPole)
    (hP : WellFormedLocalPole P) (m : LocalMatching)
    (hm : LocalMatchingSemantics P m) :
    LocalMatchingSemantics P (CanonicalLocalMatching P m) := by
  rcases hP with ⟨hvertices, hstubs, hlinks_nodup, hstubs_nodup, hlink_index, hstub_bit⟩
  rcases hm with ⟨hm_link, hm_stub, hm_vertex⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hbit
    change bitAt (canonicalLinkMask P m.linkMask) i = 1 at hbit
    obtain ⟨e, he, _, heq⟩ := (canonicalLinkMask_bitAt P m.linkMask i).1 hbit
    exact ⟨e, he, heq⟩
  · intro b hb hbit
    change bitAt (canonicalBoundaryMask P m.boundaryMask) b = 1 at hbit
    obtain ⟨s, hs, _, hsq⟩ := (canonicalBoundaryMask_bitAt P m.boundaryMask b).1 hbit
    exact ⟨s, hs, hsq⟩
  · intro v hv
    have hlinks :
        P.links.filter (fun e =>
          bitAt (canonicalLinkMask P m.linkMask) e.index = 1 ∧
            (e.left = v ∨ e.right = v)) =
        P.links.filter (fun e =>
          bitAt m.linkMask e.index = 1 ∧ (e.left = v ∨ e.right = v)) := by
      apply List.filter_congr
      intro e he
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨hc, hinc⟩
        obtain ⟨e', he', hs, hidx⟩ :=
          (canonicalLinkMask_bitAt P m.linkMask e.index).1 hc
        have heq : e' = e := hlink_index e' he' e he hidx
        subst e'
        exact ⟨hs, hinc⟩
      · rintro ⟨hs, hinc⟩
        exact ⟨(canonicalLinkMask_bitAt P m.linkMask e.index).2
          ⟨e, he, hs, rfl⟩, hinc⟩
    have hstubs_eq :
        P.stubs.filter (fun s =>
          bitAt (canonicalBoundaryMask P m.boundaryMask) s.bit = 1 ∧
            s.vertex = v) =
        P.stubs.filter (fun s =>
          bitAt m.boundaryMask s.bit = 1 ∧ s.vertex = v) := by
      apply List.filter_congr
      intro s hs
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨hc, hinc⟩
        obtain ⟨s', hs', hb, hbit⟩ :=
          (canonicalBoundaryMask_bitAt P m.boundaryMask s.bit).1 hc
        have hseq : s' = s := hstub_bit s' hs' s hs hbit
        subst s'
        exact ⟨hb, hinc⟩
      · rintro ⟨hb, hinc⟩
        exact ⟨(canonicalBoundaryMask_bitAt P m.boundaryMask s.bit).2
          ⟨s, hs, hb, rfl⟩, hinc⟩
    have hcanonical :
        (P.links.filter (fun e =>
          decide (bitAt (canonicalLinkMask P m.linkMask) e.index = 1 ∧
            (e.left = v ∨ e.right = v)))).length +
        (P.stubs.filter (fun s =>
          decide (bitAt (canonicalBoundaryMask P m.boundaryMask) s.bit = 1 ∧
            s.vertex = v))).length = 1 := by
      rw [hlinks, hstubs_eq]
      exact hm_vertex v hv
    dsimp only [CanonicalLocalMatching]
    exact hcanonical

theorem canonicalLocalMatching_isLocalPerfectMatching (P : LocalPole)
    (hP : WellFormedLocalPole P) (m : LocalMatching)
    (hm : IsLocalPerfectMatching P m) :
    IsLocalPerfectMatching P (CanonicalLocalMatching P m) :=
  (isLocalPerfectMatching_iff_semantics P (CanonicalLocalMatching P m)).2
    (canonicalLocalMatching_semantics P hP m
      ((isLocalPerfectMatching_iff_semantics P m).1 hm))

theorem canonicalLocalMatching_bits (P : LocalPole) (m : LocalMatching) :
    (∀ i, bitAt (CanonicalLocalMatching P m).linkMask i = 1 → ∃ e ∈ P.links, e.index = i) ∧
      (∀ i, bitAt (CanonicalLocalMatching P m).boundaryMask i = 1 → ∃ s ∈ P.stubs, s.bit = i) := by
  constructor
  · intro i hi
    obtain ⟨e, he, _, hk⟩ := (canonicalLinkMask_bitAt P m.linkMask i).1 hi
    exact ⟨e, he, hk⟩
  · intro i hi
    obtain ⟨s, hs, _, hk⟩ := (canonicalBoundaryMask_bitAt P m.boundaryMask i).1 hi
    exact ⟨s, hs, hk⟩

theorem tPole_matching_complete_canonical (m : LocalMatching)
    (hm : IsLocalPerfectMatching tPole m) :
    CanonicalLocalMatching tPole m ∈ enumerateLocal tPole :=
  EnumComplete.enumerateLocal_complete tPole tPole_wellFormed (CanonicalLocalMatching tPole m)
    (canonicalLocalMatching_isLocalPerfectMatching tPole tPole_wellFormed m hm)
    (canonicalLocalMatching_bits tPole m).1 (canonicalLocalMatching_bits tPole m).2

theorem bPole_matching_complete_canonical (m : LocalMatching)
    (hm : IsLocalPerfectMatching bPole m) :
    CanonicalLocalMatching bPole m ∈ enumerateLocal bPole :=
  EnumComplete.enumerateLocal_complete bPole bPole_wellFormed (CanonicalLocalMatching bPole m)
    (canonicalLocalMatching_isLocalPerfectMatching bPole bPole_wellFormed m hm)
    (canonicalLocalMatching_bits bPole m).1 (canonicalLocalMatching_bits bPole m).2

theorem rPole_matching_complete_canonical (m : LocalMatching)
    (hm : IsLocalPerfectMatching rPole m) :
    CanonicalLocalMatching rPole m ∈ enumerateLocal rPole :=
  EnumComplete.enumerateLocal_complete rPole rPole_wellFormed (CanonicalLocalMatching rPole m)
    (canonicalLocalMatching_isLocalPerfectMatching rPole rPole_wellFormed m hm)
    (canonicalLocalMatching_bits rPole m).1 (canonicalLocalMatching_bits rPole m).2

inductive ChargedLocalEdge
  | link (i : Nat)
  | rightRail (r : Fin 2)
  deriving DecidableEq

def localMatchingChargedEdges (P : LocalPole) (m : LocalMatching) : Finset ChargedLocalEdge :=
  ((P.links.filter (fun e => bitAt m.linkMask e.index == 1)).map
    (fun e => ChargedLocalEdge.link e.index)).toFinset ∪
  (if bitAt m.boundaryMask 2 == 1 then {ChargedLocalEdge.rightRail 0} else ∅) ∪
  (if bitAt m.boundaryMask 3 == 1 then {ChargedLocalEdge.rightRail 1} else ∅)

def localCoverageFinset (P : LocalPole) (m1 m2 m3 : LocalMatching) : ℕ :=
  (localMatchingChargedEdges P m1 ∪ localMatchingChargedEdges P m2 ∪ localMatchingChargedEdges P m3).card

def checkCoverageReflect (P : LocalPole) : Bool :=
  let ms := enumerateLocal P
  (triples ms).all fun ⟨m1, m2, m3⟩ =>
    localCoverage m1 m2 m3 == localCoverageFinset P m1 m2 m3

set_option maxHeartbeats 400000 in
theorem tPole_coverage_reflect : checkCoverageReflect tPole = true := by decide +kernel
set_option maxHeartbeats 400000 in
theorem bPole_coverage_reflect : checkCoverageReflect bPole = true := by decide +kernel
set_option maxHeartbeats 400000 in
theorem rPole_coverage_reflect : checkCoverageReflect rPole = true := by decide +kernel

theorem localCoverage_eq_finset_of_check (P : LocalPole)
    (hcheck : checkCoverageReflect P = true)
    (m1 m2 m3 : LocalMatching)
    (h1 : m1 ∈ enumerateLocal P) (h2 : m2 ∈ enumerateLocal P)
    (h3 : m3 ∈ enumerateLocal P) :
    localCoverage m1 m2 m3 = localCoverageFinset P m1 m2 m3 := by
  dsimp [checkCoverageReflect] at hcheck
  rw [List.all_eq_true] at hcheck
  have hmem : (m1, m2, m3) ∈ triples (enumerateLocal P) := by
    simp [triples, h1, h2, h3]
  have h := hcheck (m1, m2, m3) hmem
  exact beq_iff_eq.mp h

theorem tPole_coverage_reflection (m1 m2 m3 : LocalMatching)
    (h1 : m1 ∈ enumerateLocal tPole) (h2 : m2 ∈ enumerateLocal tPole)
    (h3 : m3 ∈ enumerateLocal tPole) :
    localCoverage m1 m2 m3 = localCoverageFinset tPole m1 m2 m3 :=
  localCoverage_eq_finset_of_check tPole tPole_coverage_reflect m1 m2 m3 h1 h2 h3

theorem bPole_coverage_reflection (m1 m2 m3 : LocalMatching)
    (h1 : m1 ∈ enumerateLocal bPole) (h2 : m2 ∈ enumerateLocal bPole)
    (h3 : m3 ∈ enumerateLocal bPole) :
    localCoverage m1 m2 m3 = localCoverageFinset bPole m1 m2 m3 :=
  localCoverage_eq_finset_of_check bPole bPole_coverage_reflect m1 m2 m3 h1 h2 h3

theorem rPole_coverage_reflection (m1 m2 m3 : LocalMatching)
    (h1 : m1 ∈ enumerateLocal rPole) (h2 : m2 ∈ enumerateLocal rPole)
    (h3 : m3 ∈ enumerateLocal rPole) :
    localCoverage m1 m2 m3 = localCoverageFinset rPole m1 m2 m3 :=
  localCoverage_eq_finset_of_check rPole rPole_coverage_reflect m1 m2 m3 h1 h2 h3

def transferState_bound_check (d1 d2 d3 : Nat) : Bool :=
  let (s, t) := transferState d1 d2 d3
  s < 64 && t < 64

theorem transferState_bound_check_all :
    (List.range 16).all (fun d1 =>
      (List.range 16).all (fun d2 =>
        (List.range 16).all (fun d3 =>
          transferState_bound_check d1 d2 d3))) = true := by
  decide

lemma bitAt_mod_16 (d k : Nat) (hk : k < 4) : bitAt d k = bitAt (d % 16) k := by
  dsimp [bitAt]
  interval_cases k
  · omega
  · omega
  · omega
  · omega

theorem transferState_bound (d1 d2 d3 : Nat) :
    let (s, t) := transferState d1 d2 d3
    s < 64 ∧ t < 64 := by
  have heq : transferState d1 d2 d3 = transferState (d1 % 16) (d2 % 16) (d3 % 16) := by
    dsimp [transferState, fieldMask]
    rw [bitAt_mod_16 d1 0 (by decide), bitAt_mod_16 d2 0 (by decide), bitAt_mod_16 d3 0 (by decide),
        bitAt_mod_16 d1 1 (by decide), bitAt_mod_16 d2 1 (by decide), bitAt_mod_16 d3 1 (by decide),
        bitAt_mod_16 d1 2 (by decide), bitAt_mod_16 d2 2 (by decide), bitAt_mod_16 d3 2 (by decide),
        bitAt_mod_16 d1 3 (by decide), bitAt_mod_16 d2 3 (by decide), bitAt_mod_16 d3 3 (by decide)]
  have hall := transferState_bound_check_all
  simp only [List.all_eq_true, List.mem_range] at hall
  have h := hall (d1 % 16) (Nat.mod_lt _ (by decide)) (d2 % 16) (Nat.mod_lt _ (by decide)) (d3 % 16) (Nat.mod_lt _ (by decide))
  dsimp [transferState_bound_check] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [heq]
  exact h

theorem transferState_eq_localBoundaryState (m1 m2 m3 : LocalMatching) :
    let (s, t) := transferState m1.boundaryMask m2.boundaryMask m3.boundaryMask
    (LocalBoundaryState m1 m2 m3).1.val = s ∧
    (LocalBoundaryState m1 m2 m3).2.val = t := by
  dsimp [LocalBoundaryState]
  have hb := transferState_bound m1.boundaryMask m2.boundaryMask m3.boundaryMask
  dsimp at hb
  simp [Nat.mod_eq_of_lt hb.1, Nat.mod_eq_of_lt hb.2]

/-! ### Packed domination of the transfer tables

The stored tables `d_TB`, `d_RR` (`TransferTBRR.lean`) are read through their
Nat-packed copies `tbrrPackDTB`, `tbrrPackDRR` (`TBRRPackedData.lean`), which
are linked to the stored arrays by kernel checks. The enumerated column triples
are bounded by the packed maxima `tbrrPackT`, `tbrrPackB`, `tbrrPackR`, again by
kernel checks over the triples themselves. The domination of the max-plus
products by the stored tables is a kernel check over the 64 x 64 x 64 index
range. The argument needs only these upper bounds, not equality of the tables. -/

/-- Slot `k` (5 bits wide) of a Nat-packed table. -/
def tbrrSlot (P k : Nat) : Nat := P / 2 ^ (5 * k) % 2 ^ 5

/-- Decoding of a packed `d_TB`/`d_RR` slot: `0` is `none`, `d + 1` is `some d`. -/
def tbrrDecode (d : Nat) : Option Int :=
  if d = 0 then none else some ((d - 1 : Nat) : Int)

theorem d_TB_packed : ∀ s t : Fin 64,
    tbrrDecode (tbrrSlot tbrrPackDTB (64 * s.val + t.val)) = d_TB s t := by
  decide +kernel

theorem d_RR_packed : ∀ s t : Fin 64,
    tbrrDecode (tbrrSlot tbrrPackDRR (64 * s.val + t.val)) = d_RR s t := by
  decide +kernel

/-- Packed check: every enumerated column triple of `P` has coverage below its packed
entry at its boundary state (entries are `coverage + 1`). -/
def tbrrTripleCheck (P : LocalPole) (tab : Nat) : Bool :=
  (triples (enumerateLocal P)).all fun p =>
    let st := transferState p.1.boundaryMask p.2.1.boundaryMask p.2.2.boundaryMask
    decide (localCoverage p.1 p.2.1 p.2.2 + 1 ≤ tbrrSlot tab (64 * st.1 + st.2))

theorem tbrrTripleCheck_T : tbrrTripleCheck tPole tbrrPackT = true := by decide +kernel
theorem tbrrTripleCheck_B : tbrrTripleCheck bPole tbrrPackB = true := by decide +kernel
theorem tbrrTripleCheck_R : tbrrTripleCheck rPole tbrrPackR = true := by decide +kernel

/-- `tbrrAllBelow n p` is the conjunction of `p k` over `k < n`. -/
def tbrrAllBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => tbrrAllBelow k p && p k

lemma tbrrAllBelow_spec {n : Nat} {p : Nat → Bool} (h : tbrrAllBelow n p = true) {k : Nat}
    (hk : k < n) : p k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [tbrrAllBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | h'
    · exact ih h.1 h'
    · subst h'
      exact h.2

/-- Domination of the packed max-plus product `tabP ⊗ tabQ` by the packed table `tabD`
at the state `(s, t)` through the middle state `m`. -/
def tbrrDominates (tabP tabQ tabD s m t : Nat) : Bool :=
  let a := tbrrSlot tabP (64 * s + m)
  let b := tbrrSlot tabQ (64 * m + t)
  a == 0 || b == 0 || decide (a + b ≤ tbrrSlot tabD (64 * s + t) + 1)

theorem tbrr_dominates_TB : tbrrAllBelow 64 (fun s => tbrrAllBelow 64 (fun m =>
    tbrrAllBelow 64 (fun t => tbrrDominates tbrrPackT tbrrPackB tbrrPackDTB s m t))) = true := by
  decide +kernel

theorem tbrr_dominates_RR : tbrrAllBelow 64 (fun s => tbrrAllBelow 64 (fun m =>
    tbrrAllBelow 64 (fun t => tbrrDominates tbrrPackR tbrrPackR tbrrPackDRR s m t))) = true := by
  decide +kernel

lemma tbrr_dominates_spec (tabP tabQ tabD : Nat) (h : tbrrAllBelow 64 (fun s =>
    tbrrAllBelow 64 (fun m => tbrrAllBelow 64 (fun t => tbrrDominates tabP tabQ tabD s m t))) = true)
    (s m t : Nat) (hs : s < 64) (hm : m < 64) (ht : t < 64) :
    tbrrDominates tabP tabQ tabD s m t = true :=
  tbrrAllBelow_spec (tbrrAllBelow_spec (tbrrAllBelow_spec h hs) hm) ht

lemma LocalBoundaryState_vals (m1 m2 m3 : LocalMatching) :
    (LocalBoundaryState m1 m2 m3).1.val = (transferState m1.boundaryMask m2.boundaryMask m3.boundaryMask).1 ∧
      (LocalBoundaryState m1 m2 m3).2.val = (transferState m1.boundaryMask m2.boundaryMask m3.boundaryMask).2 := by
  have h := transferState_eq_localBoundaryState m1 m2 m3
  dsimp only at h
  exact ⟨h.1, h.2⟩

/-- A column triple of `P` with boundary state `(s, t)` is below its packed entry. -/
lemma tbrr_triple_bound (P : LocalPole) (tab : Nat) (hc : tbrrTripleCheck P tab = true)
    (t1 t2 t3 : LocalMatching) (h1 : t1 ∈ enumerateLocal P) (h2 : t2 ∈ enumerateLocal P)
    (h3 : t3 ∈ enumerateLocal P) :
    localCoverage t1 t2 t3 + 1 ≤ tbrrSlot tab
      (64 * (transferState t1.boundaryMask t2.boundaryMask t3.boundaryMask).1 +
        (transferState t1.boundaryMask t2.boundaryMask t3.boundaryMask).2) := by
  have hmem : (t1, t2, t3) ∈ triples (enumerateLocal P) := by
    simp [triples, h1, h2, h3]
  have h := List.all_eq_true.1 hc (t1, t2, t3) hmem
  simpa using h

/-- Two compatible enumerated column triples are bounded by the stored table entry. -/
lemma packed_pair_bound (P Q : LocalPole) (tabP tabQ tabD : Nat)
    (dtab : Fin 64 → Fin 64 → Option Int)
    (hD : ∀ s t : Fin 64, tbrrDecode (tbrrSlot tabD (64 * s.val + t.val)) = dtab s t)
    (hdom : tbrrAllBelow 64 (fun s => tbrrAllBelow 64 (fun m =>
      tbrrAllBelow 64 (fun t => tbrrDominates tabP tabQ tabD s m t))) = true)
    (hP : tbrrTripleCheck P tabP = true) (hQ : tbrrTripleCheck Q tabQ = true)
    (t1 t2 t3 b1 b2 b3 : LocalMatching)
    (ht1 : t1 ∈ enumerateLocal P) (ht2 : t2 ∈ enumerateLocal P) (ht3 : t3 ∈ enumerateLocal P)
    (hb1 : b1 ∈ enumerateLocal Q) (hb2 : b2 ∈ enumerateLocal Q) (hb3 : b3 ∈ enumerateLocal Q)
    (hseam : (LocalBoundaryState t1 t2 t3).2 = (LocalBoundaryState b1 b2 b3).1) :
    ∃ z : Int, dtab (LocalBoundaryState t1 t2 t3).1 (LocalBoundaryState b1 b2 b3).2 = some z ∧
      (localCoverage t1 t2 t3 + localCoverage b1 b2 b3 : Nat) ≤ z := by
  have hT := tbrr_triple_bound P tabP hP t1 t2 t3 ht1 ht2 ht3
  have hB := tbrr_triple_bound Q tabQ hQ b1 b2 b3 hb1 hb2 hb3
  have hvT := LocalBoundaryState_vals t1 t2 t3
  have hvB := LocalBoundaryState_vals b1 b2 b3
  have hmid : (transferState t1.boundaryMask t2.boundaryMask t3.boundaryMask).2 =
      (transferState b1.boundaryMask b2.boundaryMask b3.boundaryMask).1 := by
    have := congrArg Fin.val hseam
    rw [hvT.2, hvB.1] at this
    exact this
  have hbnd := transferState_bound t1.boundaryMask t2.boundaryMask t3.boundaryMask
  have hbndB := transferState_bound b1.boundaryMask b2.boundaryMask b3.boundaryMask
  dsimp only at hbnd hbndB
  set s := (transferState t1.boundaryMask t2.boundaryMask t3.boundaryMask).1 with hs_def
  set m := (transferState t1.boundaryMask t2.boundaryMask t3.boundaryMask).2 with hm_def
  set t := (transferState b1.boundaryMask b2.boundaryMask b3.boundaryMask).2 with ht_def
  rw [← hmid] at hB
  have hdomst := tbrr_dominates_spec tabP tabQ tabD hdom s m t hbnd.1 hbnd.2 hbndB.2
  unfold tbrrDominates at hdomst
  have hle : tbrrSlot tabP (64 * s + m) + tbrrSlot tabQ (64 * m + t) ≤
      tbrrSlot tabD (64 * s + t) + 1 := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdomst
    rcases hdomst with (h | h) | h
    · omega
    · omega
    · exact h
  have hd : tbrrSlot tabD (64 * s + t) ≠ 0 := by omega
  have hdec := hD ⟨s, hbnd.1⟩ ⟨t, hbndB.2⟩
  have e1 : (LocalBoundaryState t1 t2 t3).1 = ⟨s, hbnd.1⟩ := Fin.ext (hvT.1)
  have e2 : (LocalBoundaryState b1 b2 b3).2 = ⟨t, hbndB.2⟩ := Fin.ext (hvB.2)
  refine ⟨((tbrrSlot tabD (64 * s + t) - 1 : Nat) : Int), ?_, ?_⟩
  · rw [e1, e2, ← hdec]
    simp only [tbrrDecode, ite_eq_right hd]
  · omega

/-- Any compatible enumerated `T,B` pair is bounded by its certified `D_TB`
entry. -/
theorem d_TB_bounds_enumerated_pair
    (t1 t2 t3 b1 b2 b3 : LocalMatching)
    (ht1 : t1 ∈ enumerateLocal tPole) (ht2 : t2 ∈ enumerateLocal tPole)
    (ht3 : t3 ∈ enumerateLocal tPole) (hb1 : b1 ∈ enumerateLocal bPole)
    (hb2 : b2 ∈ enumerateLocal bPole) (hb3 : b3 ∈ enumerateLocal bPole)
    (hseam : (LocalBoundaryState t1 t2 t3).2 =
      (LocalBoundaryState b1 b2 b3).1) :
    ∃ z : Int,
      d_TB (LocalBoundaryState t1 t2 t3).1
          (LocalBoundaryState b1 b2 b3).2 = some z ∧
      (localCoverage t1 t2 t3 + localCoverage b1 b2 b3 : Nat) ≤ z :=
  packed_pair_bound tPole bPole tbrrPackT tbrrPackB tbrrPackDTB d_TB d_TB_packed
    tbrr_dominates_TB tbrrTripleCheck_T tbrrTripleCheck_B
    t1 t2 t3 b1 b2 b3 ht1 ht2 ht3 hb1 hb2 hb3 hseam

/-- Any compatible enumerated `R,R` pair is bounded by its certified `D_RR`
entry. -/
theorem d_RR_bounds_enumerated_pair
    (r1 r2 r3 q1 q2 q3 : LocalMatching)
    (hr1 : r1 ∈ enumerateLocal rPole) (hr2 : r2 ∈ enumerateLocal rPole)
    (hr3 : r3 ∈ enumerateLocal rPole) (hq1 : q1 ∈ enumerateLocal rPole)
    (hq2 : q2 ∈ enumerateLocal rPole) (hq3 : q3 ∈ enumerateLocal rPole)
    (hseam : (LocalBoundaryState r1 r2 r3).2 =
      (LocalBoundaryState q1 q2 q3).1) :
    ∃ z : Int,
      d_RR (LocalBoundaryState r1 r2 r3).1
          (LocalBoundaryState q1 q2 q3).2 = some z ∧
      (localCoverage r1 r2 r3 + localCoverage q1 q2 q3 : Nat) ≤ z :=
  packed_pair_bound rPole rPole tbrrPackR tbrrPackR tbrrPackDRR d_RR d_RR_packed
    tbrr_dominates_RR tbrrTripleCheck_R tbrrTripleCheck_R
    r1 r2 r3 q1 q2 q3 hr1 hr2 hr3 hq1 hq2 hq3 hseam

end SnarkBounds
