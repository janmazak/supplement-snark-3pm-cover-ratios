module

public import SnarkBounds.AdmissibleFourPoleClosure
public import SnarkBounds.CC4NPoleFacts
public import SnarkBounds.CC4SevenQPole
public import Cubic.Matching.External.Edmonds

@[expose] public section


/-!
# Cyclic-connectivity-4 construction with letters `Q` and `N` (interval `[7/8,1)`)

This module corresponds to the Section "Cyclic Connectivity 4" of
the extended-results manuscript (labels `cor:c4endpoint`, `lem:cc4-admissible`,
`lem:cc4-structure`, `thm:cc4-transfer`, `thm:cc4-interval`), which replaces the
superseded `[82/93,1)` construction (`cc4DilutionData`, `CC4Dilution.lean`).

Poles:
* `Q = (2,9; 20,30)`: the order-32 graph `g_best` (graph6 `_CGG??AG...`, see
  `replay/cc4/G32.g6`) with the edges `{2,9}` and `{20,30}` deleted.
* `N = (4,5; 2,6)`: the Petersen graph minus the adjacent vertices `0,1`,
  relabelled increasingly to `Fin 8`.  This is exactly the neutral pole
  `cc4NPole` of the superseded construction, so `N` is not re-proved here.

The reduced data is `(E,D;N) = (48,6;12)`, scale `1`.

The local potential tables of `cert_QN_L29.json` are not used here: the potential
inequalities are proved by the kernel-checked triple bounds `qTriple_bound` and
`nTriple_bound` (`CC4SevenQTripleAll.lean`, `CC4SevenNTriple.lean`).

This file holds the pole-independent part: the letters, the circular words and their
counts, and the transfer computation `cc4Seven_transfer_core`, which takes the four
obligations `CC4SevenOpen*` as hypotheses.  Each obligation is proved in a module
above this one (see its docstring in section 5).  The unconditional paper theorems are
in `CC4SevenAssembly.lean`.  No `sorry` occurs in this file.
-/

namespace SnarkBounds

open SimpleGraph Finset

/-- The neutral four-pole `N = (4,5; 2,6)` (Petersen minus `{0,1}`), in the
relabelling `2..9 -> 0..7` used by `cc4NPole`; its connectors become
`(2,3; 0,4)`. -/
abbrev cc4SevenNPole : FourPole := cc4NPole

/-- The two letters of the cyclic-connectivity-4 words. -/
inductive CC4SevenLetter
  | Q
  | N
  deriving DecidableEq, Repr

instance : Fintype CC4SevenLetter where
  elems := {.Q, .N}
  complete := by
    intro x
    cases x <;> simp

def cc4SevenPole : CC4SevenLetter → FourPole
  | .Q => cc4SevenQPole
  | .N => cc4SevenNPole

/-- Reduced data `(E,D;N) = (48,6;12)`, scale `1`. -/
def cc4SevenDilutionData : NeutralDilutionData :=
  { activeSize := 48
    activeDefect := 6
    neutralSize := 12
    scale := 1
    activeDefect_pos := by decide
    activeDefect_lt_size := by decide
    neutralSize_pos := by decide
    scale_pos := by decide }

@[simp] theorem cc4Seven_dilutionActiveCount (p q : Nat) :
    dilutionActiveCount cc4SevenDilutionData p q = 12 * (q - p) := by
  rfl

@[simp] theorem cc4Seven_dilutionNeutralCount (p q : Nat) :
    dilutionNeutralCount cc4SevenDilutionData p q = 48 * p - 42 * q := by
  rfl

/-! ## 1. Finite data of the poles -/
theorem cc4SevenN_terminals_nonadjacent :
    ∀ x ∈ cc4NPole.terminals, ∀ y ∈ cc4NPole.terminals,
      x ≠ y → ¬ cc4NPole.graph.Adj x y := by
  decide +kernel

/-! ## 3. Admissibility -/

/-- Open obligation `CC4SevenOpen.qCutAdmissible`, discharged as
`cc4SevenOpenQCutAdmissible_proved` (`CC4SevenQCutAdmissible.lean`).

`Q = (2,9;20,30)` is cut-admissible in the sense of `CutAdmissibleFourPole`:
connected, girth at least five, bridgeless, the 2-cut and 3-cut conditions.
Cut-admissibility of `N` is `cc4NPole_cutAdmissible`. -/
def CC4SevenOpenQCutAdmissible : Prop :=
  CutAdmissibleFourPole cc4SevenQPole

/-- Terminal-nonadjacency together with `CC4SevenOpenQCutAdmissible` gives the
stronger predicate `AdmissibleFourPole` needed by the closure lemma. -/
theorem cc4SevenLetter_admissible (hQ : CC4SevenOpenQCutAdmissible)
    (L : CC4SevenLetter) : AdmissibleFourPole (cc4SevenPole L) := by
  cases L
  · exact ⟨hQ, cc4SevenQ_terminals_nonadjacent⟩
  · exact ⟨cc4NPole_cutAdmissible, cc4SevenN_terminals_nonadjacent⟩

/-! ## 4. Words, vertex counts and closure -/

/-- Number of `Q` letters of a word. -/
def cc4SevenQCount {n : Nat} (W : Fin n → CC4SevenLetter) : Nat :=
  (Finset.univ.filter fun i => W i = .Q).card

/-- Number of `N` letters of a word. -/
def cc4SevenNCount {n : Nat} (W : Fin n → CC4SevenLetter) : Nat :=
  (Finset.univ.filter fun i => W i = .N).card

theorem cc4SevenWordVertex_card_sum {n : Nat} (W : Fin n → CC4SevenLetter) :
    Fintype.card (FourPoleWordVertex cc4SevenPole W) =
      ∑ i : Fin n, (if W i = .Q then 32 else 8) := by
  rw [Fintype.card_congr (Equiv.psigmaEquivSigma _), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  generalize W i = L
  cases L <;> rfl

/-- Order of the circular composition: `|V| = 32 a + 8 b`. -/
theorem cc4SevenWordVertex_card {n : Nat} (W : Fin n → CC4SevenLetter) :
    Fintype.card (FourPoleWordVertex cc4SevenPole W) =
      32 * cc4SevenQCount W + 8 * cc4SevenNCount W := by
  rw [cc4SevenWordVertex_card_sum, Finset.sum_ite]
  have hneg : (Finset.univ.filter fun i => ¬ W i = .Q) =
      Finset.univ.filter fun i => W i = .N := by
    apply Finset.filter_congr
    intro i _
    cases W i <;> simp
  rw [hneg, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  unfold cc4SevenQCount cc4SevenNCount
  ring

/-- Cubicity, girth at least five and cyclic connectivity at least four of the
circular composition of any word of length at least two, from the generic
closure lemma and the admissibility of both letters. -/
theorem cc4Seven_closure (hQ : CC4SevenOpenQCutAdmissible)
    {n : Nat} [NeZero n] (hn : 2 ≤ n) (W : Fin n → CC4SevenLetter) :
    IsCubic (fourPoleCircularGraph cc4SevenPole W) ∧
      5 ≤ (fourPoleCircularGraph cc4SevenPole W).girth ∧
      SimpleGraph.CyclicallyAtLeast (fourPoleCircularGraph cc4SevenPole W) 4 := by
  have hadm : ∀ i, AdmissibleFourPole (cc4SevenPole (W i)) :=
    fun i => cc4SevenLetter_admissible hQ (W i)
  obtain ⟨_, hc, hg, hcc⟩ := fourPole_admissibleClosure_proved cc4SevenPole W hn hadm
  exact ⟨hc, hg, hcc⟩

/-- Edge count of the circular composition: `|E| = 48 a + 12 b`. -/
theorem cc4Seven_edgeCard (hQ : CC4SevenOpenQCutAdmissible)
    {n : Nat} [NeZero n] (hn : 2 ≤ n) (W : Fin n → CC4SevenLetter) :
    (fourPoleCircularGraph cc4SevenPole W).edgeFinset.card =
      48 * cc4SevenQCount W + 12 * cc4SevenNCount W := by
  have hc := (cc4Seven_closure hQ hn W).1
  have h2 := cubic_edge_count _ hc
  have hv := cc4SevenWordVertex_card W
  omega

/-! ## 5. Obligations of the global transfer

Each obligation is stated for every circular word over `{Q,N}` of length at
least two.  The theorems below take them as hypotheses; each obligation is
discharged in a module above this file (see its docstring). -/

/-- Obligation `CC4SevenOpen.uncoveredLower`: every triple of perfect
matchings of `G(W)` leaves at least `6a` edges uncovered (`d_3(G(W)) >= 6a`).

Discharged as `SnarkBounds.CC4SevenCharge.cc4Seven_uncoveredLower_proved`
(`CC4SevenChargeGlobal.lean`): per-position charging of the blocks of `W`, and the
potential certificate with the kernel-checked triple bounds `qTriple_bound` and
`nTriple_bound`. -/
def CC4SevenOpenUncoveredLower : Prop :=
  ∀ (n : Nat) [NeZero n], 2 ≤ n → ∀ W : Fin n → CC4SevenLetter,
    ∀ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W),
      6 * cc4SevenQCount W ≤ uncovered3Card (fourPoleCircularGraph cc4SevenPole W) M1 M2 M3

/-- Obligation `CC4SevenOpen.attained`: for every word of length at least
two there are three perfect matchings covering exactly `42a + 12b` edges.

Discharged as `cc4SevenOpenAttained_proved` (`CC4SevenAttain.lean`): the local
optimal triples at boundary state `9` for `Q` and `N` glue along the seams. -/
def CC4SevenOpenAttained : Prop :=
  ∀ (n : Nat) [NeZero n], 2 ≤ n → ∀ W : Fin n → CC4SevenLetter,
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W),
      covered3Card (fourPoleCircularGraph cc4SevenPole W) M1 M2 M3 =
        42 * cc4SevenQCount W + 12 * cc4SevenNCount W

/-- Obligation `CC4SevenOpen.exactFour`: for every word of length at
least two, the circular composition is cyclically exactly four-connected and
has girth exactly five.

Discharged as `cc4SevenOpenExactFour_proved` (`CC4SevenExactFour.lean`), paper
`lem:cc4-structure`. -/
def CC4SevenOpenExactFour : Prop :=
  ∀ (n : Nat) [NeZero n], 2 ≤ n → ∀ W : Fin n → CC4SevenLetter,
    SimpleGraph.CyclicallyExactly (fourPoleCircularGraph cc4SevenPole W) 4 ∧
      (fourPoleCircularGraph cc4SevenPole W).girth = 5

/-- Core transfer computation (`thm:cc4-transfer`) from the obligations: `|E| = 48a+12b`,
`d_3 = 6a`, `m_3 = (42a+12b)/(48a+12b)`.  Used with all obligations discharged in
`CC4SevenAssembly.lean`. -/
theorem cc4Seven_transfer_core (hQ : CC4SevenOpenQCutAdmissible)
    (hLower : CC4SevenOpenUncoveredLower) (hAttain : CC4SevenOpenAttained)
    {n : Nat} [NeZero n] (hn : 2 ≤ n) (W : Fin n → CC4SevenLetter) :
    (fourPoleCircularGraph cc4SevenPole W).edgeFinset.card =
        48 * cc4SevenQCount W + 12 * cc4SevenNCount W ∧
      ColouringDefectEq (fourPoleCircularGraph cc4SevenPole W) (6 * cc4SevenQCount W) ∧
      CoverageRatioEq (fourPoleCircularGraph cc4SevenPole W)
        (42 * cc4SevenQCount W + 12 * cc4SevenNCount W)
        (48 * cc4SevenQCount W + 12 * cc4SevenNCount W) := by
  have hE := cc4Seven_edgeCard hQ hn W
  have hmax : MaxCoveredThreeEq (fourPoleCircularGraph cc4SevenPole W)
      (42 * cc4SevenQCount W + 12 * cc4SevenNCount W) := by
    obtain ⟨M1, M2, M3, hatt⟩ := hAttain n hn W
    have : Nonempty (Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph cc4SevenPole W)) := ⟨M1⟩
    refine ⟨M1, Nat.le_antisymm ?_ ?_⟩
    · apply maxCovered_three_le_of_all
      intro A B C
      have hd := covered3Card_le_edge_card_sub_of_uncovered3Card_ge
        (fourPoleCircularGraph cc4SevenPole W) A B C (6 * cc4SevenQCount W)
        (hLower n hn W A B C)
      unfold covered3Card at hd
      omega
    · apply maxCovered_three_ge_of_witness _ _ M1 M2 M3
      unfold covered3Card at hatt
      omega
  refine ⟨hE, ?_, ?_⟩
  · unfold ColouringDefectEq
    rw [hE]
    have harith : 48 * cc4SevenQCount W + 12 * cc4SevenNCount W - 6 * cc4SevenQCount W =
        42 * cc4SevenQCount W + 12 * cc4SevenNCount W := by omega
    rw [harith]
    exact hmax
  · obtain ⟨M0, hM0⟩ := hmax
    refine ⟨M0, ?_⟩
    rw [hM0, hE]
    ring

/-! ## 6. The rational family -/

/-- Letters of the family word `Q^(t x) N^(t y)`. -/
def cc4SevenWordLength (x y t : Nat) : Nat := t * x + t * y

def cc4SevenWord (x y t : Nat) : Fin (cc4SevenWordLength x y t) → CC4SevenLetter :=
  fun i => if i.val < t * x then .Q else .N

abbrev CC4SevenFamilyVertex (x y t : Nat) :=
  FourPoleWordVertex cc4SevenPole (cc4SevenWord x y t)

/-- The circular composition `G(Q^(t x) N^(t y))`. -/
def cc4SevenFamilyGraph (x y t : Nat) : SimpleGraph (CC4SevenFamilyVertex x y t) :=
  if h : 0 < cc4SevenWordLength x y t then
    letI : NeZero (cc4SevenWordLength x y t) := ⟨Nat.ne_of_gt h⟩
    fourPoleCircularGraph cc4SevenPole (cc4SevenWord x y t)
  else ⊥

instance cc4SevenFamilyGraphDecidableAdj (x y t : Nat) :
    DecidableRel (cc4SevenFamilyGraph x y t).Adj := by
  unfold cc4SevenFamilyGraph
  split
  · infer_instance
  · infer_instance

theorem cc4SevenFamilyGraph_eq (x y t : Nat) (h : 0 < cc4SevenWordLength x y t) :
    haveI : NeZero (cc4SevenWordLength x y t) := ⟨Nat.ne_of_gt h⟩
    cc4SevenFamilyGraph x y t = fourPoleCircularGraph cc4SevenPole (cc4SevenWord x y t) := by
  unfold cc4SevenFamilyGraph
  rw [dite_eq_left h]

theorem cc4SevenWord_sum_split (x y t : Nat) (f : Nat → Nat) :
    ∑ i : Fin (cc4SevenWordLength x y t), f i.val =
      ∑ k ∈ Finset.range (t * x), f k + ∑ k ∈ Finset.range (t * y), f (t * x + k) := by
  unfold cc4SevenWordLength
  rw [Fin.sum_univ_eq_sum_range (fun k => f k), Finset.sum_range_add]

theorem cc4SevenQCount_word (x y t : Nat) :
    cc4SevenQCount (cc4SevenWord x y t) = t * x := by
  unfold cc4SevenQCount
  rw [Finset.card_filter]
  have h1 : ∑ k ∈ Finset.range (t * x), (if k < t * x then 1 else 0) = t * x := by
    rw [Finset.sum_congr rfl (fun k hk => ite_eq_left (Finset.mem_range.1 hk))]
    simp
  have h2 : ∑ k ∈ Finset.range (t * y), (if t * x + k < t * x then 1 else 0) = 0 := by
    rw [Finset.sum_congr rfl (fun k _ => ite_eq_right (by omega))]
    simp
  calc ∑ i : Fin (cc4SevenWordLength x y t), (if cc4SevenWord x y t i = .Q then 1 else 0)
      = ∑ i : Fin (cc4SevenWordLength x y t), (if i.val < t * x then 1 else 0) :=
        Finset.sum_congr rfl (fun i _ => by simp [cc4SevenWord])
    _ = ∑ k ∈ Finset.range (t * x), (if k < t * x then 1 else 0) +
          ∑ k ∈ Finset.range (t * y), (if t * x + k < t * x then 1 else 0) :=
        cc4SevenWord_sum_split x y t (fun k => if k < t * x then 1 else 0)
    _ = t * x := by rw [h1, h2]; simp

theorem cc4SevenNCount_word (x y t : Nat) :
    cc4SevenNCount (cc4SevenWord x y t) = t * y := by
  unfold cc4SevenNCount
  rw [Finset.card_filter]
  have h1 : ∑ k ∈ Finset.range (t * x), (if k < t * x then 0 else 1) = 0 := by
    rw [Finset.sum_congr rfl (fun k hk => ite_eq_left (Finset.mem_range.1 hk))]
    simp
  have h2 : ∑ k ∈ Finset.range (t * y), (if t * x + k < t * x then 0 else 1) = t * y := by
    rw [Finset.sum_congr rfl (fun k _ => ite_eq_right (by omega))]
    simp
  calc ∑ i : Fin (cc4SevenWordLength x y t), (if cc4SevenWord x y t i = .N then 1 else 0)
      = ∑ i : Fin (cc4SevenWordLength x y t), (if i.val < t * x then 0 else 1) :=
        Finset.sum_congr rfl (fun i _ => by
          by_cases h : i.val < t * x <;> simp [cc4SevenWord, h])
    _ = ∑ k ∈ Finset.range (t * x), (if k < t * x then 0 else 1) +
          ∑ k ∈ Finset.range (t * y), (if t * x + k < t * x then 0 else 1) :=
        cc4SevenWord_sum_split x y t (fun k => if k < t * x then 0 else 1)
    _ = t * y := by rw [h1, h2]; simp

theorem cc4SevenFamily_vertex_card (x y t : Nat) :
    Fintype.card (CC4SevenFamilyVertex x y t) = t * (32 * x + 8 * y) := by
  rw [cc4SevenWordVertex_card, cc4SevenQCount_word, cc4SevenNCount_word]
  ring

/-- Rescaling a ratio: `m_3` of `(c p, c q)` equal to `(p, q)` for `c > 0`. -/
theorem coverageRatioEq_of_scaled {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p q c : Nat) (hc : 0 < c)
    (h : CoverageRatioEq G (c * p) (c * q)) : CoverageRatioEq G p q := by
  obtain ⟨M0, hM0⟩ := h
  have : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := ⟨M0⟩
  refine ⟨M0, Nat.eq_of_mul_eq_mul_left hc ?_⟩
  calc c * (q * maxCovered G 3) = (c * q) * maxCovered G 3 := by ring
    _ = (c * p) * G.edgeFinset.card := hM0
    _ = c * (p * G.edgeFinset.card) := by ring

end SnarkBounds
