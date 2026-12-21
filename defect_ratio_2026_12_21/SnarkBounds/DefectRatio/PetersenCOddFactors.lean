module

public import Cubic.Petersen.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Petersen C-odd factor inequality (CC6 structural proof)

Formalizes the finite Petersen C-odd factor inequality from
`coveringBy3PM/defect_ratio/astra_work/FINITE_ARGUMENTS.md` ("The Petersen
factor inequality and projection to the base"):

On `Cubic.Petersen.graph` (`Fin 10`), let `C` be the 6-cycle
`1, 2, 3, 8, 5, 0` (oriented in this order). A `C`-odd factor is a subset of
edges in which every vertex has odd degree and every vertex outside `C` has
degree `1`.

For any three `C`-odd factors `F₁, F₂, F₃`, the number of edges among
`4-9, 6-9, 7-9` in none of them, plus the sum over `u ∈ C` of
`max(|k_u - 1|, [u not proper])`, is at least `3`.

Uses the local `Cubic.Petersen.graph` and `Cubic.Petersen.petersenEdges`.
-/

namespace SnarkBounds.DefectRatio

open Finset Cubic.Petersen

/-- The six vertices of the distinguished cycle `C = (1, 2, 3, 8, 5, 0)`. -/
def cycleVerts : List (Fin 10) := [1, 2, 3, 8, 5, 0]

/-- Indices in `petersenEdges` of the entering cycle edge, third edge, and
leaving cycle edge at each position `j : Fin 6` along `C`. -/
def cycleIncIndices : Fin 6 → Fin 15 × Fin 15 × Fin 15
  | 0 => (0, 6, 1)    -- vertex 1: s(0,1), s(1,6), s(1,2)
  | 1 => (1, 7, 2)    -- vertex 2: s(1,2), s(2,7), s(2,3)
  | 2 => (2, 3, 8)    -- vertex 3: s(2,3), s(3,4), s(3,8)
  | 3 => (8, 13, 14)  -- vertex 8: s(3,8), s(6,8), s(8,5)
  | 4 => (14, 10, 5)  -- vertex 5: s(8,5), s(5,7), s(0,5)
  | 5 => (5, 4, 0)    -- vertex 0: s(0,5), s(4,0), s(0,1)

/-- The edge of `petersenEdges` at index `i : Fin 15`. -/
def petEdge (i : Fin 15) : Sym2 (Fin 10) :=
  petersenEdges.get (Fin.cast (by decide : petersenEdges.length = 15).symm i)

/-- The three star edges at vertex `9`: `4-9`, `7-9`, `9-6`. -/
def farStarEdges : Finset (Sym2 (Fin 10)) := {petEdge 9, petEdge 11, petEdge 12}

theorem petEdge_mem_graph (i : Fin 15) : petEdge i ∈ Cubic.Petersen.graph.edgeFinset := by
  fin_cases i <;> decide

theorem petEdge_injective : Function.Injective petEdge := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [petEdge, petersenEdges]

theorem petEdge_surjective : ∀ e ∈ Cubic.Petersen.graph.edgeFinset, ∃ i : Fin 15, petEdge i = e := by
  intro e he
  have hmem : e ∈ petersenEdges := by
    rw [SimpleGraph.mem_edgeFinset, Cubic.Petersen.graph, SimpleGraph.edgeSet_fromEdgeSet] at he
    exact List.mem_toFinset.mp he.1
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨k, by simpa [petersenEdges] using hk⟩, by simpa [petEdge] using hkeq⟩

/-- A `C`-odd factor of `Cubic.Petersen.graph`: every vertex has odd degree in
`F`, and every vertex off `C` has degree `1` in `F`. -/
def IsCOddFactor (F : Finset (Sym2 (Fin 10))) : Prop :=
  F ⊆ Cubic.Petersen.graph.edgeFinset ∧
  (∀ v : Fin 10, Odd (F.filter (fun e => v ∈ e)).card) ∧
  (∀ v : Fin 10, v ∉ cycleVerts → (F.filter (fun e => v ∈ e)).card = 1)

/-- Incidence edge indices in `petersenEdges` for each vertex `v : Fin 10`. -/
def petVertexInc : Fin 10 → Fin 3 → Fin 15
  | 0, 0 => 0  | 0, 1 => 4  | 0, 2 => 5
  | 1, 0 => 0  | 1, 1 => 1  | 1, 2 => 6
  | 2, 0 => 1  | 2, 1 => 2  | 2, 2 => 7
  | 3, 0 => 2  | 3, 1 => 3  | 3, 2 => 8
  | 4, 0 => 3  | 4, 1 => 4  | 4, 2 => 9
  | 5, 0 => 5  | 5, 1 => 10 | 5, 2 => 14
  | 6, 0 => 6  | 6, 1 => 12 | 6, 2 => 13
  | 7, 0 => 7  | 7, 1 => 10 | 7, 2 => 11
  | 8, 0 => 8  | 8, 1 => 13 | 8, 2 => 14
  | 9, 0 => 9  | 9, 1 => 11 | 9, 2 => 12

private theorem petVertexInc_spec (v : Fin 10) (i : Fin 15) :
    v ∈ petEdge i ↔ i = petVertexInc v 0 ∨ i = petVertexInc v 1 ∨ i = petVertexInc v 2 := by
  fin_cases v <;> fin_cases i <;> decide

private theorem petVertexInc_distinct (v : Fin 10) :
    petVertexInc v 0 ≠ petVertexInc v 1 ∧
    petVertexInc v 0 ≠ petVertexInc v 2 ∧
    petVertexInc v 1 ≠ petVertexInc v 2 := by
  fin_cases v <;> decide

private def natMask (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => natMask p m ||| (if p m then 2 ^ m else 0)

private theorem testBit_natMask (p : Nat → Bool) (m j : Nat) :
    (natMask p m).testBit j = (decide (j < m) && p j) := by
  induction m with
  | zero => simp [natMask]
  | succ m ih =>
    unfold natMask
    rw [Nat.testBit_or, ih]
    rcases Nat.lt_trichotomy j m with h | rfl | h
    · have h1 : j < m + 1 := by omega
      have h2 : j ≠ m := by omega
      by_cases hp : p m <;> simp [hp, h, h1, h2.symm]
    · by_cases hp : p j <;> simp [hp]
    · have h1 : ¬ j < m + 1 := by omega
      have h2 : j ≠ m := by omega
      have h3 : ¬ j < m := by omega
      by_cases hp : p m <;> simp [hp, h1, h3, h2.symm]

private theorem natMask_lt (p : Nat → Bool) (m : Nat) : natMask p m < 2 ^ m := by
  induction m with
  | zero => simp [natMask]
  | succ m ih =>
    unfold natMask
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · by_cases hp : p m
      · simp only [hp, ite_true]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      · simp only [hp]
        exact Nat.two_pow_pos _

private def maskOfFinset (F : Finset (Sym2 (Fin 10))) : Nat := by
  classical
  exact natMask (fun i => if h : i < 15 then decide (petEdge ⟨i, h⟩ ∈ F) else false) 15

private theorem maskOfFinset_lt (F : Finset (Sym2 (Fin 10))) : maskOfFinset F < 2 ^ 15 :=
  natMask_lt _ 15

private theorem testBit_maskOfFinset (F : Finset (Sym2 (Fin 10))) (i : Fin 15) :
    (maskOfFinset F).testBit i.val = decide (petEdge i ∈ F) := by
  unfold maskOfFinset
  rw [testBit_natMask]
  simp [i.isLt]

private theorem card_filter_inc_eq (F : Finset (Sym2 (Fin 10)))
    (hF : F ⊆ Cubic.Petersen.graph.edgeFinset) (v : Fin 10) :
    (F.filter (fun e => v ∈ e)).card =
      (if (maskOfFinset F).testBit (petVertexInc v 0).val then 1 else 0) +
      (if (maskOfFinset F).testBit (petVertexInc v 1).val then 1 else 0) +
      (if (maskOfFinset F).testBit (petVertexInc v 2).val then 1 else 0) := by
  classical
  let t := petVertexInc v
  let idxOfEdge : ∀ e ∈ F.filter (fun e => v ∈ e), Fin 15 := fun e he =>
    Classical.choose (petEdge_surjective e (hF (Finset.mem_filter.mp he).1))
  have hbij : (F.filter (fun e => v ∈ e)).card =
      (({t 0, t 1, t 2} : Finset (Fin 15)).filter (fun i => petEdge i ∈ F)).card := by
    apply Finset.card_bij (fun e he => idxOfEdge e he)
    · intro e he
      have heF := (Finset.mem_filter.mp he).1
      have hve := (Finset.mem_filter.mp he).2
      have hspec : petEdge (idxOfEdge e he) = e :=
        Classical.choose_spec (petEdge_surjective e (hF heF))
      rw [← hspec] at heF hve
      have hinc := (petVertexInc_spec v _).mp hve
      refine Finset.mem_filter.mpr ⟨?_, heF⟩
      rcases hinc with h | h | h <;> simp [t, h]
    · intro e₁ he₁ e₂ he₂ heq
      have h1 : petEdge (idxOfEdge e₁ he₁) = e₁ :=
        Classical.choose_spec (petEdge_surjective e₁ (hF (Finset.mem_filter.mp he₁).1))
      have h2 : petEdge (idxOfEdge e₂ he₂) = e₂ :=
        Classical.choose_spec (petEdge_surjective e₂ (hF (Finset.mem_filter.mp he₂).1))
      rw [← h1, ← h2, heq]
    · intro i hi
      obtain ⟨hi_mem, hiF⟩ := Finset.mem_filter.mp hi
      have hinc : v ∈ petEdge i := by
        rw [petVertexInc_spec]
        simpa [t] using hi_mem
      refine ⟨petEdge i, Finset.mem_filter.mpr ⟨hiF, hinc⟩, ?_⟩
      apply petEdge_injective
      exact Classical.choose_spec (petEdge_surjective (petEdge i) (petEdge_mem_graph i))
  rw [hbij]
  obtain ⟨h01, h02, h12⟩ := petVertexInc_distinct v
  have h0 : (maskOfFinset F).testBit (t 0).val = decide (petEdge (t 0) ∈ F) :=
    testBit_maskOfFinset F (t 0)
  have h1 : (maskOfFinset F).testBit (t 1).val = decide (petEdge (t 1) ∈ F) :=
    testBit_maskOfFinset F (t 1)
  have h2 : (maskOfFinset F).testBit (t 2).val = decide (petEdge (t 2) ∈ F) :=
    testBit_maskOfFinset F (t 2)
  rw [h0, h1, h2]
  by_cases b0 : petEdge (t 0) ∈ F <;>
    by_cases b1 : petEdge (t 1) ∈ F <;>
    by_cases b2 : petEdge (t 2) ∈ F <;>
    simp [t, b0, b1, b2, h01, h02, h12, Finset.filter_insert, Finset.filter_singleton]

def maskDegAt (m : Nat) (v : Fin 10) : Nat :=
  let t := petVertexInc v
  (if m.testBit (t 0).val then 1 else 0) +
  (if m.testBit (t 1).val then 1 else 0) +
  (if m.testBit (t 2).val then 1 else 0)

/-- Level-by-level check for `C`-odd factor constraints up to bit `k`. -/
def vertexOKAt (k : Nat) (m : Nat) (v : Fin 10) : Bool :=
  let t := petVertexInc v
  let maxIdx := max (t 0).val (max (t 1).val (t 2).val)
  let d := maskDegAt m v
  let offCycle := !(decide (v ∈ cycleVerts))
  (!offCycle || decide (d ≤ 1)) &&
  (decide (k < maxIdx) || ((d % 2 == 1) && (!offCycle || d == 1)))

def cOddStepOK (k : Nat) (m : Nat) : Bool :=
  (List.finRange 10).all (vertexOKAt k m)

def cOddStep (k : Nat) (S : List Nat) : List Nat :=
  S.flatMap (fun w => [w, w ||| 2 ^ k].filter (cOddStepOK k))

def cOddSearch : Nat → List Nat → List Nat
  | 0, S => S
  | n + 1, S => cOddSearch n (cOddStep (14 - n) S)

def cOddFactorMasks : List Nat := cOddSearch 15 [0]

theorem cOddFactorMasks_length : cOddFactorMasks.length = 24 := by
  decide +kernel

private theorem and_succ_split (x k : Nat) :
    x &&& (2 ^ (k + 1) - 1) = (x &&& (2 ^ k - 1)) ||| (x &&& 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases h1 : i < k
  · simp [h1, show i < k + 1 by omega, show k ≠ i by omega]
  · by_cases h2 : i = k
    · subst h2; simp
    · simp [h1, show ¬ i < k + 1 by omega, show k ≠ i by omega]

private theorem maskDegAt_restrict_le (x k : Nat) (v : Fin 10) :
    maskDegAt (x &&& (2 ^ k - 1)) v ≤ maskDegAt x v := by
  unfold maskDegAt
  have hle (i : Fin 15) :
      (if (x &&& (2 ^ k - 1)).testBit i.val then 1 else 0) ≤
      (if x.testBit i.val then 1 else 0) := by
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    cases hx : x.testBit i.val <;> cases hk : decide (i.val < k) <;> simp
  exact Nat.add_le_add (Nat.add_le_add (hle _) (hle _)) (hle _)

private theorem maskDegAt_restrict_eq (x k : Nat) (v : Fin 10)
    (hlt : (petVertexInc v 0).val < k ∧ (petVertexInc v 1).val < k ∧ (petVertexInc v 2).val < k) :
    maskDegAt (x &&& (2 ^ k - 1)) v = maskDegAt x v := by
  dsimp only [maskDegAt]
  have h0 : ((x &&& (2 ^ k - 1)).testBit (petVertexInc v 0).val) = x.testBit (petVertexInc v 0).val := by
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hlt.1, Bool.and_true]
  have h1 : ((x &&& (2 ^ k - 1)).testBit (petVertexInc v 1).val) = x.testBit (petVertexInc v 1).val := by
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hlt.2.1, Bool.and_true]
  have h2 : ((x &&& (2 ^ k - 1)).testBit (petVertexInc v 2).val) = x.testBit (petVertexInc v 2).val := by
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hlt.2.2, Bool.and_true]
  simp only [h0, h1, h2]

private theorem cOddStep_mem (x k : Nat) (S : List Nat)
    (hS : x &&& (2 ^ k - 1) ∈ S)
    (hvalid : ∀ v : Fin 10, maskDegAt x v % 2 = 1 ∧ (v ∈ cycleVerts ∨ maskDegAt x v = 1)) :
    x &&& (2 ^ (k + 1) - 1) ∈ cOddStep k S := by
  unfold cOddStep
  refine List.mem_flatMap.mpr ⟨x &&& (2 ^ k - 1), hS, List.mem_filter.mpr ⟨?_, ?_⟩⟩
  · by_cases hb : x.testBit k
    · have hbit : x &&& 2 ^ k = 2 ^ k := Nat.eq_of_testBit_eq fun i => by
        rw [Nat.testBit_and, Nat.testBit_two_pow]
        by_cases hi : k = i
        · subst hi; simp [hb]
        · simp [hi]
      rw [and_succ_split, hbit]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · have hbit : x &&& 2 ^ k = 0 := Nat.eq_of_testBit_eq fun i => by
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hi : k = i
        · subst hi; simp [hb]
        · simp [hi]
      rw [and_succ_split, hbit, Nat.or_zero]
      exact List.mem_cons_self
  · rw [cOddStepOK, List.all_eq_true]
    intro v _
    obtain ⟨hodd, hcyc⟩ := hvalid v
    have hle := maskDegAt_restrict_le x (k + 1) v
    unfold vertexOKAt
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · by_cases hv : v ∈ cycleVerts
      · simp [hv]
      · have h1 := hcyc.resolve_left hv
        have hle1 : maskDegAt (x % 2 ^ (k + 1)) v ≤ 1 := by
          rw [← Nat.and_two_pow_sub_one_eq_mod]
          omega
        simp [hv, hle1]
    · by_cases hmax : k < max (petVertexInc v 0).val
          (max (petVertexInc v 1).val (petVertexInc v 2).val)
      · simp [hmax]
      · have hlt : (petVertexInc v 0).val < k + 1 ∧
            (petVertexInc v 1).val < k + 1 ∧ (petVertexInc v 2).val < k + 1 := by omega
        have heq := maskDegAt_restrict_eq x (k + 1) v hlt
        rw [heq, hodd]
        by_cases hv : v ∈ cycleVerts
        · simp [hv]
        · have h1 := hcyc.resolve_left hv
          simp [hv, h1]

private theorem cOddSearch_mem (x : Nat) (hx : x < 2 ^ 15)
    (hvalid : ∀ v : Fin 10, maskDegAt x v % 2 = 1 ∧ (v ∈ cycleVerts ∨ maskDegAt x v = 1)) :
    x ∈ cOddFactorMasks := by
  have hstep : ∀ n S, n ≤ 15 → x &&& (2 ^ (15 - n) - 1) ∈ S → x ∈ cOddSearch n S := by
    intro n
    induction n with
    | zero =>
      intro S _ hS
      rw [Nat.sub_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx] at hS
      exact hS
    | succ n ih =>
      intro S hn hS
      have hk : 15 - (n + 1) + 1 = 15 - n := by omega
      have h14 : 14 - n = 15 - (n + 1) := by omega
      unfold cOddSearch
      rw [h14]
      apply ih _ (by omega)
      rw [← hk]
      exact cOddStep_mem x (15 - (n + 1)) S hS hvalid
  exact hstep 15 [0] (le_rfl) (by simp)

private theorem maskOfFinset_mem_cOddFactorMasks {F : Finset (Sym2 (Fin 10))}
    (hF : IsCOddFactor F) : maskOfFinset F ∈ cOddFactorMasks := by
  apply cOddSearch_mem (maskOfFinset F) (maskOfFinset_lt F)
  intro v
  have hdeg := card_filter_inc_eq F hF.1 v
  change (F.filter (fun e => v ∈ e)).card = maskDegAt (maskOfFinset F) v at hdeg
  refine ⟨?_, ?_⟩
  · rw [← hdeg]
    exact Nat.odd_iff.mp (hF.2.1 v)
  · by_cases hv : v ∈ cycleVerts
    · exact Or.inl hv
    · exact Or.inr (by rw [← hdeg]; exact hF.2.2 v hv)

/-- Number of `F₁, F₂, F₃` containing `e`. -/
def edgeMult (F₁ F₂ F₃ : Finset (Sym2 (Fin 10))) (e : Sym2 (Fin 10)) : Nat :=
  (if e ∈ F₁ then 1 else 0) + (if e ∈ F₂ then 1 else 0) + (if e ∈ F₃ then 1 else 0)

/-- The local cost at position `j : Fin 6` along `C`, for three factors `F₁, F₂, F₃`:
`0` if `j` is proper (each of the three edges at `u` has multiplicity `1`), and
`max(|k_u - 1|, 1)` otherwise, where `k_u` is the multiplicity of the leaving edge. -/
def cycleVertexCost (F₁ F₂ F₃ : Finset (Sym2 (Fin 10))) (j : Fin 6) : Nat :=
  let (eIn, eThird, eOut) := cycleIncIndices j
  let mIn := edgeMult F₁ F₂ F₃ (petEdge eIn)
  let mThird := edgeMult F₁ F₂ F₃ (petEdge eThird)
  let mOut := edgeMult F₁ F₂ F₃ (petEdge eOut)
  if mIn = 1 ∧ mThird = 1 ∧ mOut = 1 then 0
  else max (Int.natAbs ((mOut : Int) - 1)) 1

/-- Total Petersen `C`-odd factor objective: uncovered star edges at `9` plus
the sum of `cycleVertexCost` over `j : Fin 6`. -/
def petersenCOddCost (F₁ F₂ F₃ : Finset (Sym2 (Fin 10))) : Nat :=
  (farStarEdges.filter (fun e => e ∉ F₁ ∧ e ∉ F₂ ∧ e ∉ F₃)).card +
    ∑ j : Fin 6, cycleVertexCost F₁ F₂ F₃ j

private def bitAt (m i : Nat) : Nat := if m.testBit i then 1 else 0

private def maskEdgeMult (a b c i : Nat) : Nat :=
  bitAt a i + bitAt b i + bitAt c i

private def maskVertexCost (a b c : Nat) (j : Fin 6) : Nat :=
  let (eIn, eThird, eOut) := cycleIncIndices j
  let mIn := maskEdgeMult a b c eIn.val
  let mThird := maskEdgeMult a b c eThird.val
  let mOut := maskEdgeMult a b c eOut.val
  if mIn = 1 ∧ mThird = 1 ∧ mOut = 1 then 0
  else max (Int.natAbs ((mOut : Int) - 1)) 1

private def maskCost (a b c : Nat) : Nat :=
  (if maskEdgeMult a b c 9 = 0 then 1 else 0) +
  (if maskEdgeMult a b c 11 = 0 then 1 else 0) +
  (if maskEdgeMult a b c 12 = 0 then 1 else 0) +
  ∑ j : Fin 6, maskVertexCost a b c j

private theorem maskCost_eq (F₁ F₂ F₃ : Finset (Sym2 (Fin 10))) :
    petersenCOddCost F₁ F₂ F₃ =
      maskCost (maskOfFinset F₁) (maskOfFinset F₂) (maskOfFinset F₃) := by
  have hm (i : Fin 15) :
      maskEdgeMult (maskOfFinset F₁) (maskOfFinset F₂) (maskOfFinset F₃) i.val =
        edgeMult F₁ F₂ F₃ (petEdge i) := by
    simp [maskEdgeMult, bitAt, edgeMult, testBit_maskOfFinset]
  have hm9 : maskEdgeMult (maskOfFinset F₁) (maskOfFinset F₂) (maskOfFinset F₃) 9 =
      edgeMult F₁ F₂ F₃ (petEdge 9) := hm 9
  have hm11 : maskEdgeMult (maskOfFinset F₁) (maskOfFinset F₂) (maskOfFinset F₃) 11 =
      edgeMult F₁ F₂ F₃ (petEdge 11) := hm 11
  have hm12 : maskEdgeMult (maskOfFinset F₁) (maskOfFinset F₂) (maskOfFinset F₃) 12 =
      edgeMult F₁ F₂ F₃ (petEdge 12) := hm 12
  have hfar :
      (farStarEdges.filter (fun e => e ∉ F₁ ∧ e ∉ F₂ ∧ e ∉ F₃)).card =
        (if maskEdgeMult (maskOfFinset F₁) (maskOfFinset F₂) (maskOfFinset F₃) 9 = 0 then 1 else 0) +
        (if maskEdgeMult (maskOfFinset F₁) (maskOfFinset F₂) (maskOfFinset F₃) 11 = 0 then 1 else 0) +
        (if maskEdgeMult (maskOfFinset F₁) (maskOfFinset F₂) (maskOfFinset F₃) 12 = 0 then 1 else 0) := by
    rw [hm9, hm11, hm12]
    have h911 : petEdge 9 ≠ petEdge 11 := by decide
    have h912 : petEdge 9 ≠ petEdge 12 := by decide
    have h1112 : petEdge 11 ≠ petEdge 12 := by decide
    have h09 : (edgeMult F₁ F₂ F₃ (petEdge 9) = 0) ↔
        (petEdge 9 ∉ F₁ ∧ petEdge 9 ∉ F₂ ∧ petEdge 9 ∉ F₃) := by
      unfold edgeMult
      by_cases h1 : petEdge 9 ∈ F₁ <;> by_cases h2 : petEdge 9 ∈ F₂ <;> by_cases h3 : petEdge 9 ∈ F₃ <;>
        simp [h1, h2, h3]
    have h011 : (edgeMult F₁ F₂ F₃ (petEdge 11) = 0) ↔
        (petEdge 11 ∉ F₁ ∧ petEdge 11 ∉ F₂ ∧ petEdge 11 ∉ F₃) := by
      unfold edgeMult
      by_cases h1 : petEdge 11 ∈ F₁ <;> by_cases h2 : petEdge 11 ∈ F₂ <;> by_cases h3 : petEdge 11 ∈ F₃ <;>
        simp [h1, h2, h3]
    have h012 : (edgeMult F₁ F₂ F₃ (petEdge 12) = 0) ↔
        (petEdge 12 ∉ F₁ ∧ petEdge 12 ∉ F₂ ∧ petEdge 12 ∉ F₃) := by
      unfold edgeMult
      by_cases h1 : petEdge 12 ∈ F₁ <;> by_cases h2 : petEdge 12 ∈ F₂ <;> by_cases h3 : petEdge 12 ∈ F₃ <;>
        simp [h1, h2, h3]
    unfold farStarEdges
    by_cases b9 : petEdge 9 ∉ F₁ ∧ petEdge 9 ∉ F₂ ∧ petEdge 9 ∉ F₃ <;>
      by_cases b11 : petEdge 11 ∉ F₁ ∧ petEdge 11 ∉ F₂ ∧ petEdge 11 ∉ F₃ <;>
      by_cases b12 : petEdge 12 ∉ F₁ ∧ petEdge 12 ∉ F₂ ∧ petEdge 12 ∉ F₃ <;>
      simp [h911, h912, h1112, h09, h011, h012, b9, b11, b12, Finset.filter_insert, Finset.filter_singleton]
  have hcyc : (∑ j : Fin 6, cycleVertexCost F₁ F₂ F₃ j) =
      ∑ j : Fin 6, maskVertexCost (maskOfFinset F₁) (maskOfFinset F₂) (maskOfFinset F₃) j := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [cycleVertexCost, maskVertexCost]
    rw [hm (cycleIncIndices j).1, hm (cycleIncIndices j).2.1, hm (cycleIncIndices j).2.2]
  unfold petersenCOddCost maskCost
  rw [hfar, hcyc]

private theorem all_triples_ge_three :
    cOddFactorMasks.all (fun a =>
      cOddFactorMasks.all (fun b =>
        cOddFactorMasks.all (fun c => decide (3 ≤ maskCost a b c)))) = true := by
  decide +kernel

/-- **Petersen C-odd factor inequality**: for any three `C`-odd factors of the
Petersen graph, the projected cost `petersenCOddCost` is at least `3`. -/
theorem petersen_cOddCost_ge_three (F₁ F₂ F₃ : Finset (Sym2 (Fin 10)))
    (h₁ : IsCOddFactor F₁) (h₂ : IsCOddFactor F₂) (h₃ : IsCOddFactor F₃) :
    3 ≤ petersenCOddCost F₁ F₂ F₃ := by
  rw [maskCost_eq]
  have ha := List.all_eq_true.mp all_triples_ge_three _ (maskOfFinset_mem_cOddFactorMasks h₁)
  have hb := List.all_eq_true.mp ha _ (maskOfFinset_mem_cOddFactorMasks h₂)
  have hc := List.all_eq_true.mp hb _ (maskOfFinset_mem_cOddFactorMasks h₃)
  exact of_decide_eq_true hc

end SnarkBounds.DefectRatio
