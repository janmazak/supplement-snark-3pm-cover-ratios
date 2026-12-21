module

public import Cubic.GraphData
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The 5-vertex pentagon 5-pole `C` and its potential inequality (`lem:cc5defect`)

Defines the 5-vertex pentagon pole `C` with edges `(0,1),(0,4),(1,2),(2,3),(3,4)`
and five dangling edges `(l1, l2, r1, r2, s)` at vertices `(0, 1, 2, 4, 3)`.
Enumerates all `11` perfect matchings of `C`, proves the potential inequality
`cLongCount a b c - cShortCount a b c <= dCostC a b c` over all `11^3` triples,
and verifies the attaining `0`-cost 3-matching with singleton connector labels
`({0}, {1})` on the left, `({1}, {2})` on the right, and `{1}` on `s`.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph Cubic.GraphData

/-- Edge indices `0 .. 4` are internal links of `C`; `5 .. 9` are dangling edges
`l1, l2, r1, r2, s` at vertices `(0, 1, 2, 4, 3)`. -/
abbrev EdgeIndexC := Fin 10

/-- The `5` pentagon links of `C`. -/
def cPentagonEdges : List (Nat × Nat) :=
  [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)]

theorem cPentagonEdges_length : cPentagonEdges.length = 5 := by
  decide

/-- Endpoints of internal link `i : Fin 5` of `C`. -/
def cLinkEnds (i : Fin 5) : Fin 5 × Fin 5 :=
  let e := cPentagonEdges.get (Fin.cast cPentagonEdges_length.symm i)
  (Fin.ofNat 5 e.1, Fin.ofNat 5 e.2)

/-- Internal link edge set of `C`. -/
def cEdgesFinset : Finset (Sym2 (Fin 5)) :=
  ((List.finRange 5).map fun i => s((cLinkEnds i).1, (cLinkEnds i).2)).toFinset

/-- Graph of internal links of `C` on `Fin 5`. -/
def cGraph : SimpleGraph (Fin 5) :=
  graphOfEdgeFinset cEdgesFinset

instance : DecidableRel cGraph.Adj :=
  graphOfEdgeFinsetDecidableAdj cEdgesFinset

theorem cGraph_edgeFinset : cGraph.edgeFinset = cEdgesFinset :=
  graphOfEdgeFinset_edgeFinset cEdgesFinset (by decide)

/-- The internal link of `C` at index `i : Fin 5`. -/
def cLinkAt (i : Fin 5) : ↥cGraph.edgeFinset :=
  ⟨s((cLinkEnds i).1, (cLinkEnds i).2), by
    rw [cGraph_edgeFinset, cEdgesFinset, List.mem_toFinset]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

theorem cLinkAt_bijective : Function.Bijective cLinkAt := by
  constructor
  · intro i j h
    have heq : s((cLinkEnds i).1, (cLinkEnds i).2) = s((cLinkEnds j).1, (cLinkEnds j).2) :=
      congrArg Subtype.val h
    have hall : (List.finRange 5).all (fun a => (List.finRange 5).all fun b =>
        decide (s((cLinkEnds a).1, (cLinkEnds a).2) = s((cLinkEnds b).1, (cLinkEnds b).2) → a = b)) = true := by
      decide
    exact of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp hall i (List.mem_finRange i))
        j (List.mem_finRange j)) heq
  · intro e
    have he : e.val ∈ cEdgesFinset := by
      rw [← cGraph_edgeFinset]
      exact e.property
    rw [cEdgesFinset, List.mem_toFinset, List.mem_map] at he
    obtain ⟨i, _, hi⟩ := he
    exact ⟨i, Subtype.ext hi⟩

/-- End-vertices of `(l1, l2, r1, r2, s)` in `C`. -/
def cDanglingVert : Fin 5 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 3

/-- Incidence predicate between a vertex `v : Fin 5` and an edge index `i : EdgeIndexC`. -/
def cIncidentB (v : Fin 5) (i : EdgeIndexC) : Bool :=
  if h : i.val < 5 then
    decide (v ∈ (cLinkAt ⟨i.val, h⟩).val)
  else
    decide (v = cDanglingVert ⟨i.val - 5, by omega⟩)

/-- A subset of edge indices of `C` is a perfect matching when every vertex has degree `1`. -/
def IsPerfectMatchingC (M : Finset EdgeIndexC) : Prop :=
  ∀ v : Fin 5, (M.filter fun i => cIncidentB v i = true).card = 1

instance (M : Finset EdgeIndexC) : Decidable (IsPerfectMatchingC M) := by
  unfold IsPerfectMatchingC
  infer_instance

/-- Weighted uncovered count `d(C, phi)`. -/
def dCostC (a b c : Finset EdgeIndexC) : Nat :=
  2 * (5 - (univ.filter fun i : EdgeIndexC => i.val < 5 ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)).card) +
    (5 - (univ.filter fun i : EdgeIndexC => 5 ≤ i.val ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)).card)

/-- Number of matchings in `(a, b, c)` containing edge index `i : EdgeIndexC`. -/
def edgeLabelCardC (a b c : Finset EdgeIndexC) (i : EdgeIndexC) : Nat :=
  (if i ∈ a then 1 else 0) + (if i ∈ b then 1 else 0) + (if i ∈ c then 1 else 0)

def cLeftType (a b c : Finset EdgeIndexC) : Nat × Nat :=
  (edgeLabelCardC a b c 5, edgeLabelCardC a b c 6)

def cRightType (a b c : Finset EdgeIndexC) : Nat × Nat :=
  (edgeLabelCardC a b c 7, edgeLabelCardC a b c 8)

def cLongCount (a b c : Finset EdgeIndexC) : Nat :=
  (if cLeftType a b c = (2, 0) then 1 else 0) + (if cRightType a b c = (0, 2) then 1 else 0)

def cShortCount (a b c : Finset EdgeIndexC) : Nat :=
  (if cLeftType a b c = (0, 2) then 1 else 0) + (if cRightType a b c = (2, 0) then 1 else 0)

/-- The `2^10 = 1024` subsets of `EdgeIndexC` encoded as `Nat` masks `< 1024`. -/
def finsetOfMask10 (m : Nat) : Finset EdgeIndexC :=
  univ.filter fun i : EdgeIndexC => m.testBit i.val = true

def cWords : List Nat :=
  (List.range 1024).filter fun m =>
    (List.finRange 5).all fun v =>
      ((List.finRange 10).countP fun i => m.testBit i.val && cIncidentB v i) == 1

private theorem cWords_bound :
    ∀ x ∈ cWords, ∀ y ∈ cWords, ∀ z ∈ cWords,
      let a := finsetOfMask10 x
      let b := finsetOfMask10 y
      let c := finsetOfMask10 z
      (cLongCount a b c : Int) - (cShortCount a b c : Int) ≤ (dCostC a b c : Int) := by
  decide +kernel

private theorem mem_cWords_of_pm (M : Finset EdgeIndexC) (hM : IsPerfectMatchingC M) :
    ∃ m ∈ cWords, finsetOfMask10 m = M := by
  let m := (List.finRange 10).foldl (fun acc i => if i ∈ M then acc ||| 2 ^ i.val else acc) 0
  have hbit (i : EdgeIndexC) : m.testBit i.val = decide (i ∈ M) := by
    have hfold (l : List EdgeIndexC) (acc : Nat) :
        ((l.foldl (fun a k => if k ∈ M then a ||| 2 ^ k.val else a) acc).testBit i.val) =
          (acc.testBit i.val || (decide (i ∈ l) && decide (i ∈ M))) := by
      induction l generalizing acc with
      | nil => simp
      | cons hd tl ih =>
        rw [List.foldl_cons]
        by_cases hhd : hd ∈ M
        · have hite : (if hd ∈ M then acc ||| 2 ^ hd.val else acc) = acc ||| 2 ^ hd.val := by simp [hhd]
          rw [hite, ih, Nat.testBit_or, Nat.testBit_two_pow]
          by_cases heq : i = hd
          · subst heq; simp [hhd]
          · have hne : hd.val ≠ i.val := fun h => heq (Fin.ext h.symm)
            simp [hne, heq]
        · have hite : (if hd ∈ M then acc ||| 2 ^ hd.val else acc) = acc := by simp [hhd]
          rw [hite, ih]
          by_cases heq : i = hd
          · subst heq; simp [hhd]
          · simp [heq]
    have h0 := hfold (List.finRange 10) 0
    simpa [m, List.mem_finRange] using h0
  have hfin : finsetOfMask10 m = M := by
    ext i
    simp [finsetOfMask10, hbit i]
  have hm_lt : m < 1024 := by
    have hpow (l : List EdgeIndexC) (acc : Nat) (hacc : acc < 1024) :
        l.foldl (fun a k => if k ∈ M then a ||| 2 ^ k.val else a) acc < 1024 := by
      induction l generalizing acc with
      | nil => exact hacc
      | cons hd tl ih =>
        rw [List.foldl_cons]
        apply ih
        split_ifs
        · exact Nat.or_lt_two_pow hacc
            (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : hd.val < 10))
        · exact hacc
    exact hpow (List.finRange 10) 0 (by decide)
  have hmem : m ∈ cWords := by
    rw [cWords, List.mem_filter]
    refine ⟨List.mem_range.mpr hm_lt, ?_⟩
    rw [List.all_eq_true]
    intro v _
    have hcnt : ((List.finRange 10).countP fun i => m.testBit i.val && cIncidentB v i) =
        (M.filter fun i => cIncidentB v i = true).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter _)]
      congr 1
      ext i
      simp [hbit i, and_comm]
    rw [hcnt, hM v]
    decide
  exact ⟨m, hmem, hfin⟩

/-- Potential inequality on the pentagon 5-pole `C` (`lem:cc5defect`). -/
theorem c_potential_bound (a b c : Finset EdgeIndexC)
    (ha : IsPerfectMatchingC a) (hb : IsPerfectMatchingC b) (hc : IsPerfectMatchingC c) :
    (cLongCount a b c : Int) - (cShortCount a b c : Int) ≤ (dCostC a b c : Int) := by
  obtain ⟨x, hx, rfl⟩ := mem_cWords_of_pm a ha
  obtain ⟨y, hy, rfl⟩ := mem_cWords_of_pm b hb
  obtain ⟨z, hz, rfl⟩ := mem_cWords_of_pm c hc
  exact cWords_bound x hx y hy z hz

/-- Attaining 3-matching on `C` (`PENTAGON_MATCHING = ((1, 14, 16), (20, 2, 9))`):
internal links are bits `0..4`, dangling `(l1, l2, r1, r2, s)` are bits `5..9`.
- `M0`: link `2 (1-2)`, link `4 (3-4)`, dangling `5 (l1=0)`. Mask `4 + 16 + 32 = 52`.
- `M1`: link `1 (0-4)`, dangling `6 (l2=1), 7 (r1=2), 9 (s=3)`. Mask `2 + 64 + 128 + 512 = 706`.
- `M2`: link `0 (0-1)`, link `3 (2-3)`, dangling `8 (r2=4)`. Mask `1 + 8 + 256 = 265`. -/
def cAttainSet : Fin 3 → Finset EdgeIndexC
  | 0 => finsetOfMask10 52
  | 1 => finsetOfMask10 706
  | 2 => finsetOfMask10 265

theorem c_attaining_witness :
    (∀ k, IsPerfectMatchingC (cAttainSet k)) ∧
      dCostC (cAttainSet 0) (cAttainSet 1) (cAttainSet 2) = 0 ∧
      (5 ∈ cAttainSet 0 ∧ 5 ∉ cAttainSet 1 ∧ 5 ∉ cAttainSet 2) ∧
      (6 ∉ cAttainSet 0 ∧ 6 ∈ cAttainSet 1 ∧ 6 ∉ cAttainSet 2) ∧
      (7 ∉ cAttainSet 0 ∧ 7 ∈ cAttainSet 1 ∧ 7 ∉ cAttainSet 2) ∧
      (8 ∉ cAttainSet 0 ∧ 8 ∉ cAttainSet 1 ∧ 8 ∈ cAttainSet 2) ∧
      (9 ∉ cAttainSet 0 ∧ 9 ∈ cAttainSet 1 ∧ 9 ∉ cAttainSet 2) := by
  decide +kernel

end SnarkBounds.DefectRatio
