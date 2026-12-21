module

public import SnarkBounds.DefectRatio.BitMask
public import SnarkBounds.DefectRatio.CC5PotentialSearch
public import SnarkBounds.DefectRatio.CC5PotentialRows0
public import SnarkBounds.DefectRatio.CC5PotentialRows1
public import SnarkBounds.DefectRatio.CC5PotentialRows2
public import SnarkBounds.DefectRatio.CC5PotentialRows3
public import SnarkBounds.DefectRatio.CC5PotentialRows4
public import SnarkBounds.DefectRatio.CC5PotentialRows5
public import SnarkBounds.DefectRatio.CC5PotentialRows6
public import SnarkBounds.DefectRatio.CC5PotentialRows7
public import SnarkBounds.DefectRatio.CC5PotentialRows8
public import SnarkBounds.DefectRatio.CC5PotentialRows9
public import SnarkBounds.DefectRatio.CC5PotentialRows10
public import SnarkBounds.DefectRatio.CC5PotentialRows11
public import Cubic.GraphData
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Potential inequality for the 27-vertex 5-pole `P` (`cl:cc5potential`)

Formalizes `cl:cc5potential` of `defect_ratio.tex`:
for every 3-matching labelling `(a, b, c)` of `P`,
1. `5 <= d(P, phi)`,
2. if `d(P, phi) = 5`, then the left connector has type `(0, 2)` or the right
   connector has type `(2, 0)`,
3. if the left connector has type `(2, 0)` or the right connector has type `(0, 2)`,
   then `8 <= d(P, phi)`,
and deduces the telescoping potential inequality
`6 + longCount - shortCount <= d(P, phi)`.
Also verifies the attaining 3-matching of `P` with cost `6` and singleton connector
labels `({0}, {2})` on the left, `({1}, {2})` on the right, and `{2}` on `s`.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph Cubic.GraphData SnarkBounds.CC4SevenBits

/-- Edge indices `0 .. 37` are internal links of `P`; `38 .. 42` are dangling edges
`l1, l2, r1, r2, s` at vertices `(9, 23, 18, 10, 16)`. -/
abbrev EdgeIndexP := Fin 43

/-- The `38` internal edges of `P` in sorted order (graph `g28_132`). -/
def pActiveEdges : List (Nat × Nat) :=
  [ (0, 7), (0, 15), (0, 19), (1, 5), (1, 14), (1, 25), (2, 4), (2, 10),
    (2, 21), (3, 5), (3, 6), (3, 7), (4, 11), (4, 17), (5, 22), (6, 18),
    (6, 21), (7, 8), (8, 12), (8, 16), (9, 10), (9, 13), (11, 12),
    (11, 15), (12, 14), (13, 19), (13, 26), (14, 24), (15, 16), (17, 18),
    (17, 22), (19, 20), (20, 23), (20, 25), (21, 22), (23, 24), (24, 26),
    (25, 26) ]

theorem pActiveEdges_length : pActiveEdges.length = 38 := by
  decide

/-- Endpoints of internal link `i : Fin 38` of `P`. -/
def pLinkEnds (i : Fin 38) : Fin 27 × Fin 27 :=
  let e := pActiveEdges.get (Fin.cast pActiveEdges_length.symm i)
  (Fin.ofNat 27 e.1, Fin.ofNat 27 e.2)

/-- Internal link edge set of `P`. -/
def pEdgesFinset : Finset (Sym2 (Fin 27)) :=
  ((List.finRange 38).map fun i => s((pLinkEnds i).1, (pLinkEnds i).2)).toFinset

/-- Graph of internal links of `P` on `Fin 27`. -/
def pGraph : SimpleGraph (Fin 27) :=
  graphOfEdgeFinset pEdgesFinset

instance : DecidableRel pGraph.Adj :=
  graphOfEdgeFinsetDecidableAdj pEdgesFinset

theorem pGraph_edgeFinset : pGraph.edgeFinset = pEdgesFinset :=
  graphOfEdgeFinset_edgeFinset pEdgesFinset (by decide)

/-- The internal link of `P` at index `i : Fin 38`. -/
def pLinkAt (i : Fin 38) : ↥pGraph.edgeFinset :=
  ⟨s((pLinkEnds i).1, (pLinkEnds i).2), by
    rw [pGraph_edgeFinset, pEdgesFinset, List.mem_toFinset]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

theorem pLinkAt_bijective : Function.Bijective pLinkAt := by
  constructor
  · intro i j h
    have heq : s((pLinkEnds i).1, (pLinkEnds i).2) = s((pLinkEnds j).1, (pLinkEnds j).2) :=
      congrArg Subtype.val h
    have hall : (List.finRange 38).all (fun a => (List.finRange 38).all fun b =>
        decide (s((pLinkEnds a).1, (pLinkEnds a).2) = s((pLinkEnds b).1, (pLinkEnds b).2) → a = b)) = true := by
      decide +kernel
    exact of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp hall i (List.mem_finRange i))
        j (List.mem_finRange j)) heq
  · intro e
    have he : e.val ∈ pEdgesFinset := by
      rw [← pGraph_edgeFinset]
      exact e.property
    rw [pEdgesFinset, List.mem_toFinset, List.mem_map] at he
    obtain ⟨i, _, hi⟩ := he
    exact ⟨i, Subtype.ext hi⟩

/-- End-vertices of the five dangling edges `(l1, l2, r1, r2, s)` of `P`. -/
def pDanglingVert : Fin 5 → Fin 27
  | 0 => 9
  | 1 => 23
  | 2 => 18
  | 3 => 10
  | 4 => 16

/-- Incidence predicate between a vertex `v : Fin 27` and an edge index `i : EdgeIndexP`. -/
def pIncidentB (v : Fin 27) (i : EdgeIndexP) : Bool :=
  if h : i.val < 38 then
    decide (v ∈ (pLinkAt ⟨i.val, h⟩).val)
  else
    decide (v = pDanglingVert ⟨i.val - 38, by omega⟩)

/-- A subset of edge indices of `P` is a perfect matching when every vertex is incident
to exactly one chosen edge. -/
def IsPerfectMatchingP (M : Finset EdgeIndexP) : Prop :=
  ∀ v : Fin 27, (M.filter fun i => pIncidentB v i = true).card = 1

instance (M : Finset EdgeIndexP) : Decidable (IsPerfectMatchingP M) := by
  unfold IsPerfectMatchingP
  infer_instance

/-- Bit mask in `Nat` (`< 2 ^ 43`) representing `S : Finset EdgeIndexP`. -/
def pMask (S : Finset EdgeIndexP) : Nat :=
  natMask (fun i => if h : i < 43 then decide (⟨i, h⟩ ∈ S) else false) 43

theorem pMask_lt (S : Finset EdgeIndexP) : pMask S < 2 ^ 43 :=
  natMask_lt _ 43

theorem testBit_pMask (S : Finset EdgeIndexP) (i : EdgeIndexP) :
    (pMask S).testBit i.val = decide (i ∈ S) := by
  rw [pMask, testBit_natMask]
  simp [i.isLt]

private def pRowFinset (row : Nat × Nat × Nat) : Finset EdgeIndexP :=
  {Fin.ofNat 43 row.1, Fin.ofNat 43 row.2.1, Fin.ofNat 43 row.2.2}

private theorem p_incident_row (v : Fin 27) (i : EdgeIndexP) :
    pIncidentB v i = decide (i ∈ pRowFinset (pIncidence.getD v.val (0, 0, 0))) := by
  have h : (List.finRange 27).all (fun v => (List.finRange 43).all fun i =>
      pIncidentB v i == decide (i ∈ pRowFinset (pIncidence.getD v.val (0, 0, 0)))) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h v (List.mem_finRange v)) i (List.mem_finRange i))

private theorem pIncidence_valid :
    (List.finRange 27).all (fun v =>
      let r := pIncidence.getD v.val (0, 0, 0)
      decide (r.1 < 43 ∧ r.2.1 < 43 ∧ r.2.2 < 43 ∧ r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2)) = true := by
  decide +kernel

/-- Every perfect matching of `P` encodes into `pWords`. -/
theorem p_matching_sound (M : Finset EdgeIndexP) (hM : IsPerfectMatchingP M) :
    pMask M ∈ pWords := by
  apply pWords_complete (pMask M) (pMask_lt M)
  intro c hc
  obtain ⟨⟨i, j, k⟩, hr, rfl⟩ := List.mem_map.mp hc
  obtain ⟨v, hv, hget⟩ := List.mem_iff_getElem.mp hr
  have hv27 : v < 27 := by simpa [pIncidence] using hv
  let vertex : Fin 27 := ⟨v, hv27⟩
  have hrow : pIncidence.getD vertex.val (0, 0, 0) = (i, j, k) := by
    simp only [List.getD_eq_getElem?_getD, vertex, List.getElem?_eq_getElem hv, hget, Option.getD_some]
  have hval := of_decide_eq_true (List.all_eq_true.mp pIncidence_valid vertex (List.mem_finRange vertex))
  rw [hrow] at hval
  obtain ⟨hi, hj, hk, hij, hik, hjk⟩ := hval
  let a : EdgeIndexP := ⟨i, hi⟩
  let b : EdgeIndexP := ⟨j, hj⟩
  let d : EdgeIndexP := ⟨k, hk⟩
  have hab : a ≠ b := fun h => hij (congrArg Fin.val h)
  have had : a ≠ d := fun h => hik (congrArg Fin.val h)
  have hbd : b ≠ d := fun h => hjk (congrArg Fin.val h)
  have hactual : M.filter (fun idx => pIncidentB vertex idx = true) =
      ({a, b, d} : Finset EdgeIndexP).filter (fun idx => idx ∈ M) := by
    ext idx
    have ha' : Fin.ofNat 43 i = a := Fin.ext (Nat.mod_eq_of_lt hi)
    have hb' : Fin.ofNat 43 j = b := Fin.ext (Nat.mod_eq_of_lt hj)
    have hd' : Fin.ofNat 43 k = d := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [Finset.mem_filter, Finset.mem_filter, p_incident_row, hrow, pRowFinset, ha', hb', hd']
    rw [decide_eq_true_eq]
    exact and_comm
  have hcard := hM vertex
  rw [hactual] at hcard
  have ha0 : (pMask M).testBit i = decide (a ∈ M) := testBit_pMask M a
  have hb0 : (pMask M).testBit j = decide (b ∈ M) := testBit_pMask M b
  have hd0 : (pMask M).testBit k = decide (d ∈ M) := testBit_pMask M d
  by_cases haM : a ∈ M <;> by_cases hbM : b ∈ M <;> by_cases hdM : d ∈ M <;>
    simp [consB, cntB, ha0, hb0, hd0, haM, hbM, hdM, hab, had, hbd, Finset.card_filter] at hcard ⊢

/-- Number of internal links of `P` covered by at least one of `(a, b, c)`. -/
def coveredLinksP (a b c : Finset EdgeIndexP) : Nat :=
  (univ.filter fun i : EdgeIndexP => i.val < 38 ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)).card

/-- Number of dangling edges of `P` covered by at least one of `(a, b, c)`. -/
def coveredDanglingP (a b c : Finset EdgeIndexP) : Nat :=
  (univ.filter fun i : EdgeIndexP => 38 ≤ i.val ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)).card

/-- Weighted uncovered count `d(P, phi)`: each uncovered link counts twice and each
uncovered dangling edge counts once. -/
def dCostP (a b c : Finset EdgeIndexP) : Nat :=
  2 * (38 - coveredLinksP a b c) + (5 - coveredDanglingP a b c)

/-- Number of matchings in `(a, b, c)` containing edge index `i`. -/
def edgeLabelCardP (a b c : Finset EdgeIndexP) (i : EdgeIndexP) : Nat :=
  (if i ∈ a then 1 else 0) + (if i ∈ b then 1 else 0) + (if i ∈ c then 1 else 0)

/-- Type `( |phi(l1)|, |phi(l2)| )` of the left connector of `P`. -/
def pLeftType (a b c : Finset EdgeIndexP) : Nat × Nat :=
  (edgeLabelCardP a b c 38, edgeLabelCardP a b c 39)

/-- Type `( |phi(r1)|, |phi(r2)| )` of the right connector of `P`. -/
def pRightType (a b c : Finset EdgeIndexP) : Nat × Nat :=
  (edgeLabelCardP a b c 40, edgeLabelCardP a b c 41)

/-- Number of unbalanced connectors at which `P` is the long side. -/
def pLongCount (a b c : Finset EdgeIndexP) : Nat :=
  (if pLeftType a b c = (2, 0) then 1 else 0) + (if pRightType a b c = (0, 2) then 1 else 0)

/-- Number of unbalanced connectors at which `P` is the short side. -/
def pShortCount (a b c : Finset EdgeIndexP) : Nat :=
  (if pLeftType a b c = (0, 2) then 1 else 0) + (if pRightType a b c = (2, 0) then 1 else 0)

private theorem pc48B_mask_eq (p : EdgeIndexP → Bool) (w : Nat) (hlt : w < 2 ^ 43)
    (hp : ∀ i : EdgeIndexP, w.testBit i.val = p i) :
    pc48B w = (univ.filter fun i : EdgeIndexP => p i = true).card := by
  rw [pc48B_spec, popcountFuel_eq_sum]
  have h48 : (48 : Nat) = 43 + 5 := by decide
  rw [h48, Finset.sum_range_add]
  have hzero : (∑ x ∈ range 5, if w.testBit (43 + x) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hpow : 2 ^ 43 ≤ 2 ^ (43 + x) := Nat.pow_le_pow_right (by decide) (by omega)
    have htb : w.testBit (43 + x) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hpow)
    simp [htb]
  rw [hzero, Nat.add_zero, ← Fin.sum_univ_eq_sum_range]
  have hcongr : (∑ i : EdgeIndexP, if w.testBit i.val then 1 else 0) =
      ∑ i : EdgeIndexP, if p i = true then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hp i]
  rw [hcongr, Finset.sum_boole]
  rfl

private theorem pAllRows : ∀ i, i < 192 → checkRowP i = true := by
  intro i hi
  by_cases h0 : i < 6
  · exact pRows0 i (Nat.zero_le _) h0
  · by_cases h1 : i < 12
    · exact pRows1 i (by omega) h1
    · by_cases h2 : i < 19
      · exact pRows2 i (by omega) h2
      · by_cases h3 : i < 26
        · exact pRows3 i (by omega) h3
        · by_cases h4 : i < 34
          · exact pRows4 i (by omega) h4
          · by_cases h5 : i < 43
            · exact pRows5 i (by omega) h5
            · by_cases h6 : i < 53
              · exact pRows6 i (by omega) h6
              · by_cases h7 : i < 65
                · exact pRows7 i (by omega) h7
                · by_cases h8 : i < 79
                  · exact pRows8 i (by omega) h8
                  · by_cases h9 : i < 97
                    · exact pRows9 i (by omega) h9
                    · by_cases h10 : i < 122
                      · exact pRows10 i (by omega) h10
                      · exact pRows11 i (by omega) hi

private theorem covered_part_le (a b c : Finset EdgeIndexP) :
    coveredLinksP a b c + coveredDanglingP a b c =
      (univ.filter fun i : EdgeIndexP => i ∈ a ∨ i ∈ b ∨ i ∈ c).card ∧
      coveredLinksP a b c ≤ 38 ∧ coveredDanglingP a b c ≤ 5 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold coveredLinksP coveredDanglingP
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : i.val < 38
      · simp [h, show ¬ 38 ≤ i.val by omega]
      · simp [h, show 38 ≤ i.val by omega]
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter] at hi1 hi2
      omega
  · have hsub : univ.filter (fun i : EdgeIndexP => i.val < 38 ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)) ⊆
        univ.filter (fun i : EdgeIndexP => i.val < 38) := by
      intro i hi; simp_all
    have hcard : (univ.filter fun i : EdgeIndexP => i.val < 38).card = 38 := by decide
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard)
  · have hsub : univ.filter (fun i : EdgeIndexP => 38 ≤ i.val ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)) ⊆
        univ.filter (fun i : EdgeIndexP => 38 ≤ i.val) := by
      intro i hi; simp_all
    have hcard : (univ.filter fun i : EdgeIndexP => 38 ≤ i.val).card = 5 := by decide
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard)

private theorem dCostP_eq_of_masks (a b c : Finset EdgeIndexP) (x y z : Nat)
    (hx : pMask a = x) (hy : pMask b = y) (hz : pMask c = z)
    (hxlt : x < 2 ^ 43) (hylt : y < 2 ^ 43) (hzlt : z < 2 ^ 43) :
    cov2Of (x ||| y ||| z) + dCostP a b c = 81 := by
  let u := x ||| y ||| z
  have hult : u < 2 ^ 43 :=
    Nat.or_lt_two_pow (Nat.or_lt_two_pow hxlt hylt) hzlt
  have htx (i : EdgeIndexP) : x.testBit i.val = decide (i ∈ a) := by
    rw [← hx, testBit_pMask]
  have hty (i : EdgeIndexP) : y.testBit i.val = decide (i ∈ b) := by
    rw [← hy, testBit_pMask]
  have htz (i : EdgeIndexP) : z.testBit i.val = decide (i ∈ c) := by
    rw [← hz, testBit_pMask]
  have hu_bit (i : EdgeIndexP) : u.testBit i.val = decide (i ∈ a ∨ i ∈ b ∨ i ∈ c) := by
    simp only [u, Nat.testBit_or, htx, hty, htz]
    by_cases hia : i ∈ a <;> by_cases hib : i ∈ b <;> by_cases hic : i ∈ c <;>
      simp [hia, hib, hic]
  have hm38_lt : u &&& M38 < 2 ^ 43 :=
    lt_of_le_of_lt Nat.and_le_left hult
  have hm38_bit (i : EdgeIndexP) :
      (u &&& M38).testBit i.val = decide (i.val < 38 ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)) := by
    rw [Nat.testBit_and, hu_bit, show M38 = 2 ^ 38 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases hlt : i.val < 38 <;> by_cases hor : i ∈ a ∨ i ∈ b ∨ i ∈ c <;> simp [hlt, hor]
  have hpc_u : pc48B u = (univ.filter fun i : EdgeIndexP => i ∈ a ∨ i ∈ b ∨ i ∈ c).card := by
    simpa only [decide_eq_true_eq] using
      pc48B_mask_eq (fun i => decide (i ∈ a ∨ i ∈ b ∨ i ∈ c)) u hult hu_bit
  have hpc_links : pc48B (u &&& M38) = coveredLinksP a b c := by
    simpa only [decide_eq_true_eq, coveredLinksP] using
      pc48B_mask_eq (fun i => decide (i.val < 38 ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c))) (u &&& M38) hm38_lt hm38_bit
  obtain ⟨hpart, hle_links, hle_dang⟩ := covered_part_le a b c
  change cov2Of u + dCostP a b c = 81
  rw [cov2Of_eq, show (2 ^ 38 - 1 : Nat) = M38 from rfl, hpc_links, hpc_u, ← hpart]
  unfold dCostP
  omega

private theorem p_potential_bound_core (a b c : Finset EdgeIndexP) (x y z : Nat)
    (hx : pMask a = x) (hy : pMask b = y) (hz : pMask c = z)
    (hxlt : x < 2 ^ 43) (hylt : y < 2 ^ 43) (hzlt : z < 2 ^ 43)
    (hok : ok3P x y z = true) :
    5 ≤ dCostP a b c ∧
      (dCostP a b c = 5 → pLeftType a b c = (0, 2) ∨ pRightType a b c = (2, 0)) ∧
      ((pLeftType a b c = (2, 0) ∨ pRightType a b c = (0, 2)) → 8 ≤ dCostP a b c) ∧
      (6 + (pLongCount a b c : Int) - (pShortCount a b c : Int) ≤ (dCostP a b c : Int)) := by
  have hspec := ok3P_spec x y z hok
  dsimp only at hspec
  have htx (i : EdgeIndexP) : x.testBit i.val = decide (i ∈ a) := by
    rw [← hx, testBit_pMask]
  have hty (i : EdgeIndexP) : y.testBit i.val = decide (i ∈ b) := by
    rw [← hy, testBit_pMask]
  have htz (i : EdgeIndexP) : z.testBit i.val = decide (i ∈ c) := by
    rw [← hz, testBit_pMask]
  have hcov := dCostP_eq_of_masks a b c x y z hx hy hz hxlt hylt hzlt
  have hbit (idx : EdgeIndexP) :
      ((x >>> idx.val) &&& 1) + ((y >>> idx.val) &&& 1) + ((z >>> idx.val) &&& 1) =
        edgeLabelCardP a b c idx := by
    rw [shiftRight_and_one_eq, shiftRight_and_one_eq, shiftRight_and_one_eq]
    simp only [htx, hty, htz, decide_eq_true_eq, edgeLabelCardP]
  have h38 : ((x >>> 38) &&& 1) + ((y >>> 38) &&& 1) + ((z >>> 38) &&& 1) =
      edgeLabelCardP a b c 38 := by simpa using hbit 38
  have h39 : ((x >>> 39) &&& 1) + ((y >>> 39) &&& 1) + ((z >>> 39) &&& 1) =
      edgeLabelCardP a b c 39 := by simpa using hbit 39
  have h40 : ((x >>> 40) &&& 1) + ((y >>> 40) &&& 1) + ((z >>> 40) &&& 1) =
      edgeLabelCardP a b c 40 := by simpa using hbit 40
  have h41 : ((x >>> 41) &&& 1) + ((y >>> 41) &&& 1) + ((z >>> 41) &&& 1) =
      edgeLabelCardP a b c 41 := by simpa using hbit 41
  rcases hspec with ⟨hle76, h76, h8⟩
  have hc1 : 5 ≤ dCostP a b c := by omega
  have hc2 : dCostP a b c = 5 → pLeftType a b c = (0, 2) ∨ pRightType a b c = (2, 0) := by
    intro hd5
    have hcov76 : cov2Of (x ||| y ||| z) = 76 := by omega
    rcases h76 hcov76 with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
    · left
      unfold pLeftType
      rw [← h38, ← h39]
      exact Prod.ext hl1 hl2
    · right
      unfold pRightType
      rw [← h40, ← h41]
      exact Prod.ext hr1 hr2
  have hc3 : (pLeftType a b c = (2, 0) ∨ pRightType a b c = (0, 2)) → 8 ≤ dCostP a b c := by
    intro htype
    have htrig : (((x >>> 38) &&& 1) + ((y >>> 38) &&& 1) + ((z >>> 38) &&& 1) = 2 ∧
        ((x >>> 39) &&& 1) + ((y >>> 39) &&& 1) + ((z >>> 39) &&& 1) = 0) ∨
        (((x >>> 40) &&& 1) + ((y >>> 40) &&& 1) + ((z >>> 40) &&& 1) = 0 ∧
        ((x >>> 41) &&& 1) + ((y >>> 41) &&& 1) + ((z >>> 41) &&& 1) = 2) := by
      rw [h38, h39, h40, h41]
      rcases htype with hl | hr
      · left; unfold pLeftType at hl; exact Prod.ext_iff.mp hl
      · right; unfold pRightType at hr; exact Prod.ext_iff.mp hr
    have hle73 := h8 htrig
    omega
  refine ⟨hc1, hc2, hc3, ?_⟩
  by_cases htrig : pLeftType a b c = (2, 0) ∨ pRightType a b c = (0, 2)
  · have h8 := hc3 htrig
    unfold pLongCount pShortCount
    split_ifs <;> omega
  · have hL0 : ¬ pLeftType a b c = (2, 0) := fun h => htrig (Or.inl h)
    have hR0 : ¬ pRightType a b c = (0, 2) := fun h => htrig (Or.inr h)
    by_cases h5 : dCostP a b c = 5
    · have hne02 : (0, 2) ≠ (2, 0) := by decide
      rcases hc2 h5 with hL02 | hR20
      · unfold pLongCount pShortCount
        simp only [hL02, hR0, h5, hne02, ↓reduceIte]
        split_ifs <;> omega
      · unfold pLongCount pShortCount
        simp only [hL0, hR20, h5, hne02.symm, ↓reduceIte]
        split_ifs <;> omega
    · have hc6 : 6 ≤ dCostP a b c := by omega
      unfold pLongCount pShortCount
      simp only [hL0, hR0, ↓reduceIte]
      split_ifs <;> omega

/-- `cl:cc5potential` (Lemma 19 of `defect_ratio.tex`): for every triple `(a, b, c)` of
perfect matchings of `P`:
1. `5 ≤ dCostP a b c`,
2. if `dCostP a b c = 5`, then `pLeftType a b c = (0, 2)` or `pRightType a b c = (2, 0)`,
3. if `pLeftType a b c = (2, 0)` or `pRightType a b c = (0, 2)`, then `8 ≤ dCostP a b c`,
4. `6 + (pLongCount a b c : Int) - (pShortCount a b c : Int) ≤ (dCostP a b c : Int)`. -/
theorem p_potential_bound (a b c : Finset EdgeIndexP)
    (ha : IsPerfectMatchingP a) (hb : IsPerfectMatchingP b) (hc : IsPerfectMatchingP c) :
    5 ≤ dCostP a b c ∧
      (dCostP a b c = 5 → pLeftType a b c = (0, 2) ∨ pRightType a b c = (2, 0)) ∧
      ((pLeftType a b c = (2, 0) ∨ pRightType a b c = (0, 2)) → 8 ≤ dCostP a b c) ∧
      (6 + (pLongCount a b c : Int) - (pShortCount a b c : Int) ≤ (dCostP a b c : Int)) :=
  p_potential_bound_core a b c (pMask a) (pMask b) (pMask c) rfl rfl rfl
    (pMask_lt a) (pMask_lt b) (pMask_lt c)
    (ok3P_all_of_rows pAllRows (pMask a) (pMask b) (pMask c)
      (p_matching_sound a ha) (p_matching_sound b hb) (p_matching_sound c hc))

def finsetOfMask43 (m : Nat) : Finset EdgeIndexP :=
  univ.filter fun i : EdgeIndexP => m.testBit i.val = true

private theorem pMask_finsetOfMask43 (m : Nat) (hm : m < 2 ^ 43) :
    pMask (finsetOfMask43 m) = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 43
  · have h1 : (pMask (finsetOfMask43 m)).testBit j =
        decide ((⟨j, hj⟩ : EdgeIndexP) ∈ finsetOfMask43 m) := testBit_pMask _ ⟨j, hj⟩
    rw [h1]
    simp [finsetOfMask43]
  · have hlt : pMask (finsetOfMask43 m) < 2 ^ 43 := pMask_lt _
    have hpow : 2 ^ 43 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hpow)]

private theorem pWords_consB :
    ∀ w ∈ pWords, pConstraints.all (consB w) = true := by
  decide +kernel

private theorem isPerfectMatchingP_of_mem_pWords (m : Nat) (hm : m ∈ pWords) :
    IsPerfectMatchingP (finsetOfMask43 m) := by
  intro vertex
  have hc := List.all_eq_true.mp (pWords_consB m hm)
  have hrow_in : pIncidence.getD vertex.val (0, 0, 0) ∈ pIncidence := by
    have hv : vertex.val < pIncidence.length := by
      have : pIncidence.length = 27 := by decide
      omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
    exact List.getElem_mem hv
  have hcons := hc ([ (pIncidence.getD vertex.val (0, 0, 0)).1,
      (pIncidence.getD vertex.val (0, 0, 0)).2.1,
      (pIncidence.getD vertex.val (0, 0, 0)).2.2 ], true)
    (List.mem_map.mpr ⟨pIncidence.getD vertex.val (0, 0, 0), hrow_in, rfl⟩)
  obtain ⟨hi, hj, hk, hij, hik, hjk⟩ :=
    of_decide_eq_true (List.all_eq_true.mp pIncidence_valid vertex (List.mem_finRange vertex))
  let r := pIncidence.getD vertex.val (0, 0, 0)
  let a : EdgeIndexP := ⟨r.1, hi⟩
  let b : EdgeIndexP := ⟨r.2.1, hj⟩
  let d : EdgeIndexP := ⟨r.2.2, hk⟩
  have hab : a ≠ b := fun h => hij (congrArg Fin.val h)
  have had : a ≠ d := fun h => hik (congrArg Fin.val h)
  have hbd : b ≠ d := fun h => hjk (congrArg Fin.val h)
  have hactual : (finsetOfMask43 m).filter (fun idx => pIncidentB vertex idx = true) =
      ({a, b, d} : Finset EdgeIndexP).filter (fun idx => idx ∈ finsetOfMask43 m) := by
    ext idx
    have ha' : Fin.ofNat 43 r.1 = a := Fin.ext (Nat.mod_eq_of_lt hi)
    have hb' : Fin.ofNat 43 r.2.1 = b := Fin.ext (Nat.mod_eq_of_lt hj)
    have hd' : Fin.ofNat 43 r.2.2 = d := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [Finset.mem_filter, Finset.mem_filter, p_incident_row, pRowFinset, ha', hb', hd', decide_eq_true_eq]
    exact and_comm
  rw [hactual]
  simp only [consB, cntB, List.countP_cons, List.countP_nil, ↓reduceIte,
    decide_eq_true_eq, Nat.zero_add] at hcons
  have hma : a ∈ finsetOfMask43 m ↔ m.testBit r.1 = true := by simp [finsetOfMask43, a]
  have hmb : b ∈ finsetOfMask43 m ↔ m.testBit r.2.1 = true := by simp [finsetOfMask43, b]
  have hmd : d ∈ finsetOfMask43 m ↔ m.testBit r.2.2 = true := by simp [finsetOfMask43, d]
  cases h0 : m.testBit r.1 <;> cases h1 : m.testBit r.2.1 <;> cases h2 : m.testBit r.2.2 <;>
    simp_all [Finset.card_filter, r]

/-- The three attaining perfect matchings of `P` (mask coordinates `38..42` for `l1,l2,r1,r2,s`). -/
def pAttainSet : Fin 3 → Finset EdgeIndexP
  | 0 => finsetOfMask43 318700345492
  | 1 => finsetOfMask43 1172586390817
  | 2 => finsetOfMask43 7304269399114

private theorem mem_finsetOfMask43_iff (m : Nat) (i : EdgeIndexP) :
    i ∈ finsetOfMask43 m ↔ m.testBit i.val = true := by
  simp [finsetOfMask43]

theorem p_attaining_witness :
    (∀ k, IsPerfectMatchingP (pAttainSet k)) ∧
      dCostP (pAttainSet 0) (pAttainSet 1) (pAttainSet 2) = 6 ∧
      (38 ∈ pAttainSet 0 ∧ 38 ∉ pAttainSet 1 ∧ 38 ∉ pAttainSet 2) ∧
      (39 ∉ pAttainSet 0 ∧ 39 ∉ pAttainSet 1 ∧ 39 ∈ pAttainSet 2) ∧
      (40 ∉ pAttainSet 0 ∧ 40 ∈ pAttainSet 1 ∧ 40 ∉ pAttainSet 2) ∧
      (41 ∉ pAttainSet 0 ∧ 41 ∉ pAttainSet 1 ∧ 41 ∈ pAttainSet 2) ∧
      (42 ∉ pAttainSet 0 ∧ 42 ∉ pAttainSet 1 ∧ 42 ∈ pAttainSet 2) := by
  have hm0 : (318700345492 : Nat) ∈ pWords := by decide +kernel
  have hm1 : (1172586390817 : Nat) ∈ pWords := by decide +kernel
  have hm2 : (7304269399114 : Nat) ∈ pWords := by decide +kernel
  have hcov : cov2Of (318700345492 ||| 1172586390817 ||| 7304269399114) = 75 := by decide +kernel
  have hdc := dCostP_eq_of_masks (pAttainSet 0) (pAttainSet 1) (pAttainSet 2)
    318700345492 1172586390817 7304269399114
    (pMask_finsetOfMask43 _ (pWords_lt _ hm0))
    (pMask_finsetOfMask43 _ (pWords_lt _ hm1))
    (pMask_finsetOfMask43 _ (pWords_lt _ hm2))
    (pWords_lt _ hm0) (pWords_lt _ hm1) (pWords_lt _ hm2)
  have hbits :
      ((318700345492 : Nat).testBit 38 = true ∧ (1172586390817 : Nat).testBit 38 = false ∧
        (7304269399114 : Nat).testBit 38 = false) ∧
      ((318700345492 : Nat).testBit 39 = false ∧ (1172586390817 : Nat).testBit 39 = false ∧
        (7304269399114 : Nat).testBit 39 = true) ∧
      ((318700345492 : Nat).testBit 40 = false ∧ (1172586390817 : Nat).testBit 40 = true ∧
        (7304269399114 : Nat).testBit 40 = false) ∧
      ((318700345492 : Nat).testBit 41 = false ∧ (1172586390817 : Nat).testBit 41 = false ∧
        (7304269399114 : Nat).testBit 41 = true) ∧
      ((318700345492 : Nat).testBit 42 = false ∧ (1172586390817 : Nat).testBit 42 = false ∧
        (7304269399114 : Nat).testBit 42 = true) := by
    decide +kernel
  refine ⟨fun k => by fin_cases k <;> apply isPerfectMatchingP_of_mem_pWords <;> assumption,
    by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [pAttainSet, mem_finsetOfMask43_iff] <;>
    simp [hbits]

end SnarkBounds.DefectRatio
