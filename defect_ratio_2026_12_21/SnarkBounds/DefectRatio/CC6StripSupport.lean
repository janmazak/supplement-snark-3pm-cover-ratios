module

public import SnarkBounds.DefectRatio.CC6Boundary
public import SnarkBounds.DefectRatio.CC6CutTemplates

@[expose] public section

namespace SnarkBounds.DefectRatio

open Finset

/-- The strip start viewed in the index type of the original word. -/
def cc6StripStart {k : Nat} [NeZero k] (start : Fin (k - 1 + 1)) : Fin k :=
  Fin.cast (Nat.sub_add_cancel (NeZero.pos k)) start

private theorem cc6_strip_offset {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (start : Fin (k - 1 + 1)) (x : CC6WordVertex W) :
    ((cc6SmallCutComposition W).blockOf x - start).val = (x.1 - cc6StripStart start).val := by
  rw [Fin.val_sub, Fin.val_sub]
  simp [cc6SmallCutComposition, cc6StripStart, Nat.sub_add_cancel (NeZero.pos k)]

theorem cc6_strip1_support {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (start : Fin (k - 1 + 1)) {x : CC6WordVertex W}
    (hx : x ∈ (cc6SmallCutComposition W).stripVertices start 1) : x.1 = cc6StripStart start := by
  have h := ((cc6SmallCutComposition W).mem_stripVertices start 1 x).mp hx
  rw [cc6_strip_offset W] at h
  have hz : x.1 - cc6StripStart start = 0 := Fin.ext (by simpa using h)
  exact sub_eq_zero.mp hz

theorem cc6_strip2_support {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (hk : 3 ≤ k)
    (start : Fin (k - 1 + 1)) {x : CC6WordVertex W}
    (hx : x ∈ (cc6SmallCutComposition W).stripVertices start 2) :
    x.1 = cc6StripStart start ∨ x.1 = cc6StripStart start + 1 := by
  have h := ((cc6SmallCutComposition W).mem_stripVertices start 2 x).mp hx
  rw [cc6_strip_offset W] at h
  have hcases : (x.1 - cc6StripStart start).val = 0 ∨
      (x.1 - cc6StripStart start).val = 1 := by omega
  rcases hcases with hzero | hone
  · exact Or.inl (sub_eq_zero.mp (Fin.ext hzero))
  · have hone' : x.1 - cc6StripStart start = 1 := by
      apply Fin.ext
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      exact hone
    exact Or.inr (by simpa [add_comm] using (sub_eq_iff_eq_add.mp hone'))

theorem cc6_blockPart_empty_outside {k : Nat} (W : Fin k → CC6Letter)
    (S : Finset (CC6WordVertex W)) (i : Fin k) (hi : ∀ x ∈ S, x.1 ≠ i) :
    cc6BlockPart W i S = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  exact hi _ ((cc6BlockPart_mem W i S v).mp hv) rfl

theorem cc6_strip1_shore_card {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (start : Fin (k - 1 + 1)) (S : Finset (CC6WordVertex W))
    (hS : S ⊆ (cc6SmallCutComposition W).stripVertices start 1) :
    S.card = (cc6BlockPart W (cc6StripStart start) S).card := by
  rw [← cc6BlockPart_card_sum W S]
  apply Finset.sum_eq_single (cc6StripStart start)
  · intro j _ hj
    rw [cc6_blockPart_empty_outside W S j (fun x hx he =>
      hj (he.symm.trans (cc6_strip1_support W start (hS hx))))]
    simp
  · simp

theorem cc6_strip2_shore_card {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (hk : 3 ≤ k)
    (start : Fin (k - 1 + 1)) (S : Finset (CC6WordVertex W))
    (hS : S ⊆ (cc6SmallCutComposition W).stripVertices start 2) :
    S.card = (cc6BlockPart W (cc6StripStart start) S).card +
      (cc6BlockPart W (cc6StripStart start + 1) S).card := by
  let i := cc6StripStart start
  have hne : i ≠ i + 1 := by
    intro h
    have h01 : (0 : Fin k) = 1 := add_left_cancel (a := i) (by simpa using h)
    have hv := congrArg Fin.val h01
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv
    omega
  rw [← cc6BlockPart_card_sum W S,
    ← Finset.sum_subset (Finset.subset_univ ({i, i + 1} : Finset (Fin k))), Finset.sum_pair hne]
  intro j _ hj
  rw [cc6_blockPart_empty_outside W S j (fun x hx he => hj (by
    rcases cc6_strip2_support W hk start (hS hx) with hi | hi
    · exact Finset.mem_insert.mpr (Or.inl (he.symm.trans hi))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (he.symm.trans hi)))))]
  simp

private theorem cc6_laneSum_eq_crossing {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (S : Finset (CC6WordVertex W)) (i : Fin k) :
    (∑ j : Fin 3, if cc6JunctionCutBit W S i j then 1 else 0) =
      cc6ConnectorCrossing (cc6Right (W i)) (cc6Left (W (i + 1)))
        (cc6BlockPart W i S) (cc6BlockPart W (i + 1) S) := by
  let f := cc6JunctionCutBit W S i
  have h := (List.nodup_finRange 3).card_eq_countP (P := fun j => f j = true)
  rw [List.toFinset_finRange, Finset.card_filter] at h
  have hf : (fun j => decide (f j = true)) = f := by
    funext j
    cases f j <;> decide
  rw [hf] at h
  rw [show (∑ j : Fin 3, if cc6JunctionCutBit W S i j then 1 else 0) = _ from h]
  apply List.countP_congr
  intro j _
  simp [f, cc6JunctionCutBit, cc6BlockPart_mem]

private theorem cc6_strip_bounds_at {k : Nat} [NeZero k] (i : Fin k) (hk : 3 ≤ k) :
    i - 1 ≠ i ∧ i ≠ i + 1 ∧ i - 1 ≠ i + 1 := by
  have h01 : (0 : Fin k) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply h01
    apply add_left_cancel (a := i)
    calc
      i + 0 = i - 1 + 1 := (add_zero i).trans (sub_add_cancel i 1).symm
      _ = i + 1 := congrArg (· + 1) h
  · intro h
    exact h01 (add_left_cancel (a := i) (by simpa using h))
  · intro h
    have hh := congrArg (· + (1 : Fin k)) h
    have h02 : (0 : Fin k) = 1 + 1 := by
      apply add_left_cancel (a := i)
      calc
        i + 0 = i - 1 + 1 := (add_zero i).trans (sub_add_cancel i 1).symm
        _ = i + 1 + 1 := hh
        _ = i + (1 + 1) := add_assoc i 1 1
    have hv := congrArg Fin.val h02
    rw [Fin.val_zero, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < k)] at hv
    omega

private theorem cc6_connectorCrossing_empty_left {n m : Nat} (a : Fin 3 → Fin n) (b : Fin 3 → Fin m)
    (T : Finset (Fin m)) : cc6ConnectorCrossing a b ∅ T = cc6ConnectorSelected b T := by
  simp [cc6ConnectorCrossing, cc6ConnectorSelected]

private theorem cc6_connectorCrossing_empty_right {n m : Nat} (a : Fin 3 → Fin n) (b : Fin 3 → Fin m)
    (S : Finset (Fin n)) : cc6ConnectorCrossing a b S ∅ = cc6ConnectorSelected a S := by
  simp [cc6ConnectorCrossing, cc6ConnectorSelected]

/-- Restrict the global boundary count to the one block and its two outer junctions. -/
theorem cc6_strip1_boundary_card_of_sum {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (hk : 3 ≤ k) (start : Fin (k - 1 + 1)) (S : Finset (CC6WordVertex W))
    (hS : S ⊆ (cc6SmallCutComposition W).stripVertices start 1)
    (hboundary : ((cc6WordGraph W).edgeBoundary S).card =
      (∑ i : Fin k, ((cc6PoleGraph (W i)).edgeBoundary (cc6BlockPart W i S)).card) +
      ∑ i : Fin k, ∑ j : Fin 3, if cc6JunctionCutBit W S i j then 1 else 0) :
    let i := cc6StripStart start
    ((cc6WordGraph W).edgeBoundary S).card =
      cc6TemplateBoundary (cc6OneCutLinks (W i) false) (cc6OneCutOwners (W i) false)
        (cc6BlockPart W i S) := by
  let i := cc6StripStart start
  change _ = cc6TemplateBoundary (cc6OneCutLinks (W i) false) (cc6OneCutOwners (W i) false) _
  have hdis := cc6_strip_bounds_at i hk
  have hempty (j : Fin k) (hj : j ≠ i) : cc6BlockPart W j S = ∅ :=
    cc6_blockPart_empty_outside W S j (fun x hx he =>
      hj (he.symm.trans (cc6_strip1_support W start (hS hx))))
  rw [hboundary, cc6_one_template_boundary]
  have hI : (∑ j : Fin k, ((cc6PoleGraph (W j)).edgeBoundary (cc6BlockPart W j S)).card) =
      ((cc6PoleGraph (W i)).edgeBoundary (cc6BlockPart W i S)).card := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      rw [hempty j hj]
      simp [SimpleGraph.edgeBoundary]
    · simp
  have hJ : (∑ j : Fin k, ∑ lane : Fin 3, if cc6JunctionCutBit W S j lane then 1 else 0) =
      (∑ j ∈ ({i - 1, i} : Finset (Fin k)),
        ∑ lane : Fin 3, if cc6JunctionCutBit W S j lane then 1 else 0) := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro j _ hj
    have hj0 : j ≠ i := fun he => hj (by simp [he])
    have hj1 : j + 1 ≠ i := fun he => hj (by simp [eq_sub_of_add_eq he])
    rw [cc6_laneSum_eq_crossing, hempty j hj0, hempty (j + 1) hj1]
    simp [cc6ConnectorCrossing]
  rw [hI, hJ, Finset.sum_pair hdis.1, cc6_laneSum_eq_crossing, cc6_laneSum_eq_crossing]
  rw [show i - 1 + 1 = i from sub_add_cancel i 1]
  simp [hempty (i - 1) hdis.1, hempty (i + 1) hdis.2.1.symm,
    cc6_connectorCrossing_empty_left, cc6_connectorCrossing_empty_right]
  rfl

/-!
For `cc6_strip2_boundary_card`, use the same proof with internal support `{i,i+1}`
and junction support `{i-1,i,i+1}`. `cc6_strip_bounds_at` gives pairwise distinctness.
The middle junction keeps both pullbacks. The two outer junctions reduce using
`cc6_connectorCrossing_empty_left/right`. `cc6_two_template_boundary` then gives
the required finite template boundary exactly, also when the strip wraps.
-/

end SnarkBounds.DefectRatio
