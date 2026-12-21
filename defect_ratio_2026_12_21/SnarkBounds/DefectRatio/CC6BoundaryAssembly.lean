module

public import SnarkBounds.DefectRatio.CC6StripSupport
public import SnarkBounds.DefectRatio.CC6ClosureBoundary
public import SnarkBounds.DefectRatio.CC6CutAssembly

@[expose] public section

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

variable {k : Nat} [NeZero k]

/-- Cast from the word index to the index of the composition. -/
def cc6JCast (k : Nat) [NeZero k] : Fin k → Fin (k - 1 + 1) :=
  Fin.cast (Nat.sub_add_cancel (NeZero.pos k)).symm

theorem cc6_cast_succ (k : Nat) [NeZero k] (x : Fin k) :
    Fin.cast (Nat.sub_add_cancel (NeZero.pos k)) (cc6JCast k x + 1) = x + 1 := by
  ext
  simp [cc6JCast, Fin.val_add]
  congr 1
  exact Nat.sub_add_cancel (NeZero.pos k)

/-- The ordered junction edge at position `i` and lane `j`. -/
def cc6JunctionEdge {W : Fin k → CC6Letter} (i : Fin k) (j : Fin 3) :
    Sym2 (CC6WordVertex W) :=
  s((⟨i, cc6Right (W i) j⟩ : CC6WordVertex W), ⟨i + 1, cc6Left (W (i + 1)) j⟩)

theorem cc6_junctionEdge_eq (W : Fin k → CC6Letter) (i : Fin k) (j : Fin 3) :
    cc6JunctionEdge (W := W) i j =
      (cc6SmallCutComposition W).junctionEdge (cc6JCast k i, j) := by
  unfold cc6JunctionEdge SnarkBounds.SmallCutComposition.junctionEdge
  dsimp only [cc6SmallCutComposition]
  have hi : Fin.cast (Nat.sub_add_cancel (NeZero.pos k)) (cc6JCast k i) = i := by
    ext; simp [cc6JCast]
  rw [hi, cc6_cast_succ]

theorem cc6_junctionEdge_injective (W : Fin k → CC6Letter) :
    Function.Injective (fun p : Fin k × Fin 3 => cc6JunctionEdge (W := W) p.1 p.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [cc6_junctionEdge_eq] at h
  have hp := (cc6SmallCutComposition W).junction_injective h
  have hi : cc6JCast k i = cc6JCast k i' := congrArg Prod.fst hp
  have hi' : i = i' := by
    have := congrArg (Fin.cast (Nat.sub_add_cancel (NeZero.pos k))) hi
    simpa [cc6JCast] using this
  subst hi'
  exact Prod.ext rfl (Prod.mk.inj hp).2

/-- Embedding of a pole edge of block `i` into the ambient word graph. -/
def cc6PoleEdgeEmb {W : Fin k → CC6Letter} (i : Fin k) :
    Sym2 (Fin (cc6PoleSize (W i))) → Sym2 (CC6WordVertex W) :=
  Sym2.map (fun v => (⟨i, v⟩ : CC6WordVertex W))

omit [NeZero k] in
theorem cc6PoleEdgeEmb_injective (W : Fin k → CC6Letter) (i : Fin k) :
    Function.Injective (cc6PoleEdgeEmb (W := W) i) :=
  Sym2.map.injective (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)

omit [NeZero k] in
theorem cc6_emb_fst {W : Fin k → CC6Letter} {i : Fin k} {a : Sym2 (Fin (cc6PoleSize (W i)))}
    {w : CC6WordVertex W} (hw : w ∈ cc6PoleEdgeEmb (W := W) i a) : w.1 = i := by
  obtain ⟨c, _, rfl⟩ := Sym2.mem_map.mp hw
  rfl

omit [NeZero k] in
theorem cc6_sigma_pair_eq {W : Fin k → CC6Letter} {a b : Fin k}
    {x : Fin (cc6PoleSize (W a))} {y : Fin (cc6PoleSize (W b))}
    (h : (⟨a, x⟩ : CC6WordVertex W) = ⟨b, y⟩) : ∃ hab : a = b, x = hab ▸ y := by
  cases h
  exact ⟨rfl, rfl⟩

omit [NeZero k] in
theorem cc6_not_adj_right_transport {W : Fin k → CC6Letter} {i j : Fin k} (hij : i = j)
    (l1 l2 : Fin 3) :
    ¬ (cc6PoleGraph (W i)).Adj (cc6Right (W i) l1) (hij ▸ cc6Left (W j) l2) := by
  subst hij
  exact fun h => cc6CutPoleNotAdjLR (W i) l2 l1 h.symm

/-- A pole edge of block `i` is never a junction edge. -/
theorem cc6_pole_edge_ne_junction {W : Fin k → CC6Letter} (i p : Fin k)
    (x y : Fin (cc6PoleSize (W i))) (hadj : (cc6PoleGraph (W i)).Adj x y) (j : Fin 3) :
    s((⟨i, x⟩ : CC6WordVertex W), ⟨i, y⟩) ≠ cc6JunctionEdge (W := W) p j := by
  intro h
  unfold cc6JunctionEdge at h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hp, hx⟩ := cc6_sigma_pair_eq h1
    obtain ⟨hq, hy⟩ := cc6_sigma_pair_eq h2
    subst hp
    subst hx
    subst hy
    exact cc6_not_adj_right_transport hq j j hadj
  · obtain ⟨hq, hx⟩ := cc6_sigma_pair_eq h1
    obtain ⟨hp, hy⟩ := cc6_sigma_pair_eq h2
    subst hp
    subst hx
    subst hy
    exact cc6_not_adj_right_transport hq j j hadj.symm

theorem cc6_decide_bne_iff {α : Type*} [DecidableEq α] (S : Finset α) (a b : α) :
    (decide (a ∈ S) != decide (b ∈ S)) = true ↔ ((a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S)) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]

/-- Pole boundary of block `i`, transported to the ambient vertex type. -/
def cc6PoleBdEdges (W : Fin k → CC6Letter) (S : Finset (CC6WordVertex W)) (i : Fin k) :
    Finset (Sym2 (CC6WordVertex W)) :=
  ((cc6PoleGraph (W i)).edgeBoundary (cc6BlockPart W i S)).image (cc6PoleEdgeEmb (W := W) i)

/-- Junction edges whose cut bit is true. -/
def cc6JunctionBdEdges (W : Fin k → CC6Letter) (S : Finset (CC6WordVertex W)) :
    Finset (Sym2 (CC6WordVertex W)) :=
  (univ.filter (fun p : Fin k × Fin 3 => cc6JunctionCutBit W S p.1 p.2 = true)).image
    (fun p => cc6JunctionEdge (W := W) p.1 p.2)

theorem cc6_edgeBoundary_eq_union (W : Fin k → CC6Letter) (S : Finset (CC6WordVertex W)) :
    (cc6WordGraph W).edgeBoundary S =
      univ.biUnion (cc6PoleBdEdges W S) ∪ cc6JunctionBdEdges W S := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ u v =>
  rw [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · intro hb
    obtain ⟨hadj, hcross⟩ := (SnarkBounds.pair_mem_boundary_iff_adj _ S u v).mp hb
    rcases (cc6WordGraph_adj_iff W u v).mp hadj with ⟨h, hpole⟩ | ⟨p, j, hcase⟩
    · obtain ⟨i, x⟩ := u
      obtain ⟨i', y⟩ := v
      obtain rfl : i = i' := h
      left
      refine ⟨i, Finset.mem_univ _, ?_⟩
      unfold cc6PoleBdEdges
      refine Finset.mem_image.mpr ⟨s(x, y), ?_, rfl⟩
      rw [SnarkBounds.pair_mem_boundary_iff_adj]
      refine ⟨hpole, ?_⟩
      simpa only [cc6BlockPart_mem] using hcross
    · right
      unfold cc6JunctionBdEdges
      rw [Finset.mem_image]
      have hcut : cc6JunctionCutBit W S p j = true := by
        rw [cc6JunctionCutBit_eq_true_iff]
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (cc6_decide_bne_iff S _ _).mpr hcross
        · exact (cc6_decide_bne_iff S _ _).mpr (Or.comm.mp hcross)
      refine ⟨(p, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut⟩, ?_⟩
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
  · intro hm
    rcases hm with ⟨i, _, hi⟩ | hY
    · unfold cc6PoleBdEdges at hi
      obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hi
      induction a using Sym2.ind with
      | _ x y =>
      rw [SnarkBounds.pair_mem_boundary_iff_adj] at ha
      obtain ⟨hpole, hcross⟩ := ha
      simp only [cc6PoleEdgeEmb, Sym2.map_mk] at hae
      have hG : (cc6WordGraph W).Adj ⟨i, x⟩ ⟨i, y⟩ :=
        (cc6WordGraph_adj_iff W _ _).mpr (Or.inl ⟨rfl, hpole⟩)
      have hC : ((⟨i, x⟩ : CC6WordVertex W) ∈ S ∧ (⟨i, y⟩ : CC6WordVertex W) ∉ S) ∨
          ((⟨i, y⟩ : CC6WordVertex W) ∈ S ∧ (⟨i, x⟩ : CC6WordVertex W) ∉ S) := by
        simpa only [cc6BlockPart_mem] using hcross
      rcases Sym2.eq_iff.mp hae with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (SnarkBounds.pair_mem_boundary_iff_adj _ S _ _).mpr ⟨hG, hC⟩
      · exact (SnarkBounds.pair_mem_boundary_iff_adj _ S _ _).mpr ⟨hG.symm, Or.comm.mp hC⟩
    · unfold cc6JunctionBdEdges at hY
      obtain ⟨⟨p, j⟩, hp, hpe⟩ := Finset.mem_image.mp hY
      have hcut : cc6JunctionCutBit W S p j = true := (Finset.mem_filter.mp hp).2
      rw [cc6JunctionCutBit_eq_true_iff, cc6_decide_bne_iff] at hcut
      have hG : (cc6WordGraph W).Adj (⟨p, cc6Right (W p) j⟩ : CC6WordVertex W)
          ⟨p + 1, cc6Left (W (p + 1)) j⟩ :=
        (cc6WordGraph_adj_iff W _ _).mpr (Or.inr ⟨p, j, Or.inl ⟨rfl, rfl⟩⟩)
      unfold cc6JunctionEdge at hpe
      dsimp only at hpe
      rcases Sym2.eq_iff.mp hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (SnarkBounds.pair_mem_boundary_iff_adj _ S _ _).mpr ⟨hG, hcut⟩
      · exact (SnarkBounds.pair_mem_boundary_iff_adj _ S _ _).mpr ⟨hG.symm, Or.comm.mp hcut⟩

omit [NeZero k] in
theorem cc6_card_poleBd (W : Fin k → CC6Letter) (S : Finset (CC6WordVertex W)) (i : Fin k) :
    (cc6PoleBdEdges W S i).card =
      ((cc6PoleGraph (W i)).edgeBoundary (cc6BlockPart W i S)).card :=
  Finset.card_image_of_injective _ (cc6PoleEdgeEmb_injective W i)

omit [NeZero k] in
theorem cc6_poleBd_pairwiseDisjoint (W : Fin k → CC6Letter) (S : Finset (CC6WordVertex W)) :
    (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (cc6PoleBdEdges W S) := by
  intro i _ j _ hij
  show Disjoint (cc6PoleBdEdges W S i) (cc6PoleBdEdges W S j)
  unfold cc6PoleBdEdges
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he1
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp he2
  induction a using Sym2.ind with
  | _ x y =>
  have hw : (⟨i, x⟩ : CC6WordVertex W) ∈ cc6PoleEdgeEmb (W := W) i s(x, y) :=
    Sym2.mem_map.mpr ⟨x, Sym2.mem_mk_left x y, rfl⟩
  rw [← hb] at hw
  exact hij (cc6_emb_fst hw)

theorem cc6_card_junctionBd (W : Fin k → CC6Letter) (S : Finset (CC6WordVertex W)) :
    (cc6JunctionBdEdges W S).card =
      ∑ i : Fin k, ∑ j : Fin 3, if cc6JunctionCutBit W S i j then 1 else 0 := by
  unfold cc6JunctionBdEdges
  rw [Finset.card_image_of_injective _ (cc6_junctionEdge_injective W), Finset.card_filter,
    Fintype.sum_prod_type]

theorem cc6_poleBd_junction_disjoint (W : Fin k → CC6Letter) (S : Finset (CC6WordVertex W)) :
    Disjoint (univ.biUnion (cc6PoleBdEdges W S)) (cc6JunctionBdEdges W S) := by
  rw [Finset.disjoint_left]
  intro e hX hY
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hX
  unfold cc6PoleBdEdges at hi
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  unfold cc6JunctionBdEdges at hY
  obtain ⟨⟨p, j⟩, _, hpe⟩ := Finset.mem_image.mp hY
  induction a using Sym2.ind with
  | _ x y =>
  rw [SnarkBounds.pair_mem_boundary_iff_adj] at ha
  simp only [cc6PoleEdgeEmb, Sym2.map_mk] at hpe
  exact cc6_pole_edge_ne_junction i p x y ha.1 j hpe.symm

/-- The boundary of every shore of the circular word graph splits into pole boundaries and
junction edges. The junction edges are counted by their cut bits, for every `k >= 1`. -/
theorem cc6_edgeBoundary_card_partition (W : Fin k → CC6Letter) (S : Finset (CC6WordVertex W)) :
    ((cc6WordGraph W).edgeBoundary S).card =
      (∑ i : Fin k, ((cc6PoleGraph (W i)).edgeBoundary (cc6BlockPart W i S)).card) +
        ∑ i : Fin k, ∑ j : Fin 3, if cc6JunctionCutBit W S i j then 1 else 0 := by
  rw [cc6_edgeBoundary_eq_union, Finset.card_union_of_disjoint (cc6_poleBd_junction_disjoint W S),
    Finset.card_biUnion (cc6_poleBd_pairwiseDisjoint W S), cc6_card_junctionBd]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => cc6_card_poleBd W S i)

/-- Lane sum of the junction cut bits at position `i`, as a crossing count of its blocks. -/
theorem cc6_k5_laneSum_eq_crossing (W : Fin k → CC6Letter) (S : Finset (CC6WordVertex W))
    (i : Fin k) :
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

theorem cc6_k5_lane_sum_of_left_empty (W : Fin k → CC6Letter) (S : Finset (CC6WordVertex W))
    (j i' : Fin k) (hj : j + 1 = i') (hempty : cc6BlockPart W j S = ∅) :
    (∑ lane : Fin 3, if cc6JunctionCutBit W S j lane then 1 else 0) =
      cc6ConnectorSelected (cc6Left (W i')) (cc6BlockPart W i' S) := by
  subst hj
  rw [cc6_k5_laneSum_eq_crossing, hempty]
  simp [cc6ConnectorCrossing, cc6ConnectorSelected]

theorem cc6_k5_lane_sum_of_right_empty (W : Fin k → CC6Letter) (S : Finset (CC6WordVertex W))
    (j : Fin k) (hempty : cc6BlockPart W (j + 1) S = ∅) :
    (∑ lane : Fin 3, if cc6JunctionCutBit W S j lane then 1 else 0) =
      cc6ConnectorSelected (cc6Right (W j)) (cc6BlockPart W j S) := by
  rw [cc6_k5_laneSum_eq_crossing, hempty]
  simp [cc6ConnectorCrossing, cc6ConnectorSelected]

theorem cc6_k5_lane_sum_zero (W : Fin k → CC6Letter) (S : Finset (CC6WordVertex W))
    (j : Fin k) (h1 : cc6BlockPart W j S = ∅) (h2 : cc6BlockPart W (j + 1) S = ∅) :
    (∑ lane : Fin 3, if cc6JunctionCutBit W S j lane then 1 else 0) = 0 := by
  rw [cc6_k5_laneSum_eq_crossing, h1, h2]
  simp [cc6ConnectorCrossing]

omit [NeZero k] in
/-- Sum over `Fin k` of a function supported in `T`. -/
theorem cc6_k5_sum_eq_of_support {β : Type*} [AddCommMonoid β] (f : Fin k → β)
    (T : Finset (Fin k)) (h : ∀ j, j ∉ T → f j = 0) :
    ∑ j, f j = ∑ j ∈ T, f j :=
  (Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => h j hj)).symm

theorem cc6_k5_one_ne_zero (hk : 2 ≤ k) : (1 : Fin k) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

theorem cc6_k5_two_ne_zero (hk : 3 ≤ k) : (1 + 1 : Fin k) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < k),
    Nat.mod_eq_of_lt (by omega : 1 + 1 < k)] at hv
  omega

/-- Boundary of a strip of length two, in the template form. -/
theorem cc6_strip2_boundary_card (W : Fin k → CC6Letter) (hk : 3 ≤ k) (start : Fin (k - 1 + 1))
    (S : Finset (CC6WordVertex W))
    (hS : S ⊆ (cc6SmallCutComposition W).stripVertices start 2) :
    ((cc6WordGraph W).edgeBoundary S).card =
      cc6TemplateBoundary (cc6TwoCutLinks (W (cc6StripStart start)) (W (cc6StripStart start + 1)) false)
        (cc6TwoCutOwners (W (cc6StripStart start)) (W (cc6StripStart start + 1)) false)
        (cc6TwoCutShore (cc6BlockPart W (cc6StripStart start) S)
          (cc6BlockPart W (cc6StripStart start + 1) S)) := by
  have hsupp : ∀ x ∈ S, x.1 = cc6StripStart start ∨ x.1 = cc6StripStart start + 1 :=
    fun x hx => cc6_strip2_support W hk start (hS hx)
  generalize cc6StripStart start = i at hsupp ⊢
  have hk2 : 2 ≤ k := by omega
  have hne : i ≠ i + 1 := by
    intro h
    apply cc6_k5_one_ne_zero hk2
    have h' := congrArg (fun x => x - i) h
    simpa using h'.symm
  have hA1 : i - 1 ≠ i := by
    intro h
    apply cc6_k5_one_ne_zero hk2
    have h' := congrArg (fun x => x + 1) h
    simp only [sub_add_cancel] at h'
    have h'' := congrArg (fun x => x - i) h'
    simpa using h''.symm
  have hA2 : i - 1 ≠ i + 1 := by
    intro h
    apply cc6_k5_two_ne_zero hk
    have h' := congrArg (fun x => x + 1) h
    simp only [sub_add_cancel] at h'
    have h'' := congrArg (fun x => x - i) h'
    simpa [add_assoc] using h''.symm
  have hB1 : i + 1 + 1 ≠ i := by
    intro h
    apply cc6_k5_two_ne_zero hk
    have h' := congrArg (fun x => x - i) h
    simpa [add_assoc] using h'
  have hB2 : i + 1 + 1 ≠ i + 1 := by
    intro h
    apply cc6_k5_one_ne_zero hk2
    have h' := congrArg (fun x => x - (i + 1)) h
    simpa using h'
  have hT : ∀ j : Fin k, j ≠ i → j ≠ i + 1 → cc6BlockPart W j S = ∅ := by
    intro j h0 h1
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    rcases hsupp _ ((cc6BlockPart_mem W j S v).mp hv) with h | h
    · exact h0 h
    · exact h1 h
  have hz : ∀ j : Fin k, j ∉ ({i, i + 1} : Finset (Fin k)) →
      ((cc6PoleGraph (W j)).edgeBoundary (cc6BlockPart W j S)).card = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [hT j hj.1 hj.2]
    simp [SimpleGraph.edgeBoundary]
  have hpole : (∑ j : Fin k, ((cc6PoleGraph (W j)).edgeBoundary (cc6BlockPart W j S)).card) =
      ((cc6PoleGraph (W i)).edgeBoundary (cc6BlockPart W i S)).card +
        ((cc6PoleGraph (W (i + 1))).edgeBoundary (cc6BlockPart W (i + 1) S)).card := by
    rw [cc6_k5_sum_eq_of_support _ _ hz, Finset.sum_pair hne]
  have hjz : ∀ j : Fin k, j ∉ ({i - 1, i, i + 1} : Finset (Fin k)) →
      (∑ lane : Fin 3, if cc6JunctionCutBit W S j lane then 1 else 0) = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    apply cc6_k5_lane_sum_zero W S j (hT j hj.2.1 hj.2.2)
    apply hT (j + 1)
    · intro h
      exact hj.1 (eq_sub_of_add_eq h)
    · intro h
      exact hj.2.1 (add_right_cancel h)
  have hA : i - 1 ∉ ({i, i + 1} : Finset (Fin k)) := by
    simp [hA1, hA2]
  rw [cc6_edgeBoundary_card_partition, hpole,
    cc6_k5_sum_eq_of_support _ _ hjz, Finset.sum_insert hA, Finset.sum_pair hne]
  rw [cc6_k5_lane_sum_of_left_empty W S (i - 1) i (sub_add_cancel i 1) (hT (i - 1) hA1 hA2),
    cc6_k5_laneSum_eq_crossing W S i,
    cc6_k5_lane_sum_of_right_empty W S (i + 1) (hT (i + 1 + 1) hB1 hB2),
    cc6_two_template_boundary]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- The boundary of a one-block strip, in the template form. -/
theorem cc6_strip1_boundary_card (W : Fin k → CC6Letter) (hk : 3 ≤ k) (start : Fin (k - 1 + 1))
    (S : Finset (CC6WordVertex W))
    (hS : S ⊆ (cc6SmallCutComposition W).stripVertices start 1) :
    ((cc6WordGraph W).edgeBoundary S).card =
      cc6TemplateBoundary (cc6OneCutLinks (W (cc6StripStart start)) false)
        (cc6OneCutOwners (W (cc6StripStart start)) false)
        (cc6BlockPart W (cc6StripStart start) S) :=
  cc6_strip1_boundary_card_of_sum W hk start S hS (cc6_edgeBoundary_card_partition W S)

/-- Template bound for one-block strips: every shore of at least six vertices of a
single pole has at least six crossing links and selected dangling edges. -/
def CC6Strip1TemplateBound : Prop :=
  ∀ (L : CC6Letter) (T : Finset (Fin (cc6PoleSize L))), 6 ≤ T.card →
    6 ≤ cc6TemplateBoundary (cc6OneCutLinks L false) (cc6OneCutOwners L false) T

/-- Template bound for two-block strips, over all shores of total size at least six. -/
def CC6Strip2TemplateBound : Prop :=
  ∀ (L R : CC6Letter) (S : Finset (Fin (cc6PoleSize L + cc6PoleSize R))), 6 ≤ S.card →
    6 ≤ cc6TemplateBoundary (cc6TwoCutLinks L R false) (cc6TwoCutOwners L R false) S

/-- Template bound for one-block closures, with both shore and complement of size six. -/
def CC6Closure1TemplateBound : Prop :=
  ∀ (L : CC6Letter) (T : Finset (Fin (cc6PoleSize L))), 6 ≤ T.card → 6 ≤ (univ \ T).card →
    6 ≤ cc6TemplateBoundary (cc6OneCutLinks L true) (cc6OneCutOwners L true) T

/-- Template bound for two-block closures, with both shore and complement of size six. -/
def CC6Closure2TemplateBound : Prop :=
  ∀ (L R : CC6Letter) (S : Finset (Fin (cc6PoleSize L + cc6PoleSize R))), 6 ≤ S.card →
    6 ≤ (univ \ S).card →
      6 ≤ cc6TemplateBoundary (cc6TwoCutLinks L R true) (cc6TwoCutOwners L R true) S

/-- The four template bounds give the strip hypothesis of `cc6_cyclicallyAtLeast_of_local_bounds`. -/
theorem cc6_hstrip_of_template_bounds (W : Fin k → CC6Letter) (h1 : CC6Strip1TemplateBound)
    (h2 : CC6Strip2TemplateBound) :
    3 ≤ k → ∀ (start : Fin (k - 1 + 1)) (len : Nat),
      0 < len → len ≤ 2 → ∀ S : Finset (CC6WordVertex W),
      S ⊆ (cc6SmallCutComposition W).stripVertices start len → 6 ≤ S.card →
      6 ≤ ((cc6SmallCutComposition W).stripBoundary start len S).card := by
  intro hk start len hlen hlen2 S hS hcard
  rw [SnarkBounds.SmallCutComposition.stripBoundary_eq _ start len S hS]
  obtain rfl | rfl : len = 1 ∨ len = 2 := by omega
  · rw [cc6_strip1_boundary_card W hk start S hS]
    rw [cc6_strip1_shore_card W start S hS] at hcard
    exact h1 _ _ hcard
  · rw [cc6_strip2_boundary_card W hk start S hS]
    refine h2 _ _ _ ?_
    rw [cc6TwoCutShore_card, ← cc6_strip2_shore_card W hk start S hS]
    exact hcard

/-- The two closure template bounds give the closure hypothesis of
`cc6_cyclicallyAtLeast_of_local_bounds`. -/
theorem cc6_hclosure_of_template_bounds (W : Fin k → CC6Letter) (h1 : CC6Closure1TemplateBound)
    (h2 : CC6Closure2TemplateBound) :
    k ≤ 2 → ∀ S : Finset (CC6WordVertex W), 6 ≤ S.card → 6 ≤ (univ \ S).card →
      6 ≤ ((cc6WordGraph W).edgeBoundary S).card := by
  intro hk S hS hS'
  have hk0 : 0 < k := NeZero.pos k
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · rw [cc6_closure1_boundary_card S (cc6_edgeBoundary_card_partition W S)]
    refine h1 _ _ ?_ ?_
    · rw [cc6_closure1_shore_card]
      exact hS
    · rw [cc6_closure1_complement_card]
      exact hS'
  · rw [cc6_closure2_boundary_card S (cc6_edgeBoundary_card_partition W S)]
    refine h2 _ _ _ ?_ ?_
    · rw [cc6_closure2_shore_card]
      exact hS
    · rw [cc6_closure2_complement_card]
      exact hS'

end SnarkBounds.DefectRatio
