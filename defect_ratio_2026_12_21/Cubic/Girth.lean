module
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Cubic

/-! A small proof-producing interface for checking girth at least five.

The checker records the root, its neighbours, and the second neighbours
reached without immediately returning to the root.  Nodup therefore rules out
both a short return through one neighbour (a triangle) and a collision through
two distinct neighbours (a quadrangle).
-/

/-- The root, its neighbours, and the second neighbours reached without returning to the root. -/
def radiusTwoEndpoints {V : Type*} [DecidableEq V]
    (ns : V → List V) (v : V) : List V :=
  v :: (ns v ++ (ns v).flatMap (fun u => (ns u).filter (fun w => w != v)))

/-- The check that every listed vertex has a nodup radius-two list. -/
def girthFiveCheck {V : Type*} [DecidableEq V]
    (vertices : List V) (ns : V → List V) : Bool :=
  vertices.all (fun v => decide (radiusTwoEndpoints ns v).Nodup)

/-- Two distinct members of a pairwise-related list are related in one of the two orders. -/
lemma pairwise_mem_or {V : Type*} {R : V → V → Prop}
    {l : List V} {a b : V} (h : l.Pairwise R)
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  induction l generalizing a b with
  | nil => simp at ha
  | cons x xs ih =>
      rw [List.pairwise_cons] at h
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact False.elim (hab rfl)
        · exact Or.inl (h.1 _ hb)
      · rcases hb with rfl | hb
        · exact Or.inr (h.1 _ ha)
        · exact ih h.2 ha hb hab

/-- A passing check makes the radius-two list of each listed vertex nodup. -/
lemma radiusTwo_nodup_of_check {V : Type*} [DecidableEq V]
    {vertices : List V} {ns : V → List V}
    (hcheck : girthFiveCheck vertices ns = true) {v : V}
    (hv : v ∈ vertices) : (radiusTwoEndpoints ns v).Nodup := by
  exact of_decide_eq_true ((List.all_eq_true.mp hcheck) v hv)

/-- A passing check rules out triangles, given that the neighbour lists contain all adjacencies. -/
theorem girthFiveCheck_no_triangle_of_adj_imp_mem {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {vertices : List V} {ns : V → List V}
    (hcover : ∀ v, v ∈ vertices)
    (hns : ∀ v w, G.Adj v w → w ∈ ns v)
    (hcheck : girthFiveCheck vertices ns = true) :
    ¬ (∃ x y z,
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) := by
  rintro ⟨x, y, z, hxy, hyz, hzx, hxyG, hyzG, hzxG⟩
  have hx := radiusTwo_nodup_of_check hcheck (hcover x)
  have hy_ns : y ∈ ns x := hns x y hxyG
  have hz_ns : z ∈ ns x := hns x z (G.adj_symm hzxG)
  have hz_y : z ∈ ns y := hns y z hyzG
  have hz_ne : z ≠ x := hzx
  have hz_flat : z ∈ (ns x).flatMap (fun u => (ns u).filter (fun w => w != x)) := by
    rw [List.mem_flatMap]
    exact ⟨y, hy_ns, List.mem_filter.mpr ⟨hz_y, by simp [hz_ne]⟩⟩
  have htail := (List.nodup_cons.mp hx).2
  exact (List.nodup_append.mp htail).2.2 z hz_ns z hz_flat rfl

/-- A passing check rules out quadrangles, given that the neighbour lists contain all adjacencies. -/
theorem girthFiveCheck_no_quadrangle_of_adj_imp_mem {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {vertices : List V} {ns : V → List V}
    (hcover : ∀ v, v ∈ vertices)
    (hns : ∀ v w, G.Adj v w → w ∈ ns v)
    (hcheck : girthFiveCheck vertices ns = true) :
    ¬ (∃ a b c d,
      ([a, b, c, d] : List V).Nodup ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) := by
  rintro ⟨a, b, c, d, hnodup, habG, hbcG, hcdG, hdaG⟩
  have ha := radiusTwo_nodup_of_check hcheck (hcover a)
  have hb_ns : b ∈ ns a := hns a b habG
  have hd_ns : d ∈ ns a := hns a d (G.adj_symm hdaG)
  have hnodup' :
      (¬a = b ∧ ¬a = c ∧ ¬a = d) ∧ (¬b = c ∧ ¬b = d) ∧ ¬c = d := by
    simpa [List.nodup_cons] using hnodup
  have hneac : a ≠ c := by
    exact hnodup'.1.2.1
  have hnebd : b ≠ d := by
    exact hnodup'.2.1.2
  have htail := (List.nodup_cons.mp ha).2
  have hflat := (List.nodup_append.mp htail).2.1
  have hflatPair := (List.nodup_flatMap.mp hflat).2
  have hc_b : c ∈ (ns b).filter (fun w => w != a) := by
    exact List.mem_filter.mpr ⟨hns b c hbcG, by simp [hneac.symm]⟩
  have hc_d : c ∈ (ns d).filter (fun w => w != a) := by
    exact List.mem_filter.mpr ⟨hns d c (G.adj_symm hcdG), by simp [hneac.symm]⟩
  rcases pairwise_mem_or hflatPair hb_ns hd_ns hnebd with habd | hbad
  · exact (List.disjoint_left.mp habd) hc_b hc_d
  · exact (List.disjoint_left.mp hbad) hc_d hc_b

private theorem cycle_three_raw {V : Type*} {G : SimpleGraph V} {v : V}
    {w : G.Walk v v} (hc : w.IsCycle) (hl : w.length = 3) :
    ∃ x y z,
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z x := by
  have mem0 : (0 : Nat) ∈ ({i | i ≤ w.length - 1} : Set Nat) := by rw [hl]; norm_num
  have mem1 : (1 : Nat) ∈ ({i | i ≤ w.length - 1} : Set Nat) := by rw [hl]; norm_num
  have mem2 : (2 : Nat) ∈ ({i | i ≤ w.length - 1} : Set Nat) := by rw [hl]; norm_num
  have h01 : w.getVert 0 ≠ w.getVert 1 := by
    intro hcon
    have hcontra := hc.getVert_injOn' mem0 mem1 hcon
    omega
  have h12 : w.getVert 1 ≠ w.getVert 2 := by
    intro hcon
    have hcontra := hc.getVert_injOn' mem1 mem2 hcon
    omega
  have h20 : w.getVert 2 ≠ w.getVert 0 := by
    intro hcon
    have hcontra := hc.getVert_injOn' mem2 mem0 hcon
    omega
  have hab : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
  have hbc : G.Adj (w.getVert 1) (w.getVert 2) := w.adj_getVert_succ (by omega)
  have h23 : G.Adj (w.getVert 2) (w.getVert 3) := w.adj_getVert_succ (by omega)
  have hL : w.getVert w.length = v := w.getVert_length
  have h0 : w.getVert 0 = v := w.getVert_zero
  have e30 : w.getVert 3 = w.getVert 0 := by
    rw [hl] at hL
    rw [hL, h0]
  have hca : G.Adj (w.getVert 2) (w.getVert 0) := by
    rw [e30] at h23
    exact h23
  exact ⟨w.getVert 0, w.getVert 1, w.getVert 2,
    h01, h12, h20, hab, hbc, hca⟩

private theorem cycle_four_raw {V : Type*} {G : SimpleGraph V} {v : V}
    {w : G.Walk v v} (hc : w.IsCycle) (hl : w.length = 4) :
    ∃ a b c d,
      ([a, b, c, d] : List V).Nodup ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  have mem0 : (0 : Nat) ∈ ({i | i ≤ w.length - 1} : Set Nat) := by rw [hl]; norm_num
  have mem1 : (1 : Nat) ∈ ({i | i ≤ w.length - 1} : Set Nat) := by rw [hl]; norm_num
  have mem2 : (2 : Nat) ∈ ({i | i ≤ w.length - 1} : Set Nat) := by rw [hl]; norm_num
  have mem3 : (3 : Nat) ∈ ({i | i ≤ w.length - 1} : Set Nat) := by rw [hl]; norm_num
  have h01 : w.getVert 0 ≠ w.getVert 1 := by
    intro hcon
    have hcontra := hc.getVert_injOn' mem0 mem1 hcon
    omega
  have h02 : w.getVert 0 ≠ w.getVert 2 := by
    intro hcon
    have hcontra := hc.getVert_injOn' mem0 mem2 hcon
    omega
  have h03 : w.getVert 0 ≠ w.getVert 3 := by
    intro hcon
    have hcontra := hc.getVert_injOn' mem0 mem3 hcon
    omega
  have h12 : w.getVert 1 ≠ w.getVert 2 := by
    intro hcon
    have hcontra := hc.getVert_injOn' mem1 mem2 hcon
    omega
  have h13 : w.getVert 1 ≠ w.getVert 3 := by
    intro hcon
    have hcontra := hc.getVert_injOn' mem1 mem3 hcon
    omega
  have h23 : w.getVert 2 ≠ w.getVert 3 := by
    intro hcon
    have hcontra := hc.getVert_injOn' mem2 mem3 hcon
    omega
  have hab : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
  have hbc : G.Adj (w.getVert 1) (w.getVert 2) := w.adj_getVert_succ (by omega)
  have hcd : G.Adj (w.getVert 2) (w.getVert 3) := w.adj_getVert_succ (by omega)
  have h34 : G.Adj (w.getVert 3) (w.getVert 4) := w.adj_getVert_succ (by omega)
  have hL : w.getVert w.length = v := w.getVert_length
  have h0 : w.getVert 0 = v := w.getVert_zero
  have e40 : w.getVert 4 = w.getVert 0 := by
    rw [hl] at hL
    rw [hL, h0]
  have hda : G.Adj (w.getVert 3) (w.getVert 0) := by
    rw [e40] at h34
    exact h34
  have hv1 : v ≠ w.getVert 1 := by
    intro h; exact h01 (h0.trans h)
  have hv2 : v ≠ w.getVert 2 := by
    intro h; exact h02 (h0.trans h)
  have hv3 : v ≠ w.getVert 3 := by
    intro h; exact h03 (h0.trans h)
  have hnod : ([w.getVert 0, w.getVert 1, w.getVert 2, w.getVert 3] : List V).Nodup := by
    simp [List.nodup_cons, hv1, hv2, hv3, h12, h13, h23]
  exact ⟨w.getVert 0, w.getVert 1, w.getVert 2, w.getVert 3,
    hnod, hab, hbc, hcd, hda⟩

/-- A passing check gives extended girth at least five, given that the neighbour lists contain all adjacencies. -/
theorem girthFiveCheck_egirth_ge_of_adj_imp_mem {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {vertices : List V} {ns : V → List V}
    (hcover : ∀ v, v ∈ vertices)
    (hns : ∀ v w, G.Adj v w → w ∈ ns v)
    (hcheck : girthFiveCheck vertices ns = true) :
    (5 : ℕ∞) ≤ G.egirth := by
  rw [SimpleGraph.le_egirth]
  intro v w hw
  have hnot3 := girthFiveCheck_no_triangle_of_adj_imp_mem hcover hns hcheck
  have hnot4 := girthFiveCheck_no_quadrangle_of_adj_imp_mem hcover hns hcheck
  have hge3 : 3 ≤ w.length := hw.three_le_length
  by_contra hlt
  have hlt5 : w.length < 5 := by
    exact ENat.natCast_lt_natCast.mp (lt_of_not_ge hlt)
  have hcases : w.length = 3 ∨ w.length = 4 := by omega
  rcases hcases with h3 | h4
  · exact hnot3 (cycle_three_raw hw h3)
  · exact hnot4 (cycle_four_raw hw h4)

/-- A passing check rules out triangles. -/
theorem girthFiveCheck_no_triangle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {vertices : List V} {ns : V → List V}
    (hcover : ∀ v, v ∈ vertices)
    (hns : ∀ v w, w ∈ ns v ↔ G.Adj v w)
    (hcheck : girthFiveCheck vertices ns = true) :
    ¬ (∃ x y z,
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) :=
  girthFiveCheck_no_triangle_of_adj_imp_mem hcover
    (fun v w h => (hns v w).mpr h) hcheck

/-- A passing check rules out quadrangles. -/
theorem girthFiveCheck_no_quadrangle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {vertices : List V} {ns : V → List V}
    (hcover : ∀ v, v ∈ vertices)
    (hns : ∀ v w, w ∈ ns v ↔ G.Adj v w)
    (hcheck : girthFiveCheck vertices ns = true) :
    ¬ (∃ a b c d,
      ([a, b, c, d] : List V).Nodup ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) :=
  girthFiveCheck_no_quadrangle_of_adj_imp_mem hcover
    (fun v w h => (hns v w).mpr h) hcheck

/-- A passing check gives extended girth at least five. -/
theorem girthFiveCheck_egirth_ge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {vertices : List V} {ns : V → List V}
    (hcover : ∀ v, v ∈ vertices)
    (hns : ∀ v w, w ∈ ns v ↔ G.Adj v w)
    (hcheck : girthFiveCheck vertices ns = true) :
    (5 : ℕ∞) ≤ G.egirth :=
  girthFiveCheck_egirth_ge_of_adj_imp_mem hcover
    (fun v w h => (hns v w).mpr h) hcheck

end Cubic
