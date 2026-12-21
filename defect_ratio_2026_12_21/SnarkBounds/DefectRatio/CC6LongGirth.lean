module

public import SnarkBounds.DefectRatio.CC6CutGraph
public import SnarkBounds.BlockJunctionWalk
public import SnarkBounds.SmallCuts.Model

@[expose] public section

namespace SnarkBounds.DefectRatio

open SimpleGraph

private theorem length_induce_eq {V : Type*} {G : SimpleGraph V} {s : Set V}
    {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s) :
    (p.induce s hp).length = p.length := by
  induction p with
  | nil => simp [Walk.induce]
  | @cons a b c hab p ih => simp [Walk.induce, ih]

/- A walk avoiding junctions projects to one block.  We first make this
projection at the graph level obtained by deleting junction edges; the CC6
composition-specific identification with `blockGraph` is supplied by the
composition API. -/
theorem walk_to_induced_block_of_no_junction
    {V : Type*} {B : Type*} [DecidableEq B] {G : SimpleGraph V}
    (D : SnarkBounds.BlockJunctionData G B) {a b : V}
    (p : G.Walk a b) (i : B) (ha : D.blockOf a = i)
    (hzero : SnarkBounds.walkJunctionCount D p = 0) :
    ∃ hb : D.blockOf b = i,
      ∃ q : ((G.deleteEdges {e | D.IsJunction e}).induce
        {x | D.blockOf x = i}).Walk ⟨a, ha⟩ ⟨b, hb⟩,
        q.length = p.length := by
  classical
  have hb (x : V) (hx : x ∈ p.support) : D.blockOf x = i := by
    rw [← ha]
    exact SnarkBounds.walk_mem_support_block_eq_of_junctionCount_zero D p hzero hx
  have havoid : ∀ e, e ∈ p.edges → e ∉ {e | D.IsJunction e} := by
    intro e he heJ
    have hnil : p.edges.filter D.IsJunction = [] :=
      List.eq_nil_of_length_eq_zero hzero
    have hmem : e ∈ p.edges.filter D.IsJunction :=
      List.mem_filter.mpr ⟨he, by simpa using heJ⟩
    simp [hnil] at hmem
  let pdel := p.toDeleteEdges {e | D.IsJunction e} havoid
  let hbend := hb b p.end_mem_support
  have hbdel : ∀ x ∈ pdel.support, x ∈ {x | D.blockOf x = i} := by
    simpa [pdel] using hb
  let pblock := pdel.induce {x | D.blockOf x = i} hbdel
  refine ⟨hbend, pblock, ?_⟩
  change (pdel.induce {x | D.blockOf x = i} hbdel).length = p.length
  calc
    (pdel.induce {x | D.blockOf x = i} hbdel).length = pdel.length :=
      length_induce_eq pdel hbdel
    _ = p.length := by simp [pdel]

/-- Splitting a walk with exactly one junction edge around that edge. -/
theorem walk_split_one {V : Type*} {G : SimpleGraph V} {B : Type*} [DecidableEq B]
    (D : SnarkBounds.BlockJunctionData G B) {a b : V} (p : G.Walk a b)
    (h : SnarkBounds.walkJunctionCount D p = 1) :
    ∃ (x y : V) (hxy : G.Adj x y) (A : G.Walk a x) (C : G.Walk y b),
      D.IsJunction s(x, y) ∧ SnarkBounds.walkJunctionCount D A = 0 ∧
      SnarkBounds.walkJunctionCount D C = 0 ∧ p = A.append (Walk.cons hxy C) := by
  induction p with
  | nil => simp [SnarkBounds.walkJunctionCount] at h
  | @cons x y z hxy q ih =>
    by_cases hj : D.IsJunction s(x, y)
    · have hq : SnarkBounds.walkJunctionCount D q = 0 := by
        have := SnarkBounds.walkJunctionCount_cons_of_pos D hxy q hj
        omega
      exact ⟨x, y, hxy, Walk.nil, q, hj, by simp [SnarkBounds.walkJunctionCount], hq, rfl⟩
    · have hq : SnarkBounds.walkJunctionCount D q = 1 := by
        have := SnarkBounds.walkJunctionCount_cons_of_neg D hxy q hj
        omega
      obtain ⟨x', y', h', A, C, hj', hA, hC, heq⟩ := ih hq
      refine ⟨x', y', h', Walk.cons hxy A, C, hj', ?_, hC, ?_⟩
      · rw [SnarkBounds.walkJunctionCount_cons_of_neg D hxy A hj, hA]
      · rw [heq]
        rfl

/-- Splitting a walk with exactly two junction edges: the walk is `A`, the first
junction, a zero-junction walk `B`, the second junction, and a zero-junction walk `C`. -/
theorem walk_split_two {V : Type*} {G : SimpleGraph V} {B : Type*} [DecidableEq B]
    (D : SnarkBounds.BlockJunctionData G B) {a b : V} (p : G.Walk a b)
    (h : SnarkBounds.walkJunctionCount D p = 2) :
    ∃ (x1 y1 x2 y2 : V) (h1 : G.Adj x1 y1) (h2 : G.Adj x2 y2)
      (A : G.Walk a x1) (M : G.Walk y1 x2) (C : G.Walk y2 b),
      D.IsJunction s(x1, y1) ∧ D.IsJunction s(x2, y2) ∧
      SnarkBounds.walkJunctionCount D A = 0 ∧ SnarkBounds.walkJunctionCount D M = 0 ∧
      SnarkBounds.walkJunctionCount D C = 0 ∧
      p = A.append (Walk.cons h1 (M.append (Walk.cons h2 C))) := by
  induction p with
  | nil => simp [SnarkBounds.walkJunctionCount] at h
  | @cons x y z hxy q ih =>
    by_cases hj : D.IsJunction s(x, y)
    · have hq : SnarkBounds.walkJunctionCount D q = 1 := by
        have := SnarkBounds.walkJunctionCount_cons_of_pos D hxy q hj
        omega
      obtain ⟨x', y', h', A', C', hj', hA', hC', heq⟩ := walk_split_one D q hq
      refine ⟨x, y, x', y', hxy, h', Walk.nil, A', C', hj, hj', by simp [SnarkBounds.walkJunctionCount], hA', hC', ?_⟩
      rw [heq]
      rfl
    · have hq : SnarkBounds.walkJunctionCount D q = 2 := by
        have := SnarkBounds.walkJunctionCount_cons_of_neg D hxy q hj
        omega
      obtain ⟨x1, y1, x2, y2, h1, h2, A, M, C, j1, j2, hA, hM, hC, heq⟩ := ih hq
      refine ⟨x1, y1, x2, y2, h1, h2, Walk.cons hxy A, M, C, j1, j2, ?_, hM, hC, ?_⟩
      · rw [SnarkBounds.walkJunctionCount_cons_of_neg D hxy A hj, hA]
      · rw [heq]
        rfl

theorem nodup_ne_of_mid {α : Type*} {l1 l2 l3 : List α} {e f : α}
    (h : (l1 ++ e :: (l2 ++ f :: l3)).Nodup) : e ≠ f := by
  intro hef
  subst hef
  simp [List.nodup_append, List.nodup_cons] at h

/-- For a cycle with exactly two junction edges, the two junction edges are
distinct and the two arcs have distinct endpoints.  The arcs are the ones of
the cycle itself: this is the decomposition used by the cycle bound. -/
theorem two_junction_cycle_decomp {V : Type*} {G : SimpleGraph V} {B : Type*}
    [DecidableEq B] (D : SnarkBounds.BlockJunctionData G B) {a : V} (p : G.Walk a a)
    (hp : p.IsCycle) (h2 : SnarkBounds.walkJunctionCount D p = 2) :
    ∃ d : SnarkBounds.TwoJunctionCycleDecomp D p, d.v1 ≠ d.u2 ∧ d.v2 ≠ d.u1 := by
  obtain ⟨x1, y1, x2, y2, h1, h2', A, M, C, j1, j2, hA, hM, hC, heq⟩ :=
    walk_split_two D p h2
  have hnd : p.edges.Nodup := hp.edges_nodup
  rw [heq] at hnd
  simp only [Walk.edges_append, Walk.edges_cons] at hnd
  have hne : s(x1, y1) ≠ s(x2, y2) := nodup_ne_of_mid hnd
  have hyx : y1 ≠ x2 := by
    intro hyx
    have h2'' : G.Adj y1 y2 := by rw [hyx]; exact h2'
    have j2'' : D.IsJunction s(y1, y2) := by rw [hyx]; exact j2
    have hx : x1 = y2 := D.consecutive_junction_returns h1 h2'' j1 j2''
    apply hne
    rw [← hyx, hx, Sym2.eq_swap]
  have hxy : x1 ≠ y2 := by
    intro hx
    have h1' : G.Adj y1 x1 := h1.symm
    have h2'' : G.Adj x1 x2 := by rw [hx]; exact h2'.symm
    have j1' : D.IsJunction s(y1, x1) := by rw [Sym2.eq_swap]; exact j1
    have j2'' : D.IsJunction s(x1, x2) := by rw [Sym2.eq_swap, hx]; exact j2
    have hy : y1 = x2 := D.consecutive_junction_returns h1' h2'' j1' j2''
    apply hne
    rw [hx, hy, Sym2.eq_swap]
  have harc2 : SnarkBounds.walkJunctionCount D (C.append A) = 0 := by
    rw [SnarkBounds.walkJunctionCount_append, hC, hA]
  have hlen : p.length = M.length + (C.append A).length + 2 := by
    rw [heq]
    simp only [Walk.length_append, Walk.length_cons]
    omega
  exact ⟨⟨x1, y1, h1, j1, x2, y2, h2', j2, M, hM, C.append A, harc2, hlen⟩, hyx, hxy.symm⟩

/-- A short cycle in a block-junction graph is controlled by its two possible
junction patterns.  The zero-junction case is checked inside one block.  In
the two-junction case, some decomposition of the cycle has both arcs of length at
least three. -/
theorem cycle_length_ge_six_of_zero_and_two_junction_bounds
    {V : Type*} {B : Type*} [DecidableEq B] {G : SimpleGraph V}
    (D : SnarkBounds.BlockJunctionData G B)
    (hzero : ∀ {a : V} (p : G.Walk a a), p.IsCycle →
      SnarkBounds.walkJunctionCount D p = 0 → 6 ≤ p.length)
    (htwo : ∀ {a : V} (p : G.Walk a a), p.IsCycle →
      SnarkBounds.walkJunctionCount D p = 2 →
      ∃ d : SnarkBounds.TwoJunctionCycleDecomp D p,
        3 ≤ d.arc1.length ∧ 3 ≤ d.arc2.length)
    {a : V} (p : G.Walk a a) (hp : p.IsCycle) :
    6 ≤ p.length := by
  by_contra hlt
  have hlen : p.length ≤ 5 := by omega
  rcases SnarkBounds.short_cycle_junction_count_cases_le_five D p hp hlen with h0 | h2
  · exact (not_le_of_gt (by omega : p.length < 6)) (hzero p hp h0)
  · obtain ⟨d, hd1, hd2⟩ := htwo p hp h2
    have hlenEq := d.length_eq
    omega

end SnarkBounds.DefectRatio

end
