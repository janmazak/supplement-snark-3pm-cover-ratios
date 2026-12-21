module

public import SnarkBounds.GraphIsoCoverage
public import Mathlib.Tactic.IntervalCases

@[expose] public section


/-!
# Generic walk lemmas for block-and-junction constructions

Several interval constructions project vertices to cyclically ordered blocks.
Their graph edges are either internal to one block or designated junction
edges.  This file isolates the walk facts which do not depend on a particular
pole or terminal-distance table.
-/

namespace SnarkBounds

open SimpleGraph

universe u v

/-- The graph-independent part of a block/junction cycle projection.  A
construction supplies its block map and junction predicate, proves that all
other edges preserve the block, and proves the local shape of two consecutive
junctions. -/
structure BlockJunctionData {V : Type u} (G : SimpleGraph V) (B : Type v)
    [DecidableEq B] where
  blockOf : V -> B
  IsJunction : Sym2 V -> Prop
  isJunctionDecidable : DecidablePred IsJunction
  edge_internal_or_junction : forall {a b : V}, G.Adj a b ->
    IsJunction s(a, b) \/ blockOf a = blockOf b
  junction_changes_block : forall {a b : V}, G.Adj a b ->
    IsJunction s(a, b) -> blockOf a ≠ blockOf b
  consecutive_junction_returns : forall {a b c : V},
    G.Adj a b -> G.Adj b c ->
    IsJunction s(a, b) -> IsJunction s(b, c) -> a = c

instance {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) : DecidablePred D.IsJunction :=
  D.isJunctionDecidable

/-- Number of designated junction edges traversed by a walk. -/
def walkJunctionCount {V : Type u} {G : SimpleGraph V} {B : Type v}
    [DecidableEq B] (D : BlockJunctionData G B)
    {a b : V} (p : G.Walk a b) : Nat :=
  (p.edges.filter D.IsJunction).length

/-- A walk with no junction edge remains in one block. -/
lemma walk_block_eq_of_junctionCount_zero
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a b : V} (p : G.Walk a b)
    (hzero : walkJunctionCount D p = 0) :
    D.blockOf a = D.blockOf b := by
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
      by_cases hj : D.IsJunction s(a, b)
      · simp [walkJunctionCount, Walk.edges_cons, hj] at hzero
      · have hablock : D.blockOf a = D.blockOf b := by
          rcases D.edge_internal_or_junction hab with hj' | hsame
          · exact False.elim (hj hj')
          · exact hsame
        have htail : walkJunctionCount D p = 0 := by
          simpa [walkJunctionCount, Walk.edges_cons, hj] using hzero
        exact hablock.trans (ih htail)

lemma walk_mem_support_block_eq_of_junctionCount_zero
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a b : V} (p : G.Walk a b)
    (hzero : walkJunctionCount D p = 0) {w : V} (hw : w ∈ p.support) :
    D.blockOf w = D.blockOf a := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    subst hw
    rfl
  | @cons a b c hab p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    by_cases hj : D.IsJunction s(a, b)
    · simp [walkJunctionCount, SimpleGraph.Walk.edges_cons, hj] at hzero
    · have hablock : D.blockOf a = D.blockOf b := by
        rcases D.edge_internal_or_junction hab with hj_yes | hsame
        · exact False.elim (hj hj_yes)
        · exact hsame
      have htail : walkJunctionCount D p = 0 := by
        simpa [walkJunctionCount, Walk.edges_cons, hj] using hzero
      rcases hw with rfl | htail_mem
      · rfl
      · rw [ih htail htail_mem, ← hablock]

lemma walkVisitedBlocks_card_eq_one_of_junctionCount_zero
    {V : Type u} [DecidableEq V] {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a : V} (p : G.Walk a a)
    (hzero : walkJunctionCount D p = 0) :
    (walkVisitedBlocks D.blockOf p).card = 1 := by
  have hsub : walkVisitedBlocks D.blockOf p = {D.blockOf a} := by
    ext x
    simp only [walkVisitedBlocks, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact walk_mem_support_block_eq_of_junctionCount_zero D p hzero (List.mem_toFinset.mp hw)
    · rintro rfl
      exact ⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p), rfl⟩
  rw [hsub, Finset.card_singleton]

/-- If the endpoints project to the same block, a walk cannot traverse
exactly one junction. -/
lemma walk_junctionCount_ne_one_of_block_eq
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a b : V} (p : G.Walk a b)
    (hblock : D.blockOf a = D.blockOf b) :
    walkJunctionCount D p ≠ 1 := by
  induction p with
  | nil => simp [walkJunctionCount]
  | @cons a b c hab p ih =>
      intro hone
      by_cases hj : D.IsJunction s(a, b)
      · have htail : walkJunctionCount D p = 0 := by
          simpa [walkJunctionCount, Walk.edges_cons, hj] using hone
        have htblock := walk_block_eq_of_junctionCount_zero D p htail
        exact D.junction_changes_block hab hj (hblock.trans htblock.symm)
      · have hablock : D.blockOf a = D.blockOf b := by
          rcases D.edge_internal_or_junction hab with hj' | hsame
          · exact False.elim (hj hj')
          · exact hsame
        have htail : walkJunctionCount D p = 1 := by
          simpa [walkJunctionCount, Walk.edges_cons, hj] using hone
        exact ih (hablock.symm.trans hblock) htail

/-- In particular, a closed walk has either zero or at least two junction
edges. -/
lemma cycle_junctionCount_ne_one
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a : V} (p : G.Walk a a) :
    walkJunctionCount D p ≠ 1 :=
  walk_junctionCount_ne_one_of_block_eq D p rfl

/-- A simple cycle cannot start with two junctions which immediately return
to the first vertex.  Construction-specific instances obtain the return
property from their attachment geometry. -/
lemma cycle_no_two_initial_junctions
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (p : G.Walk c a)
    (hp : (Walk.cons hab (Walk.cons hbc p)).IsCycle) :
    ¬(D.IsJunction s(a, b) ∧ D.IsJunction s(b, c)) := by
  rintro ⟨hj1, hj2⟩
  have hac : a = c := D.consecutive_junction_returns hab hbc hj1 hj2
  have htrail := hp.1.1
  simp only [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons,
    List.mem_cons] at htrail
  apply htrail.1
  left
  rw [hac, Sym2.eq_swap]

/-- No two consecutive edges of a trail can both be junctions.  This is the
rotation-free form needed by the later cycle decomposition: the assertion is
recorded directly as a chain condition on the entire edge list. -/
private lemma isChain_cons_cons {α : Type*} {R : α → α → Prop} {a b : α} {l : List α} :
    List.IsChain R (a :: b :: l) ↔ R a b ∧ List.IsChain R (b :: l) := by
  simp [List.isChain_cons]

lemma trail_junction_edges_chain
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a b : V} (p : G.Walk a b)
    (hp : p.IsTrail) :
    p.edges.IsChain (fun e f => ¬ (D.IsJunction e ∧ D.IsJunction f)) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
      cases p with
      | nil => simp
      | @cons _ c d hbc q =>
          rw [Walk.edges_cons, Walk.edges_cons, isChain_cons_cons]
          constructor
          · rintro ⟨hj1, hj2⟩
            have hac : a = c :=
              D.consecutive_junction_returns hab hbc hj1 hj2
            have hnodup := hp.edges_nodup
            simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
            apply hnodup.1
            left
            rw [hac, Sym2.eq_swap]
          · exact ih hp.of_cons

lemma walkJunctionCount_cons_of_pos
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {x y z : V} (hxy : G.Adj x y) (p : G.Walk y z)
    (hj : D.IsJunction s(x, y)) :
    walkJunctionCount D (Walk.cons hxy p) = walkJunctionCount D p + 1 := by
  dsimp [walkJunctionCount]
  have : decide (D.IsJunction s(x, y)) = true := decide_eq_true hj
  simp [this]

lemma walkJunctionCount_cons_of_neg
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {x y z : V} (hxy : G.Adj x y) (p : G.Walk y z)
    (hj : ¬ D.IsJunction s(x, y)) :
    walkJunctionCount D (Walk.cons hxy p) = walkJunctionCount D p := by
  dsimp [walkJunctionCount]
  have : decide (D.IsJunction s(x, y)) = false := decide_eq_false hj
  simp [this]

lemma walkJunctionCount_append {V : Type u} {G : SimpleGraph V} {B : Type v}
    [DecidableEq B] (D : BlockJunctionData G B) {x y z : V}
    (p : G.Walk x y) (q : G.Walk y z) :
    walkJunctionCount D (p.append q) = walkJunctionCount D p + walkJunctionCount D q := by
  dsimp [walkJunctionCount]
  rw [Walk.edges_append, List.filter_append, List.length_append]

/-- Decomposition of a walk with exactly one junction edge into an internal prefix,
the single junction step, and an internal suffix. -/
structure OneJunctionDecomp {V : Type u} {G : SimpleGraph V} {B : Type v}
    [DecidableEq B] (D : BlockJunctionData G B) {a b : V} (p : G.Walk a b) where
  u : V
  v : V
  hadj : G.Adj u v
  hjunc : D.IsJunction s(u, v)
  prefix_walk : G.Walk a u
  prefix_zero : walkJunctionCount D prefix_walk = 0
  suffix_walk : G.Walk v b
  suffix_zero : walkJunctionCount D suffix_walk = 0
  length_eq : p.length = prefix_walk.length + suffix_walk.length + 1

theorem walk_decomp_one_junction
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a b : V} (p : G.Walk a b)
    (h1 : walkJunctionCount D p = 1) :
    Nonempty (OneJunctionDecomp D p) := by
  induction p with
  | nil =>
    simp [walkJunctionCount] at h1
  | @cons x y z hxy q ih =>
    by_cases hj : D.IsJunction s(x, y)
    · have hq_zero : walkJunctionCount D q = 0 := by
        have := walkJunctionCount_cons_of_pos D hxy q hj
        omega
      refine ⟨⟨x, y, hxy, hj, Walk.nil, by simp [walkJunctionCount], q, hq_zero, ?_⟩⟩
      simp [Walk.length_cons]
    · have hq_one : walkJunctionCount D q = 1 := by
        have := walkJunctionCount_cons_of_neg D hxy q hj
        omega
      obtain ⟨d⟩ := ih hq_one
      refine ⟨⟨d.u, d.v, d.hadj, d.hjunc, Walk.cons hxy d.prefix_walk, ?_, d.suffix_walk, d.suffix_zero, ?_⟩⟩
      · rw [walkJunctionCount_cons_of_neg D hxy d.prefix_walk hj, d.prefix_zero]
      · rw [Walk.length_cons, d.length_eq, Walk.length_cons]
        omega

/-- Decomposition of a walk with exactly two junction edges into three internal
walks separated by the two junction steps. -/
structure TwoJunctionDecomp {V : Type u} {G : SimpleGraph V} {B : Type v}
    [DecidableEq B] (D : BlockJunctionData G B) {a b : V} (p : G.Walk a b) where
  u1 : V
  v1 : V
  hadj1 : G.Adj u1 v1
  hjunc1 : D.IsJunction s(u1, v1)
  u2 : V
  v2 : V
  hadj2 : G.Adj u2 v2
  hjunc2 : D.IsJunction s(u2, v2)
  walk1 : G.Walk a u1
  walk1_zero : walkJunctionCount D walk1 = 0
  walk2 : G.Walk v1 u2
  walk2_zero : walkJunctionCount D walk2 = 0
  walk3 : G.Walk v2 b
  walk3_zero : walkJunctionCount D walk3 = 0
  length_eq : p.length = walk1.length + walk2.length + walk3.length + 2

theorem walk_decomp_two_junctions
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a b : V} (p : G.Walk a b)
    (h2 : walkJunctionCount D p = 2) :
    Nonempty (TwoJunctionDecomp D p) := by
  induction p with
  | nil =>
    simp [walkJunctionCount] at h2
  | @cons x y z hxy q ih =>
    by_cases hj : D.IsJunction s(x, y)
    · have hq_one : walkJunctionCount D q = 1 := by
        have := walkJunctionCount_cons_of_pos D hxy q hj
        omega
      obtain ⟨d⟩ := walk_decomp_one_junction D q hq_one
      refine ⟨⟨x, y, hxy, hj, d.u, d.v, d.hadj, d.hjunc,
               Walk.nil, by simp [walkJunctionCount],
               d.prefix_walk, d.prefix_zero,
               d.suffix_walk, d.suffix_zero, ?_⟩⟩
      rw [Walk.length_cons, d.length_eq]
      simp [Walk.length_nil]
    · have hq_two : walkJunctionCount D q = 2 := by
        have := walkJunctionCount_cons_of_neg D hxy q hj
        omega
      obtain ⟨d⟩ := ih hq_two
      refine ⟨⟨d.u1, d.v1, d.hadj1, d.hjunc1, d.u2, d.v2, d.hadj2, d.hjunc2,
               Walk.cons hxy d.walk1, ?_,
               d.walk2, d.walk2_zero,
               d.walk3, d.walk3_zero, ?_⟩⟩
      · rw [walkJunctionCount_cons_of_neg D hxy d.walk1 hj, d.walk1_zero]
      · rw [Walk.length_cons, d.length_eq, Walk.length_cons]
        omega

/-- Exact two-arc decomposition of a closed cycle with two junction edges. -/
structure TwoJunctionCycleDecomp {V : Type u} {G : SimpleGraph V} {B : Type v}
    [DecidableEq B] (D : BlockJunctionData G B) {a : V} (p : G.Walk a a) where
  u1 : V
  v1 : V
  hadj1 : G.Adj u1 v1
  hjunc1 : D.IsJunction s(u1, v1)
  u2 : V
  v2 : V
  hadj2 : G.Adj u2 v2
  hjunc2 : D.IsJunction s(u2, v2)
  arc1 : G.Walk v1 u2
  arc1_zero : walkJunctionCount D arc1 = 0
  arc2 : G.Walk v2 u1
  arc2_zero : walkJunctionCount D arc2 = 0
  length_eq : p.length = arc1.length + arc2.length + 2

/-- If a cycle has exactly two junction edges, produce the two internal walk
arcs and the exact length identity. -/
theorem cycle_two_junction_arc_decomposition
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a : V} (p : G.Walk a a)
    (h2 : walkJunctionCount D p = 2) :
    Nonempty (TwoJunctionCycleDecomp D p) := by
  obtain ⟨d⟩ := walk_decomp_two_junctions D p h2
  let arc2 := d.walk3.append d.walk1
  have harc2_zero : walkJunctionCount D arc2 = 0 := by
    dsimp [arc2]
    rw [walkJunctionCount_append, d.walk3_zero, d.walk1_zero]
  refine ⟨⟨d.u1, d.v1, d.hadj1, d.hjunc1, d.u2, d.v2, d.hadj2, d.hjunc2,
           d.walk2, d.walk2_zero, arc2, harc2_zero, ?_⟩⟩
  dsimp [arc2]
  rw [Walk.length_append, d.length_eq]
  omega

lemma no_three_independent_in_le_four {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (hchain : l.IsChain (fun e f => ¬ (P e ∧ P f)))
    (hlen : l.length ≤ 4) :
    (l.filter P).length ≤ 2 := by
  cases l with
  | nil => simp
  | cons x1 l1 =>
    cases l1 with
    | nil =>
      simp only [List.filter_cons, List.filter_nil]
      split <;> simp
    | cons x2 l2 =>
      cases l2 with
      | nil =>
        simp only [List.filter_cons, List.filter_nil]
        split <;> split <;> simp
      | cons x3 l3 =>
        cases l3 with
        | nil =>
          simp only [isChain_cons_cons] at hchain
          simp only [List.filter_cons, List.filter_nil]
          by_cases h1 : P x1 <;> by_cases h2 : P x2 <;> by_cases h3 : P x3 <;> simp [h1, h2, h3] at hchain ⊢
        | cons x4 l4 =>
          cases l4 with
          | nil =>
            simp only [isChain_cons_cons] at hchain
            simp only [List.filter_cons, List.filter_nil]
            by_cases h1 : P x1 <;> by_cases h2 : P x2 <;> by_cases h3 : P x3 <;> by_cases h4 : P x4 <;> simp [h1, h2, h3, h4] at hchain ⊢
          | cons x5 l5 =>
            simp only [List.length_cons] at hlen
            omega

/-- A cycle of length at most four has either zero junction edges (remaining
entirely in one block) or exactly two junction edges. -/
theorem short_cycle_junction_count_cases
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a : V} (p : G.Walk a a)
    (hp : p.IsCycle) (hlen : p.length ≤ 4) :
    walkJunctionCount D p = 0 ∨ walkJunctionCount D p = 2 := by
  have htrail := hp.isTrail
  have hchain := trail_junction_edges_chain D p htrail
  have hlen' : p.edges.length ≤ 4 := by
    rw [Walk.length_edges]
    exact hlen
  have hle := no_three_independent_in_le_four p.edges D.IsJunction hchain hlen'
  have hne1 := cycle_junctionCount_ne_one D p
  dsimp [walkJunctionCount] at hle hne1 ⊢
  omega

theorem matchWalk5 {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.length = 5 →
      ∃ (v1 v2 v3 v4 : V) (h1 : G.Adj u v1) (h2 : G.Adj v1 v2) (h3 : G.Adj v2 v3) (h4 : G.Adj v3 v4) (h5 : G.Adj v4 v),
        p = Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 (Walk.cons h5 Walk.nil))))
  | u, v, .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil)))), _ =>
    ⟨_, _, _, _, h1, h2, h3, h4, h5, rfl⟩
  | _, _, .nil, h => by dsimp [Walk.length] at h; omega
  | _, _, .cons _ .nil, h => by dsimp [Walk.length] at h; omega
  | _, _, .cons _ (.cons _ .nil), h => by dsimp [Walk.length] at h; omega
  | _, _, .cons _ (.cons _ (.cons _ .nil)), h => by dsimp [Walk.length] at h; omega
  | _, _, .cons _ (.cons _ (.cons _ (.cons _ .nil))), h => by dsimp [Walk.length] at h; omega
  | _, _, .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))), h => by dsimp [Walk.length] at h; omega

lemma cycle_len_5_junction_count_le_two
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a : V} (p : G.Walk a a)
    (hp : p.IsCycle) (hlen : p.length = 5) :
    walkJunctionCount D p ≤ 2 := by
  obtain ⟨v1, v2, v3, v4, h01, h12, h23, h34, h40, rfl⟩ := matchWalk5 p hlen
  have htrail := hp.isTrail
  have hchain := trail_junction_edges_chain D _ htrail
  dsimp [walkJunctionCount]
  have hedges : (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h34 (SimpleGraph.Walk.cons h40 SimpleGraph.Walk.nil))))).edges =
    [s(a, v1), s(v1, v2), s(v2, v3), s(v3, v4), s(v4, a)] := rfl
  rw [hedges] at hchain
  change (List.filter (fun b => decide (D.IsJunction b)) [s(a, v1), s(v1, v2), s(v2, v3), s(v3, v4), s(v4, a)]).length ≤ 2
  simp only [isChain_cons_cons] at hchain
  simp only [List.filter_cons, List.filter_nil]
  by_cases h1 : D.IsJunction s(a, v1) <;>
  by_cases h2 : D.IsJunction s(v1, v2) <;>
  by_cases h3 : D.IsJunction s(v2, v3) <;>
  by_cases h4 : D.IsJunction s(v3, v4) <;>
  by_cases h5 : D.IsJunction s(v4, a) <;>
  simp [h1, h2, h3, h4, h5] at hchain ⊢
  have hret := D.consecutive_junction_returns h40 h01 h5 h1
  have hnod := hp.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hnod
  have hne14 : v1 ≠ v4 := hnod.1.2.2.1
  subst hret
  exact (hne14 rfl).elim

/-- A cycle of length at most five has either zero junction edges (remaining
entirely in one block) or exactly two junction edges. -/
theorem short_cycle_junction_count_cases_le_five
    {V : Type u} {G : SimpleGraph V} {B : Type v} [DecidableEq B]
    (D : BlockJunctionData G B) {a : V} (p : G.Walk a a)
    (hp : p.IsCycle) (hlen : p.length ≤ 5) :
    walkJunctionCount D p = 0 ∨ walkJunctionCount D p = 2 := by
  have hne1 := cycle_junctionCount_ne_one D p
  interval_cases h : p.length
  · have hle4 : p.length ≤ 4 := by omega
    exact short_cycle_junction_count_cases D p hp hle4
  · have hle4 : p.length ≤ 4 := by omega
    exact short_cycle_junction_count_cases D p hp hle4
  · have hle4 : p.length ≤ 4 := by omega
    exact short_cycle_junction_count_cases D p hp hle4
  · have hle4 : p.length ≤ 4 := by omega
    exact short_cycle_junction_count_cases D p hp hle4
  · have hle4 : p.length ≤ 4 := by omega
    exact short_cycle_junction_count_cases D p hp hle4
  · have hle := cycle_len_5_junction_count_le_two D p hp h
    dsimp [walkJunctionCount] at hle hne1 ⊢
    omega

end SnarkBounds
