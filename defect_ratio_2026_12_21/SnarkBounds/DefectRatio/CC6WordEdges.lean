module

public import SnarkBounds.DefectRatio.CC6Word
public import SnarkBounds.DefectRatio.CC6CutGraph
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Edge embeddings and exact partition for `cc6WordGraph`

Provides the graph-only edge maps and edge partition used by matching and cut arguments,
independently of the open-block matching interface.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

/-! ## 1. Ambient internal and junction edges of `G(W)` -/

/-- Embed vertex `v` of block `i` into `CC6WordVertex W`. -/
def cc6Vert {k : Nat} (W : Fin k → CC6Letter) (i : Fin k)
    (v : Fin (cc6PoleSize (W i))) : CC6WordVertex W :=
  ⟨i, v⟩

/-- Embed an internal edge of block `i` into `Sym2 (CC6WordVertex W)`. -/
def cc6InternalEdge {k : Nat} (W : Fin k → CC6Letter) (i : Fin k)
    (e : Sym2 (Fin (cc6PoleSize (W i)))) : Sym2 (CC6WordVertex W) :=
  e.map (cc6Vert W i)

/-- Embedding `cc6InternalEdge W i` as an explicit `Embedding`. -/
def cc6InternalEmb {k : Nat} (W : Fin k → CC6Letter) (i : Fin k) :
    Sym2 (Fin (cc6PoleSize (W i))) ↪ Sym2 (CC6WordVertex W) :=
  ⟨cc6InternalEdge W i, by
    intro e1 e2 h
    induction e1 using Sym2.ind with | _ a b =>
    induction e2 using Sym2.ind with | _ c d =>
    simp only [cc6InternalEdge, Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : a = c := eq_of_heq (Sigma.ext_iff.mp h1).2
      have hb : b = d := eq_of_heq (Sigma.ext_iff.mp h2).2
      subst ha; subst hb; rfl
    · have ha : a = d := eq_of_heq (Sigma.ext_iff.mp h1).2
      have hb : b = c := eq_of_heq (Sigma.ext_iff.mp h2).2
      subst ha; subst hb; exact Sym2.eq_swap⟩

/-- Circular junction edge `s(⟨i, right lane⟩, ⟨i + 1, left lane⟩)`. -/
def cc6WordJunctionEdge {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (i : Fin k) (lane : Fin 3) : Sym2 (CC6WordVertex W) :=
  s(⟨i, cc6Right (W i) lane⟩, ⟨i + 1, cc6Left (W (i + 1)) lane⟩)

/-- Distinct lanes have distinct right end-vertices in one block. -/
private theorem cc6Right_lane_inj (L : CC6Letter) (l1 l2 : Fin 3)
    (h : cc6Right L l1 = cc6Right L l2) : l1 = l2 := by
  cases L <;> fin_cases l1 <;> fin_cases l2 <;> first | rfl | exact absurd h (by decide)

/-- Right and left end-vertices of one block are distinct. -/
theorem cc6Right_ne_left (L : CC6Letter) (l1 l2 : Fin 3) :
    cc6Right L l1 ≠ cc6Left L l2 := by
  cases L <;> fin_cases l1 <;> fin_cases l2 <;> decide

theorem cc6JunctionEdge_injective {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    Function.Injective fun p : Fin k × Fin 3 => cc6WordJunctionEdge W p.1 p.2 := by
  rintro ⟨i1, l1⟩ ⟨i2, l2⟩ h
  change cc6WordJunctionEdge W i1 l1 = cc6WordJunctionEdge W i2 l2 at h
  have hin : (⟨i1, cc6Right (W i1) l1⟩ : CC6WordVertex W) ∈ cc6WordJunctionEdge W i2 l2 := by
    rw [← h]; exact Sym2.mem_mk_left _ _
  simp only [cc6WordJunctionEdge, Sym2.mem_iff] at hin
  rcases hin with hx | hx
  · obtain ⟨rfl, hv⟩ := Sigma.mk.inj_iff.mp hx
    exact Prod.ext rfl (cc6Right_lane_inj _ _ _ (eq_of_heq hv))
  · obtain ⟨rfl, hv⟩ := Sigma.mk.inj_iff.mp hx
    exact (cc6Right_ne_left _ _ _ (eq_of_heq hv)).elim

/-- `Embedding` wrapper for `cc6WordJunctionEdge W`. -/
def cc6JunctionEmb {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    Fin k × Fin 3 ↪ Sym2 (CC6WordVertex W) :=
  ⟨fun p => cc6WordJunctionEdge W p.1 p.2, cc6JunctionEdge_injective W⟩

theorem cc6InternalEdge_mem_edgeFinset {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (i : Fin k) {e : Sym2 (Fin (cc6PoleSize (W i)))}
    (he : e ∈ (cc6PoleGraph (W i)).edgeFinset) :
    cc6InternalEdge W i e ∈ (cc6WordGraph W).edgeFinset := by
  induction e using Sym2.ind with | _ a b =>
  have hadj := (cc6PoleGraph (W i)).mem_edgeFinset.mp he
  apply (cc6WordGraph W).mem_edgeFinset.mpr
  change s(⟨i, a⟩, ⟨i, b⟩) ∈ (cc6WordGraph W).edgeSet
  rw [SimpleGraph.mem_edgeSet]
  exact (cc6WordGraph_adj_iff W _ _).mpr (Or.inl ⟨rfl, hadj⟩)

theorem cc6JunctionEdge_mem_edgeFinset {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (i : Fin k) (lane : Fin 3) :
    cc6WordJunctionEdge W i lane ∈ (cc6WordGraph W).edgeFinset := by
  apply (cc6WordGraph W).mem_edgeFinset.mpr
  change s(⟨i, cc6Right (W i) lane⟩, ⟨i + 1, cc6Left (W (i + 1)) lane⟩) ∈
    (cc6WordGraph W).edgeSet
  rw [SimpleGraph.mem_edgeSet]
  exact (cc6WordGraph_adj_iff W _ _).mpr (Or.inr ⟨i, lane, Or.inl ⟨rfl, rfl⟩⟩)

/-- Impossible configuration for `cc6Internal_ne_junction`: an internal edge of block `i1`
with endpoints `R_lane` and `L_lane` of the same block would be a pole edge `R_lane L_lane`. -/
private theorem cc6_internal_ne_junction_aux {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (i1 i2 : Fin k) (a b : Fin (cc6PoleSize (W i1)))
    (hadj : (cc6PoleGraph (W i1)).Adj a b) (lane : Fin 3)
    (h1 : (⟨i1, a⟩ : CC6WordVertex W) = ⟨i2, cc6Right (W i2) lane⟩)
    (h2 : (⟨i1, b⟩ : CC6WordVertex W) = ⟨i2 + 1, cc6Left (W (i2 + 1)) lane⟩) : False := by
  obtain ⟨hi12, ha⟩ := Sigma.mk.inj_iff.mp h1
  generalize hj : i2 + 1 = j at h2
  obtain ⟨hi1j, hb⟩ := Sigma.mk.inj_iff.mp h2
  subst i2
  subst j
  have ha' := eq_of_heq ha
  have hb' := eq_of_heq hb
  subst ha' hb'
  exact cc6CutPoleNotAdjLR (W i1) lane lane hadj.symm

theorem cc6Internal_ne_junction {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (i1 i2 : Fin k) {e : Sym2 (Fin (cc6PoleSize (W i1)))}
    (he : e ∈ (cc6PoleGraph (W i1)).edgeFinset) (lane : Fin 3) :
    cc6InternalEdge W i1 e ≠ cc6WordJunctionEdge W i2 lane := by
  intro heq
  induction e using Sym2.ind with | _ a b =>
  have hadj := (cc6PoleGraph (W i1)).mem_edgeFinset.mp he
  simp only [cc6InternalEdge, cc6WordJunctionEdge, cc6Vert, Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cc6_internal_ne_junction_aux W i1 i2 a b hadj lane h1 h2
  · exact cc6_internal_ne_junction_aux W i1 i2 b a hadj.symm lane h2 h1

theorem cc6Internal_inj_block {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    {i1 i2 : Fin k} {e1 : Sym2 (Fin (cc6PoleSize (W i1)))} {e2 : Sym2 (Fin (cc6PoleSize (W i2)))}
    (heq : cc6InternalEdge W i1 e1 = cc6InternalEdge W i2 e2) : i1 = i2 := by
  induction e1 using Sym2.ind with | _ a b =>
  induction e2 using Sym2.ind with | _ c d =>
  simp only [cc6InternalEdge, cc6Vert, Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg Sigma.fst h1

/-- Exhaustive partition of `(cc6WordGraph W).edgeFinset` into internal edges and circular junction edges. -/
theorem cc6_edge_mem_iff {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (e : Sym2 (CC6WordVertex W)) :
    e ∈ (cc6WordGraph W).edgeFinset ↔
      (∃ i : Fin k, ∃ e0 ∈ (cc6PoleGraph (W i)).edgeFinset, cc6InternalEdge W i e0 = e) ∨
      (∃ i : Fin k, ∃ lane : Fin 3, cc6WordJunctionEdge W i lane = e) := by
  constructor
  · intro he
    induction e using Sym2.ind with | _ x y =>
    have hadj := (cc6WordGraph_adj_iff W x y).mp ((cc6WordGraph W).mem_edgeFinset.mp he)
    rcases hadj with ⟨h1, hadj0⟩ | ⟨i, lane, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · left
      refine ⟨x.1, s(x.2, h1 ▸ y.2), (cc6PoleGraph (W x.1)).mem_edgeFinset.mpr hadj0, ?_⟩
      rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
      dsimp only at h1; subst h1; rfl
    · right; exact ⟨i, lane, rfl⟩
    · right; refine ⟨i, lane, ?_⟩; unfold cc6WordJunctionEdge; exact Sym2.eq_swap
  · rintro (⟨i, e0, he0, rfl⟩ | ⟨i, lane, rfl⟩)
    · exact cc6InternalEdge_mem_edgeFinset W i he0
    · exact cc6JunctionEdge_mem_edgeFinset W i lane

/-- Exact edge count `|E(G(W))| = 177 * a + 87 * b`. -/
theorem cc6_edgeFinset_card {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    (cc6WordGraph W).edgeFinset.card = 177 * cc6CountP W + 87 * cc6CountN W := by
  have hcubic := cc6WordGraph_cubic W
  have hdeg3 : ∀ v : CC6WordVertex W, (cc6WordGraph W).degree v = 3 := fun v => hcubic v
  have hsum := (cc6WordGraph W).sum_degrees_eq_twice_card_edges
  simp only [hdeg3, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hV := cc6WordVertex_card W
  omega

end SnarkBounds.DefectRatio
