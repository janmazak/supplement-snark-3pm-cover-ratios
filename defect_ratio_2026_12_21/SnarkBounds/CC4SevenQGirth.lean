module

public import SnarkBounds.CC4SevenQPole
public import SnarkBounds.CC4SevenQGirth.NoTriangleRows0
public import SnarkBounds.CC4SevenQGirth.NoTriangleRows1
public import SnarkBounds.CC4SevenQGirth.NoTriangleRows2
public import SnarkBounds.CC4SevenQGirth.NoTriangleRows3
public import SnarkBounds.CC4SevenQGirth.NoFourRows0
public import SnarkBounds.CC4SevenQGirth.NoFourRows1
public import SnarkBounds.CC4SevenQGirth.NoFourRows2
public import SnarkBounds.CC4SevenQGirth.NoFourRows3

@[expose] public section


/-!
# Girth of the pole `Q`

`Q` has no triangle and no four-cycle (`cc4SevenQ_no_triangle`, `cc4SevenQ_no_four`, both kernel
checks over the 32 vertices), and it contains the explicit five-cycle `0, 3, 13, 12, 14`
(`cc4SevenQCycle5`).  Hence its girth is exactly five (`cc4SevenQ_girth`).

The generic step `girth_eq_five_of_cycle` turns "no 3-cycle, no 4-cycle, some 5-cycle" into
`G.girth = 5` for any simple graph.
-/

namespace SnarkBounds

open SimpleGraph

/-- A simple graph without closed walks of length three or four that are cycles, and with a
five-cycle, has girth exactly five. -/
theorem girth_eq_five_of_cycle {V : Type*} (G : SimpleGraph V)
    (h3 : ∀ a b c : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a))
    (h4 : ∀ a b c d : V, a ≠ c → b ≠ d → ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    {a : V} (w5 : G.Walk a a) (hw5 : w5.IsCycle) (hl5 : w5.length = 5) :
    G.girth = 5 := by
  have no3 : ∀ (b : V) (w : G.Walk b b), w.IsCycle → w.length = 3 → False := by
    intro b w hw h3'
    cases w with
    | nil => simp at h3'
    | cons h1 p' =>
      cases p' with
      | nil => simp at h3'
      | cons h2 p'' =>
        cases p'' with
        | nil => simp at h3'
        | cons h3'' p''' =>
          cases p''' with
          | nil => exact h3 _ _ _ ⟨h1, h2, h3''⟩
          | cons h4' p'''' => simp at h3'
  have no4 : ∀ (b : V) (w : G.Walk b b), w.IsCycle → w.length = 4 → False := by
    intro b w hw h4'
    cases w with
    | nil => simp at h4'
    | cons h1 p' =>
      cases p' with
      | nil => simp at h4'
      | cons h2 p'' =>
        cases p'' with
        | nil => simp at h4'
        | cons h3'' p''' =>
          cases p''' with
          | nil => simp at h4'
          | cons h4'' p'''' =>
            cases p'''' with
            | nil =>
              have hnodup := hw.support_nodup
              dsimp only [Walk.support, List.tail] at hnodup
              refine h4 _ _ _ _ ?_ ?_ ⟨h1, h2, h3'', h4''⟩
              · intro heq
                subst heq
                simp at hnodup
              · intro heq
                subst heq
                simp at hnodup
            | cons h5 p''''' => simp at h4'
  have hegirth_le : G.egirth ≤ (5 : ℕ∞) := by
    have hle : G.egirth ≤ (w5.length : ℕ∞) :=
      iInf_le_of_le a (iInf_le_of_le w5 (iInf_le_of_le hw5 (le_refl _)))
    rw [hl5] at hle
    exact hle
  have hegirth_ge : (5 : ℕ∞) ≤ G.egirth := by
    rw [SimpleGraph.le_egirth]
    intro b w hw
    have h3le := hw.three_le_length
    have hne3 : w.length ≠ 3 := fun h => no3 b w hw h
    have hne4 : w.length ≠ 4 := fun h => no4 b w hw h
    have : 5 ≤ w.length := by omega
    exact_mod_cast this
  have hegirth_eq : G.egirth = 5 := le_antisymm hegirth_le hegirth_ge
  dsimp [SimpleGraph.girth]
  rw [hegirth_eq]
  rfl

namespace CC4SevenQGirth

theorem cc4SevenQ_adj_iff (a b : Fin 32) :
    cc4SevenQPole.graph.Adj a b ↔ s(a, b) ∈ cc4SevenQEdges ∧ a ≠ b := by
  dsimp [cc4SevenQPole, Cubic.GraphData.graphOfEdgeFinset]
  rw [fromRel_adj, Sym2.eq_swap]
  tauto

/-- Every closed walk `a b c d a` of length four in `Q` has `a = c` or `b = d`; the check is
split by the row `a / 8` (blocks `NoFourRows0` to `NoFourRows3`). -/
theorem cc4SevenQ_no_four : ∀ a b : Fin 32, cc4SevenQPole.graph.Adj a b → ∀ c : Fin 32,
    cc4SevenQPole.graph.Adj b c → ∀ d : Fin 32, cc4SevenQPole.graph.Adj c d →
    cc4SevenQPole.graph.Adj d a → a = c ∨ b = d := by
  intro a b hab c hbc d hcd hda
  rcases (show a.val / 8 = 0 ∨ a.val / 8 = 1 ∨ a.val / 8 = 2 ∨ a.val / 8 = 3 by
    have := a.isLt; omega) with h | h | h | h
  · exact cc4SevenQ_no_four_rows0 a h b hab c hbc d hcd hda
  · exact cc4SevenQ_no_four_rows1 a h b hab c hbc d hcd hda
  · exact cc4SevenQ_no_four_rows2 a h b hab c hbc d hcd hda
  · exact cc4SevenQ_no_four_rows3 a h b hab c hbc d hcd hda

/-- No triangle in `Q`; the check is split by the row `a / 8` (blocks `NoTriangleRows0` to
`NoTriangleRows3`). -/
theorem cc4SevenQ_no_triangle : ∀ a b c : Fin 32, cc4SevenQPole.graph.Adj a b →
    cc4SevenQPole.graph.Adj b c → ¬ cc4SevenQPole.graph.Adj c a := by
  intro a b c hab hbc hca
  rcases (show a.val / 8 = 0 ∨ a.val / 8 = 1 ∨ a.val / 8 = 2 ∨ a.val / 8 = 3 by
    have := a.isLt; omega) with h | h | h | h
  · exact cc4SevenQ_no_triangle_rows0 a h b c hab hbc hca
  · exact cc4SevenQ_no_triangle_rows1 a h b c hab hbc hca
  · exact cc4SevenQ_no_triangle_rows2 a h b c hab hbc hca
  · exact cc4SevenQ_no_triangle_rows3 a h b c hab hbc hca

theorem cc4SevenQ_no_triangle' (a b c : Fin 32) :
    ¬ (cc4SevenQPole.graph.Adj a b ∧ cc4SevenQPole.graph.Adj b c ∧
      cc4SevenQPole.graph.Adj c a) :=
  fun h => cc4SevenQ_no_triangle a b c h.1 h.2.1 h.2.2

theorem cc4SevenQ_no_four' (a b c d : Fin 32) (hac : a ≠ c) (hbd : b ≠ d) :
    ¬ (cc4SevenQPole.graph.Adj a b ∧ cc4SevenQPole.graph.Adj b c ∧
      cc4SevenQPole.graph.Adj c d ∧ cc4SevenQPole.graph.Adj d a) := by
  rintro ⟨h1, h2, h3, h4⟩
  rcases cc4SevenQ_no_four a b h1 c h2 d h3 h4 with h | h
  · exact hac h
  · exact hbd h

/-- The explicit five-cycle `0, 3, 13, 12, 14` of `Q`. -/
def cc4SevenQCycle5 : cc4SevenQPole.graph.Walk (0 : Fin 32) (0 : Fin 32) :=
  Walk.cons ((cc4SevenQ_adj_iff 0 3).2 ⟨by decide, by decide⟩)
    (Walk.cons ((cc4SevenQ_adj_iff 3 13).2 ⟨by decide, by decide⟩)
      (Walk.cons ((cc4SevenQ_adj_iff 13 12).2 ⟨by decide, by decide⟩)
        (Walk.cons ((cc4SevenQ_adj_iff 12 14).2 ⟨by decide, by decide⟩)
          (Walk.cons ((cc4SevenQ_adj_iff 14 0).2 ⟨by decide, by decide⟩) Walk.nil))))

theorem cc4SevenQCycle5_isCycle : cc4SevenQCycle5.IsCycle := by
  refine ⟨⟨⟨by decide⟩, fun h => by contradiction⟩, by decide⟩

theorem cc4SevenQCycle5_length : cc4SevenQCycle5.length = 5 := rfl

/-- The girth of `Q` is exactly five. -/
theorem cc4SevenQ_girth : cc4SevenQPole.graph.girth = 5 :=
  girth_eq_five_of_cycle cc4SevenQPole.graph cc4SevenQ_no_triangle' cc4SevenQ_no_four'
    cc4SevenQCycle5 cc4SevenQCycle5_isCycle cc4SevenQCycle5_length

theorem cc4SevenQ_five_le_girth : 5 ≤ cc4SevenQPole.graph.girth :=
  cc4SevenQ_girth.ge

end CC4SevenQGirth

end SnarkBounds
