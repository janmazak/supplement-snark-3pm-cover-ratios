module

public import SnarkBounds.CC4SevenAttainGlue
public import SnarkBounds.CC4SevenAttainLocal

@[expose] public section


/-!
# Attainment for the cc4 words `Q`, `N` (discharges `CC4SevenOpenAttained`)

Paper: `thm:cc4-transfer` (state `9 = 8*1+1`, both connectors of every seam in `M_1`).
The local triples of `CC4SevenAttainLocal` are glued along the circular word by
`CC4SevenAttainGlue.attain_exists`: member `1` is the junction edges together with the
internal part of member `0`, members `2` and `3` are internal.  Each letter contributes
`42` (`Q`) or `12` (`N`) covered edges, so the glued triple covers `42a + 12b` edges.
-/

namespace SnarkBounds

open SnarkBounds.CC4SevenAttainLocal

/-- The local triple of each letter at boundary state `9`. -/
def cc4SevenAttainSets : (L : CC4SevenLetter) → Fin 3 → Finset (Sym2 (cc4SevenPole L).Vertex)
  | .Q => qAttain
  | .N => nAttain

/-- Covered count of the local triple of each letter. -/
def cc4SevenAttainCount : CC4SevenLetter → Nat
  | .Q => 40
  | .N => 10

theorem cc4SevenQPole_edgeFinset : cc4SevenQPole.graph.edgeFinset = cc4SevenQEdges :=
  Cubic.GraphData.graphOfEdgeFinset_edgeFinset cc4SevenQEdges (by decide +kernel)

theorem cc4SevenAttain_wellFormed : ∀ L : CC4SevenLetter, (cc4SevenPole L).IsWellFormed
  | .Q => cc4SevenQ_wellFormed
  | .N => cc4NPole_wellFormed

theorem cc4SevenAttain_sub : ∀ (L : CC4SevenLetter) (k : Fin 3),
    cc4SevenAttainSets L k ⊆ (cc4SevenPole L).graph.edgeFinset
  | .Q, k => by
      show qAttain k ⊆ cc4SevenQPole.graph.edgeFinset
      rw [cc4SevenQPole_edgeFinset]
      exact qAttain_sub k
  | .N, k => by
      show nAttain k ⊆ cc4NPole.graph.edgeFinset
      rw [cc4NPole_edgeFinset_eq]
      exact nAttain_sub k

theorem cc4SevenAttain_deg : ∀ (L : CC4SevenLetter) (k : Fin 3) (z : (cc4SevenPole L).Vertex),
    ((cc4SevenAttainSets L k).filter (fun e => z ∈ e)).card +
      (if k = 0 then ((Finset.univ : Finset (Fin 2)).filter
          (fun l => (cc4SevenPole L).right l = z)).card +
        ((Finset.univ : Finset (Fin 2)).filter
          (fun l => (cc4SevenPole L).left l = z)).card else 0) = 1
  | .Q, k, z => qAttain_deg k z
  | .N, k, z => nAttain_deg k z

theorem cc4SevenAttain_cover : ∀ L : CC4SevenLetter,
    (cc4SevenAttainSets L 0 ∪ cc4SevenAttainSets L 1 ∪ cc4SevenAttainSets L 2).card =
      cc4SevenAttainCount L
  | .Q => qAttain_cover
  | .N => nAttain_cover

/-- The glued count `∑_i (c (W i) + 2)` is `42 a + 12 b`. -/
theorem cc4SevenAttain_sum {m : Nat} (W : Fin m → CC4SevenLetter) :
    ∑ i : Fin m, (cc4SevenAttainCount (W i) + 2) =
      42 * cc4SevenQCount W + 12 * cc4SevenNCount W := by
  unfold cc4SevenQCount cc4SevenNCount
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases h : W i <;> simp [cc4SevenAttainCount]

/-- Open obligation `CC4SevenOpen.attained`, discharged. -/
theorem cc4SevenOpenAttained_proved : CC4SevenOpenAttained := by
  intro n _ hn W
  obtain ⟨M1, M2, M3, h⟩ := CC4SevenAttainGlue.attain_exists (Q := cc4SevenPole) (W := W)
    cc4SevenAttain_wellFormed hn cc4SevenAttainCount cc4SevenAttain_sub
    cc4SevenAttain_deg cc4SevenAttain_cover
  exact ⟨M1, M2, M3, h.trans (cc4SevenAttain_sum W)⟩

end SnarkBounds
