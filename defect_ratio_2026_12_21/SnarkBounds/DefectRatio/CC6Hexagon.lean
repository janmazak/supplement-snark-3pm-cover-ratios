module

public import SnarkBounds.DefectRatio.CC6CutGraph
public import SnarkBounds.DefectRatio.CC6Construction
public import SnarkBounds.GraphIsoCoverage

@[expose] public section

namespace SnarkBounds.DefectRatio

open SimpleGraph

theorem p6YHexAdj (q : Fin 6) :
    p6Graph.Adj (⟨11 + 18 * q.val, by omega⟩ : Fin 118) ⟨12 + 18 * q.val, by omega⟩ := by
  have hm : 12 + 18 * q.val ∈ cc6P6AdjL.getD (11 + 18 * q.val) [] := by
    fin_cases q <;> decide
  rcases (p6AdjL_iff (⟨11 + 18 * q.val, by omega⟩ : Fin 118) (
      12 + 18 * q.val)).mp hm with ⟨hw, hadj⟩
  simpa using hadj

theorem p6YHexAdj1 (q : Fin 6) :
    p6Graph.Adj (⟨12 + 18 * q.val, by omega⟩ : Fin 118) ⟨26 + 18 * q.val, by omega⟩ := by
  have hm : 26 + 18 * q.val ∈ cc6P6AdjL.getD (12 + 18 * q.val) [] := by
    fin_cases q <;> decide
  rcases (p6AdjL_iff (⟨12 + 18 * q.val, by omega⟩ : Fin 118) (
      26 + 18 * q.val)).mp hm with ⟨hw, hadj⟩
  simpa using hadj

theorem p6YHexAdj2 (q : Fin 6) :
    p6Graph.Adj (⟨26 + 18 * q.val, by omega⟩ : Fin 118) ⟨17 + 18 * q.val, by omega⟩ := by
  have hm : 17 + 18 * q.val ∈ cc6P6AdjL.getD (26 + 18 * q.val) [] := by
    fin_cases q <;> decide
  rcases (p6AdjL_iff (⟨26 + 18 * q.val, by omega⟩ : Fin 118) (
      17 + 18 * q.val)).mp hm with ⟨hw, hadj⟩
  simpa using hadj

theorem p6YHexAdj3 (q : Fin 6) :
    p6Graph.Adj (⟨17 + 18 * q.val, by omega⟩ : Fin 118) ⟨16 + 18 * q.val, by omega⟩ := by
  have hm : 16 + 18 * q.val ∈ cc6P6AdjL.getD (17 + 18 * q.val) [] := by
    fin_cases q <;> decide
  rcases (p6AdjL_iff (⟨17 + 18 * q.val, by omega⟩ : Fin 118) (
      16 + 18 * q.val)).mp hm with ⟨hw, hadj⟩
  simpa using hadj

theorem p6YHexAdj4 (q : Fin 6) :
    p6Graph.Adj (⟨16 + 18 * q.val, by omega⟩ : Fin 118) ⟨25 + 18 * q.val, by omega⟩ := by
  have hm : 25 + 18 * q.val ∈ cc6P6AdjL.getD (16 + 18 * q.val) [] := by
    fin_cases q <;> decide
  rcases (p6AdjL_iff (⟨16 + 18 * q.val, by omega⟩ : Fin 118) (
      25 + 18 * q.val)).mp hm with ⟨hw, hadj⟩
  simpa using hadj

theorem p6YHexAdj5 (q : Fin 6) :
    p6Graph.Adj (⟨25 + 18 * q.val, by omega⟩ : Fin 118) ⟨11 + 18 * q.val, by omega⟩ := by
  have hm : 11 + 18 * q.val ∈ cc6P6AdjL.getD (25 + 18 * q.val) [] := by
    fin_cases q <;> decide
  rcases (p6AdjL_iff (⟨25 + 18 * q.val, by omega⟩ : Fin 118) (
      11 + 18 * q.val)).mp hm with ⟨hw, hadj⟩
  simpa using hadj

theorem n6YHexAdj (q : Fin 3) :
    n6Graph.Adj (⟨5 + 18 * q.val, by omega⟩ : Fin 58) ⟨6 + 18 * q.val, by omega⟩ := by
  have hm : 6 + 18 * q.val ∈ cc6N6AdjL.getD (5 + 18 * q.val) [] := by
    fin_cases q <;> decide
  rcases (n6AdjL_iff (⟨5 + 18 * q.val, by omega⟩ : Fin 58) (
      6 + 18 * q.val)).mp hm with ⟨hw, hadj⟩
  simpa using hadj

theorem n6YHexAdj1 (q : Fin 3) :
    n6Graph.Adj (⟨6 + 18 * q.val, by omega⟩ : Fin 58) ⟨20 + 18 * q.val, by omega⟩ := by
  have hm : 20 + 18 * q.val ∈ cc6N6AdjL.getD (6 + 18 * q.val) [] := by
    fin_cases q <;> decide
  rcases (n6AdjL_iff (⟨6 + 18 * q.val, by omega⟩ : Fin 58) (
      20 + 18 * q.val)).mp hm with ⟨hw, hadj⟩
  simpa using hadj

theorem n6YHexAdj2 (q : Fin 3) :
    n6Graph.Adj (⟨20 + 18 * q.val, by omega⟩ : Fin 58) ⟨11 + 18 * q.val, by omega⟩ := by
  have hm : 11 + 18 * q.val ∈ cc6N6AdjL.getD (20 + 18 * q.val) [] := by
    fin_cases q <;> decide
  rcases (n6AdjL_iff (⟨20 + 18 * q.val, by omega⟩ : Fin 58) (
      11 + 18 * q.val)).mp hm with ⟨hw, hadj⟩
  simpa using hadj

theorem n6YHexAdj3 (q : Fin 3) :
    n6Graph.Adj (⟨11 + 18 * q.val, by omega⟩ : Fin 58) ⟨10 + 18 * q.val, by omega⟩ := by
  have hm : 10 + 18 * q.val ∈ cc6N6AdjL.getD (11 + 18 * q.val) [] := by
    fin_cases q <;> decide
  rcases (n6AdjL_iff (⟨11 + 18 * q.val, by omega⟩ : Fin 58) (
      10 + 18 * q.val)).mp hm with ⟨hw, hadj⟩
  simpa using hadj

theorem n6YHexAdj4 (q : Fin 3) :
    n6Graph.Adj (⟨10 + 18 * q.val, by omega⟩ : Fin 58) ⟨19 + 18 * q.val, by omega⟩ := by
  have hm : 19 + 18 * q.val ∈ cc6N6AdjL.getD (10 + 18 * q.val) [] := by
    fin_cases q <;> decide
  rcases (n6AdjL_iff (⟨10 + 18 * q.val, by omega⟩ : Fin 58) (
      19 + 18 * q.val)).mp hm with ⟨hw, hadj⟩
  simpa using hadj

theorem n6YHexAdj5 (q : Fin 3) :
    n6Graph.Adj (⟨19 + 18 * q.val, by omega⟩ : Fin 58) ⟨5 + 18 * q.val, by omega⟩ := by
  have hm : 5 + 18 * q.val ∈ cc6N6AdjL.getD (19 + 18 * q.val) [] := by
    fin_cases q <;> decide
  rcases (n6AdjL_iff (⟨19 + 18 * q.val, by omega⟩ : Fin 58) (
      5 + 18 * q.val)).mp hm with ⟨hw, hadj⟩
  simpa using hadj

def p6YHexagon (q : Fin 6) : p6Graph.Walk
    (⟨11 + 18 * q.val, by omega⟩ : Fin 118) (⟨11 + 18 * q.val, by omega⟩ : Fin 118) :=
  Walk.cons (p6YHexAdj q) (Walk.cons (p6YHexAdj1 q) (Walk.cons (p6YHexAdj2 q)
    (Walk.cons (p6YHexAdj3 q) (Walk.cons (p6YHexAdj4 q)
      (Walk.cons (p6YHexAdj5 q) Walk.nil)))))

def n6YHexagon (q : Fin 3) : n6Graph.Walk
    (⟨5 + 18 * q.val, by omega⟩ : Fin 58) (⟨5 + 18 * q.val, by omega⟩ : Fin 58) :=
  Walk.cons (n6YHexAdj q) (Walk.cons (n6YHexAdj1 q) (Walk.cons (n6YHexAdj2 q)
    (Walk.cons (n6YHexAdj3 q) (Walk.cons (n6YHexAdj4 q)
      (Walk.cons (n6YHexAdj5 q) Walk.nil)))))

theorem p6YHexagon_isCycle (q : Fin 6) : (p6YHexagon q).IsCycle := by
  fin_cases q <;> refine ⟨⟨⟨by decide⟩, fun h => by contradiction⟩, by decide⟩

theorem n6YHexagon_isCycle (q : Fin 3) : (n6YHexagon q).IsCycle := by
  fin_cases q <;> refine ⟨⟨⟨by decide⟩, fun h => by contradiction⟩, by decide⟩

@[simp] theorem p6YHexagon_length (q : Fin 6) : (p6YHexagon q).length = 6 := by simp [p6YHexagon]

@[simp] theorem n6YHexagon_length (q : Fin 3) : (n6YHexagon q).length = 6 := by simp [n6YHexagon]

theorem cc6Pole_egirth_eq_six (L : CC6Letter) : (cc6PoleGraph L).egirth = 6 := by
  apply le_antisymm
  · cases L
    · exact (p6YHexagon_isCycle 0).egirth_le_length
    · exact (n6YHexagon_isCycle 0).egirth_le_length
  · rw [SimpleGraph.le_egirth]
    intro v p hp
    exact_mod_cast cc6Pole_no_short_cycle L p hp

theorem cc6Pole_has_hexagon (L : CC6Letter) :
    ∃ v, ∃ p : (cc6PoleGraph L).Walk v v, p.IsCycle ∧ p.length = 6 := by
  cases L
  · exact ⟨_, p6YHexagon 0, p6YHexagon_isCycle 0, p6YHexagon_length 0⟩
  · exact ⟨_, n6YHexagon 0, n6YHexagon_isCycle 0, n6YHexagon_length 0⟩

theorem cc6Word_has_hexagon {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    ∃ v, ∃ p : (cc6WordGraph W).Walk v v, p.IsCycle ∧ p.length = 6 := by
  let i : Fin ((k - 1) + 1) := ⟨0, by have hk := NeZero.pos k; omega⟩
  obtain ⟨v, p, hp, hl⟩ := cc6Pole_has_hexagon (W (Fin.cast
    (by have hk := NeZero.pos k; omega) i))
  exact ⟨cc6BlockWalkHom W i v, p.map (cc6BlockWalkHom W i),
    hp.map (cc6BlockWalkHom_injective W i), by rw [Walk.length_map, hl]⟩

/-- The interior Petersen-side copy of the flower, away from all connector terminals. -/
def p6InteriorY : Finset (Fin (cc6PoleSize .P)) :=
  Finset.univ.filter fun v : Fin (cc6PoleSize .P) => 46 ≤ v.val ∧ v.val ≤ 63

/-- The interior tetrahedron-side copy of the flower, away from all connector terminals. -/
def n6InteriorY : Finset (Fin (cc6PoleSize .N)) :=
  Finset.univ.filter fun v : Fin (cc6PoleSize .N) => 22 ≤ v.val ∧ v.val ≤ 39

theorem p6InteriorY_boundary_card : ((cc6PoleGraph .P).edgeBoundary p6InteriorY).card = 6 := by
  rw [cc6_poleBoundary_card_eq_countP]
  decide +kernel

theorem n6InteriorY_boundary_card : ((cc6PoleGraph .N).edgeBoundary n6InteriorY).card = 6 := by
  rw [cc6_poleBoundary_card_eq_countP]
  decide +kernel

def cc6InteriorYSet : (L : CC6Letter) → Finset (Fin (cc6PoleSize L))
  | .P => p6InteriorY
  | .N => n6InteriorY

theorem cc6InteriorY_boundary_card (L : CC6Letter) :
    ((cc6PoleGraph L).edgeBoundary (cc6InteriorYSet L)).card = 6 := by
  cases L
  · exact p6InteriorY_boundary_card
  · exact n6InteriorY_boundary_card

theorem cc6InteriorY_avoids_terminals (L : CC6Letter) (j : Fin 3) :
    cc6Left L j ∉ cc6InteriorYSet L ∧ cc6Right L j ∉ cc6InteriorYSet L := by
  cases L <;> fin_cases j <;> decide +kernel

/-!
G8 proof sketch: take the image of `cc6InteriorYSet (W i)` under
`cc6BlockWalkHom W i` as the ambient shore. The boundary sum formula reduces
its size to the pole count proved above: all other block pullbacks are empty,
and the junction terms vanish by `cc6InteriorY_avoids_terminals`. The cycle
inside the shore is `p6YHexagon 2` or `n6YHexagon 1`; a cycle from another Y
copy in the same block lies in the complement. The remaining work is to prove
the two support-containment facts and transport both walks to induced graphs.
-/

end SnarkBounds.DefectRatio

end
