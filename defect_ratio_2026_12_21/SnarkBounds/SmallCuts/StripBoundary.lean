module

public import SnarkBounds.SmallCuts.Model
public import SnarkBounds.BoundaryMembership

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.SmallCutComposition

variable {V : Type*} {G : SimpleGraph V} {n m : ℕ}

/-- Keeping just the strip and then inducing on its part `S` gives the same
induced graph as taking `S` directly in the circular composition. -/
def stripInducedIso [Fintype V]
    (D : SmallCutComposition G n m) (start : Fin (n + 1)) (len : ℕ)
    (S : Finset V) (hS : S ⊆ D.stripVertices start len) :
    G.induce (S : Set V) ≃g
      (G.induce (D.stripVertices start len : Set V)).induce {v | v.val ∈ S} where
  toEquiv :=
    { toFun := fun v => ⟨⟨v.val, hS v.property⟩, v.property⟩
      invFun := fun v => ⟨v.val.val, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

/-- The boundary of a shore `S` as seen within a consecutive strip. The first
part records crossing edges whose two ends lie in the strip. The second part
records edges leaving the strip at a vertex of `S`. -/
noncomputable def stripBoundary [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (D : SmallCutComposition G n m) (start : Fin (n + 1)) (len : ℕ)
    (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact (SimpleGraph.edgeBoundary G S).filter
      (fun e => ∀ v ∈ e, v ∈ D.stripVertices start len) ∪
    (SimpleGraph.edgeBoundary G (D.stripVertices start len)).filter
      (fun e => ∃ v ∈ e, v ∈ S)

/-- When `S` lies inside the strip, the explicit strip boundary consists of
exactly the edges of the ambient boundary of `S`. -/
lemma stripBoundary_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (D : SmallCutComposition G n m) (start : Fin (n + 1)) (len : ℕ)
    (S : Finset V) (hS : S ⊆ D.stripVertices start len) :
    D.stripBoundary start len S = SimpleGraph.edgeBoundary G S := by
  classical
  have hcross_mem {u v : V} (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S) :
      s(u, v) ∈ D.stripBoundary start len S := by
    by_cases hvStrip : v ∈ D.stripVertices start len
    · apply Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨
        (SnarkBounds.pair_mem_boundary_iff_adj G S u v).mpr
          ⟨huv, Or.inl ⟨hu, hv⟩⟩, ?_⟩))
      intro w hw
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hS hu
      · exact hvStrip
    · apply Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨
        (SnarkBounds.pair_mem_boundary_iff_adj G (D.stripVertices start len) u v).mpr
          ⟨huv, Or.inl ⟨hS hu, hvStrip⟩⟩, ?_⟩))
      exact ⟨u, by simp [Sym2.mem_iff], hu⟩
  ext e
  constructor
  · intro he
    obtain ⟨u, v, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
    change s(u, v) ∈
      (SimpleGraph.edgeBoundary G S).filter
          (fun e => ∀ w ∈ e, w ∈ D.stripVertices start len) ∪
        (SimpleGraph.edgeBoundary G (D.stripVertices start len)).filter
          (fun e => ∃ w ∈ e, w ∈ S) at he
    rcases Finset.mem_union.mp he with hfirst | hsecond
    · exact (Finset.mem_filter.mp hfirst).1
    · obtain ⟨hbound, hexists⟩ := Finset.mem_filter.mp hsecond
      obtain ⟨w, hw, hwS⟩ := hexists
      obtain ⟨hadj, hcross⟩ :=
        (SnarkBounds.pair_mem_boundary_iff_adj G (D.stripVertices start len) u v).mp hbound
      rcases hcross with ⟨huStrip, hvOut⟩ | ⟨hvStrip, huOut⟩
      · have hw_eq : w = u ∨ w = v := by simpa [Sym2.mem_iff] using hw
        rcases hw_eq with hwu | hwv
        · have huS : u ∈ S := by simpa [hwu] using hwS
          exact (SnarkBounds.pair_mem_boundary_iff_adj G S u v).mpr
            ⟨hadj, Or.inl ⟨huS, fun hvS => hvOut (hS hvS)⟩⟩
        · exact (False.elim (hvOut (by simpa [hwv] using hS hwS)))
      · have hw_eq : w = u ∨ w = v := by simpa [Sym2.mem_iff] using hw
        rcases hw_eq with hwu | hwv
        · exact (False.elim (huOut (by simpa [hwu] using hS hwS)))
        · have hvS : v ∈ S := by simpa [hwv] using hwS
          exact (SnarkBounds.pair_mem_boundary_iff_adj G S u v).mpr
            ⟨hadj, Or.inr ⟨hvS, fun huS => huOut (hS huS)⟩⟩
  · intro he
    obtain ⟨u, v, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
    change s(u, v) ∈ SimpleGraph.edgeBoundary G S at he
    obtain ⟨hadj, hcross⟩ :=
      (SnarkBounds.pair_mem_boundary_iff_adj G S u v).mp he
    rcases hcross with ⟨huS, hvOut⟩ | ⟨hvS, huOut⟩
    · exact hcross_mem hadj huS hvOut
    · have hmem := hcross_mem hadj.symm hvS huOut
      simpa [Sym2.eq_swap] using hmem

end SnarkBounds.SmallCutComposition
