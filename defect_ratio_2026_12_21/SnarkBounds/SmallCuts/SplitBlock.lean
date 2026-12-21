module

public import SnarkBounds.StructuralBoundary
public import SnarkBounds.BoundaryMembership

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds

/-- If a connected bridgeless block has vertices on both sides of a shore,
then at least two of its edges cross that shore. An injective placement of the
block preserves this lower bound. -/
theorem smallCut_split_block_ge_two {V W : Type*} [DecidableEq V] [Fintype W]
    [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (f : W ↪ V)
    (hc : H.Connected) (hb : H.HasNoBridge) (S : Finset V)
    (E : Finset (Sym2 V))
    (hsplit : ∃ x y : W, f x ∈ S ∧ f y ∉ S)
    (hE : ∀ ⦃x y : W⦄, H.Adj x y → f x ∈ S → f y ∉ S → s(f x, f y) ∈ E) :
    2 ≤ E.card := by
  classical
  let X : Finset W := Finset.univ.filter (fun w => f w ∈ S)
  have hboundary : 2 ≤ (SimpleGraph.edgeBoundary H X).card := by
    obtain ⟨x, y, hx, hy⟩ := hsplit
    have hxX : x ∈ X := by simp [X, hx]
    have hyX : y ∉ X := by simp [X, hy]
    obtain ⟨p, _⟩ := hc.exists_isPath x y
    obtain ⟨e, _, he⟩ :=
      SnarkBounds.exists_boundary_edge_of_walk p hxX hyX
    have hpos : 0 < (SimpleGraph.edgeBoundary H X).card :=
      Finset.card_pos.mpr ⟨e, he⟩
    have hnotone : (SimpleGraph.edgeBoundary H X).card ≠ 1 :=
      SnarkBounds.hasNoOneBoundary_of_hasNoBridge H hb X
    omega
  let bnd : Finset (Sym2 W) := SimpleGraph.edgeBoundary H X
  let emb : Sym2 W ↪ Sym2 V := f.sym2Map
  have hmap_subset : bnd.map emb ⊆ E := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp he
    induction q using Sym2.ind with
    | _ x y =>
      have hxy : s(x, y) ∈ SimpleGraph.edgeBoundary H X := hq
      obtain ⟨hadj, hcross⟩ :=
        (SnarkBounds.pair_mem_boundary_iff_adj H X x y).mp hxy
      rcases hcross with hxycut | hyxcut
      · rcases hxycut with ⟨hxIn, hyOut⟩
        simpa [emb] using hE hadj (by simpa [X] using hxIn) (by simpa [X] using hyOut)
      · rcases hyxcut with ⟨hyIn, hxOut⟩
        have hedge := hE hadj.symm (by simpa [X] using hyIn) (by simpa [X] using hxOut)
        simpa [emb, Sym2.eq_swap] using hedge
  have hcard : (bnd.map emb).card = bnd.card := Finset.card_map emb
  calc
    2 ≤ bnd.card := by simpa [bnd] using hboundary
    _ = (bnd.map emb).card := hcard.symm
    _ ≤ E.card := Finset.card_le_card hmap_subset

end SnarkBounds
