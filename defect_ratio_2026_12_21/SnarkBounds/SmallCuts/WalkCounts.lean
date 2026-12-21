module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card
public import SnarkBounds.StructuralBoundary

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If a family of walks has pairwise disjoint edge sets, then the number of
walks going from outside `S` to inside `S` is at most the number of available
boundary edges. Choose one boundary edge from each such walk; disjointness
makes these choices distinct. -/
theorem smallCut_walk_inward_count
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {m : ℕ}
    (l r : Fin m → V) (p : ∀ j, G.Walk (l j) (r j))
    (hdisj : ∀ ⦃i j⦄, i ≠ j →
      Disjoint (p i).edges.toFinset (p j).edges.toFinset)
    (E : Finset (Sym2 V))
    (hE : ∀ j e, e ∈ (p j).edges → e ∈ edgeBoundary G S → e ∈ E) :
    ((Finset.univ.filter fun j => r j ∈ S) \
      (Finset.univ.filter fun j => l j ∈ S)).card ≤ E.card := by
  classical
  let R := Finset.univ.filter fun j => r j ∈ S
  let L := Finset.univ.filter fun j => l j ∈ S
  let J := R \ L
  have h_cross : ∀ j ∈ J, ∃ e, e ∈ (p j).edges ∧ e ∈ edgeBoundary G S := by
    intro j hj
    have hjR : r j ∈ S := by simpa [J, R] using (Finset.mem_sdiff.mp hj).1
    have hjL : l j ∉ S := by
      intro h
      exact (Finset.mem_sdiff.mp hj).2 (by simp [L, h])
    obtain ⟨e, he, hb⟩ :=
      exists_boundary_edge_of_walk (p j).reverse hjR hjL
    exact ⟨e, by simpa [Walk.edges_reverse] using he, hb⟩
  choose edge hedge hb using h_cross
  let f : {j : Fin m // j ∈ J} → {e : Sym2 V // e ∈ E} := fun j =>
    ⟨edge j.1 j.2, hE j.1 (edge j.1 j.2) (hedge j.1 j.2) (hb j.1 j.2)⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hmemi : edge i.1 i.2 ∈ (p i.1).edges.toFinset := by
      simp [hedge i.1 i.2]
    have hmemj : edge j.1 j.2 ∈ (p j.1).edges.toFinset := by
      simp [hedge j.1 j.2]
    have heq : edge i.1 i.2 = edge j.1 j.2 := congrArg Subtype.val hij
    have hmemj' : edge i.1 i.2 ∈ (p j.1).edges.toFinset := by
      rw [heq]
      exact hmemj
    exact (Finset.disjoint_left.mp (hdisj hne)) hmemi hmemj'
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe J] at hcard
  simpa [J, R, L] using hcard

/-- Pairwise edge-disjoint walks can have different endpoint counts across a
cut by at most the number of boundary edges in `E`. Apply the inward count in
both directions and add the walks whose two endpoints lie on the same side. -/
theorem smallCut_walk_endpoint_counts
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {m : ℕ}
    (l r : Fin m → V) (p : ∀ j, G.Walk (l j) (r j))
    (hdisj : ∀ ⦃i j⦄, i ≠ j →
      Disjoint (p i).edges.toFinset (p j).edges.toFinset)
    (E : Finset (Sym2 V))
    (hE : ∀ j e, e ∈ (p j).edges → e ∈ edgeBoundary G S → e ∈ E) :
    ((Finset.univ.filter fun j => r j ∈ S).card ≤
      (Finset.univ.filter fun j => l j ∈ S).card + E.card) ∧
    ((Finset.univ.filter fun j => l j ∈ S).card ≤
      (Finset.univ.filter fun j => r j ∈ S).card + E.card) := by
  classical
  let R := Finset.univ.filter fun j => r j ∈ S
  let L := Finset.univ.filter fun j => l j ∈ S
  have h_in : (R \ L).card ≤ E.card := by
    exact smallCut_walk_inward_count G S l r p hdisj E hE
  have h_out : (L \ R).card ≤ E.card := by
    have h_symm : ∀ ⦃i j⦄, i ≠ j →
        Disjoint ((p i).reverse.edges.toFinset) ((p j).reverse.edges.toFinset) := by
      intro i j hij
      simpa [Walk.edges_reverse] using hdisj hij
    have hE' : ∀ j e, e ∈ (p j).reverse.edges →
        e ∈ edgeBoundary G S → e ∈ E := by
      intro j e he hb
      exact hE j e (by simpa [Walk.edges_reverse] using he) hb
    exact smallCut_walk_inward_count G S r l (fun j => (p j).reverse)
      h_symm E hE'
  constructor
  · have hcard : R.card ≤ (R \ L).card + L.card :=
      Finset.card_le_card_sdiff_add_card
    calc
      R.card ≤ (R \ L).card + L.card := hcard
      _ ≤ E.card + L.card := Nat.add_le_add_right h_in _
      _ = L.card + E.card := Nat.add_comm _ _
  · have hcard : L.card ≤ (L \ R).card + R.card :=
      Finset.card_le_card_sdiff_add_card
    calc
      L.card ≤ (L \ R).card + R.card := hcard
      _ ≤ E.card + R.card := Nat.add_le_add_right h_out _
      _ = R.card + E.card := Nat.add_comm _ _

end SnarkBounds
