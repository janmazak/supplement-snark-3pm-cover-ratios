module

public import Cubic.Multigraph.CutIdentity
public import Cubic.Multigraph.Matching

@[expose] public section

/-!
# Parity of edge boundaries

Two parity consequences of the multigraph cut identity `CutIdentity.lean`:

* `Graph.edgeBoundary_ncard_mod_two_of_cubic`: in a multigraph whose vertices in a finite set `X`
  have degree three, `|δ X| ≡ |X| (mod 2)`. Loops are allowed (they are counted twice in degrees).
* `Graph.matching_edgeBoundary_ncard_mod_two`: for a perfect matching `M` of a multigraph with
  finitely many edges, `|M ∩ δ X| ≡ |X| (mod 2)` for every finite vertex set `X` of vertices.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- The boundary of a finite set of cubic vertices has the parity of the set. -/
theorem edgeBoundary_ncard_mod_two_of_cubic (hE : E(G).Finite) {X : Set α} (hXf : X.Finite)
    (hC : ∀ v ∈ X, G.degree v = 3) :
    (G.edgeBoundary X).ncard % 2 = X.ncard % 2 := by
  have h := sum_degree_eq_two_mul_inner_add_boundary G hE hXf
  have hC' : ∀ v ∈ hXf.toFinset, G.degree v = 3 := fun v hv =>
    hC v ((Set.Finite.mem_toFinset hXf).1 hv)
  rw [Finset.sum_congr rfl hC', Finset.sum_const, smul_eq_mul] at h
  rw [Set.ncard_eq_toFinset_card X hXf]
  omega

/-- For a perfect matching `M`, the number of matching edges leaving a finite vertex set `X` of
vertices has the parity of `|X|`. -/
theorem matching_edgeBoundary_ncard_mod_two (hE : E(G).Finite) {M : Set β}
    (hM : G.IsPerfectMatching M) {X : Set α} (hX : X ⊆ V(G)) (hXf : X.Finite) :
    (M ∩ G.edgeBoundary X).ncard % 2 = X.ncard % 2 := by
  classical
  have hMf : M.Finite := hE.subset hM.1
  have h := sum_selectedDegree_eq_two_mul_inner_add_boundary G hM.1 hMf hXf
  have h1 : ∀ x ∈ hXf.toFinset, G.selectedDegree M x = 1 := by
    intro x hx
    have hxV : x ∈ V(G) := hX ((Set.Finite.mem_toFinset hXf).1 hx)
    obtain ⟨e, ⟨he, hinc⟩, huniq⟩ := hM.2.2 x hxV
    have hL : Nat.card {f : β // G.IsLoopAt f x ∧ f ∈ M} = 0 := by
      rw [Nat.card_eq_zero]
      left
      exact ⟨fun ⟨f, hl, hfM⟩ => hM.2.1 f hfM x hl⟩
    unfold selectedDegree
    rw [hL, add_zero, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨a, ha, haM⟩ ⟨b, hb, hbM⟩ => Subtype.ext ?_⟩, ⟨⟨e, hinc, he⟩⟩⟩
    exact (huniq a ⟨haM, ha⟩).trans (huniq b ⟨hbM, hb⟩).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [Set.ncard_eq_toFinset_card X hXf]
  omega

end Graph
