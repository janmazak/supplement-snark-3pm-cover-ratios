module

public import Cubic.Multigraph.Handshake
public import Cubic.Multigraph.Connectivity
public import Cubic.Multigraph.Degree

@[expose] public section

/-!
# The multigraph cut identity

For a finite vertex set `S` of a multigraph with finitely many edges, the degrees of the vertices of
`S` count each edge with both ends in `S` twice (loops included), and each edge leaving `S` once:

`∑ x ∈ S, deg x = 2 * |inner S| + |δ S|`.

The identity is proved for the selected-degree version over an arbitrary finite selected edge set
`T`: `∑ x ∈ S, selectedDegree T x = 2 * |T ∩ inner S| + |T ∩ δ S|`. The shared names are:

* `Graph.innerEdges S`: the edges with both ends in `S` (loops at vertices of `S` included);
* `Graph.sum_selectedDegree_eq_two_mul_inner_add_boundary`: the selected identity;
* `Graph.sum_degree_eq_two_mul_inner_add_boundary`: the degree identity for `E(G)`;
* `Graph.sum_degree_eq_two_mul_ncard_edgeSet`: `∑ x ∈ V, deg x = 2 |E|`, with no loopless hypothesis;
* `Graph.ncard_inc_add_ncard_isLoopAt_eq_degree`: the incidence and loop counts at a vertex;
* `Graph.exists_isLink_of_mem_edgeBoundary_singleton`: an edge leaving a singleton has a far end.
-/

open Classical

namespace Graph

universe u v

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- The edges with both ends in `S`; a loop at a vertex of `S` is included. -/
def innerEdges (S : Set α) : Set β := {e | ∃ x ∈ S, ∃ y ∈ S, G.IsLink e x y}

theorem innerEdges_subset (S : Set α) : G.innerEdges S ⊆ E(G) := by
  rintro e ⟨x, _, y, _, h⟩
  exact h.edge_mem

/-- The incidence and loop indicators at `x` sum to the two end-indicators of the edge. -/
theorem inc_add_loop_eq_ite {e : β} {a b : α} (h : G.IsLink e a b) (x : α) :
    ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) : ℕ) =
      (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  classical
  simp only [inc_iff_of_isLink G h, isLoopAt_iff_of_isLink G h]
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2, add_comm]

/-- Summed over a finite vertex set, an edge with ends `a`, `b` contributes the number of its ends
in that set. -/
theorem sum_inc_add_loop_eq_ite {e : β} {a b : α} (h : G.IsLink e a b) (F : Finset α) :
    ∑ x ∈ F, ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) : ℕ) =
      (if a ∈ F then 1 else 0) + (if b ∈ F then 1 else 0) := by
  rw [Finset.sum_congr rfl (fun x _ => inc_add_loop_eq_ite G h x), Finset.sum_add_distrib]
  simp

theorem mem_innerEdges_iff {e : β} {a b : α} (h : G.IsLink e a b) (S : Set α) :
    e ∈ G.innerEdges S ↔ a ∈ S ∧ b ∈ S := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    rcases hxy.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hy, hx⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, h⟩

theorem mem_edgeBoundary_iff_of_isLink {e : β} {a b : α} (h : G.IsLink e a b) (S : Set α) :
    e ∈ G.edgeBoundary S ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    rcases hxy.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨a, ha, b, hb, h⟩
    · exact ⟨b, hb, a, ha, h.symm⟩

/-- A finite set counted through a finite superset of it. -/
theorem ncard_eq_sum_ite {A : Set β} (F : Finset β) (hA : A ⊆ ↑F) :
    A.ncard = ∑ e ∈ F, (if e ∈ A then 1 else 0) := by
  classical
  have hset : A = ↑(F.filter (· ∈ A)) := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 (hA hx), hx⟩)
    · intro hx
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  calc A.ncard = (↑(F.filter (· ∈ A)) : Set β).ncard := by rw [← hset]
    _ = (F.filter (· ∈ A)).card := Set.ncard_coe_finset _
    _ = ∑ e ∈ F, (if e ∈ A then 1 else 0) := by rw [Finset.card_filter]

/-- **Selected cut identity.** For a finite selected edge set `T` of actual edges and a finite
vertex set `S`, the selected degrees summed over `S` equal twice the selected inner edges plus the
selected boundary edges. -/
theorem sum_selectedDegree_eq_two_mul_inner_add_boundary {T : Set β} (hT : T ⊆ E(G))
    (hTf : T.Finite) {S : Set α} (hSf : S.Finite) :
    ∑ x ∈ hSf.toFinset, G.selectedDegree T x =
      2 * (T ∩ G.innerEdges S).ncard + (T ∩ G.edgeBoundary S).ncard := by
  classical
  rw [Finset.sum_congr rfl (fun x _ => selectedDegree_eq_sum hTf x), Finset.sum_comm]
  have hper : ∀ e ∈ hTf.toFinset,
      ∑ x ∈ hSf.toFinset, ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) : ℕ) =
        2 * (if e ∈ T ∩ G.innerEdges S then 1 else 0) +
          (if e ∈ T ∩ G.edgeBoundary S then 1 else 0) := by
    intro e he
    have heT : e ∈ T := (Set.Finite.mem_toFinset hTf).1 he
    obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet (hT heT)
    rw [sum_inc_add_loop_eq_ite G hab hSf.toFinset]
    simp only [Set.Finite.mem_toFinset]
    have hI : e ∈ T ∩ G.innerEdges S ↔ a ∈ S ∧ b ∈ S := by
      rw [Set.mem_inter_iff, mem_innerEdges_iff G hab]
      exact ⟨fun h => h.2, fun h => ⟨heT, h⟩⟩
    have hB : e ∈ T ∩ G.edgeBoundary S ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
      rw [Set.mem_inter_iff, mem_edgeBoundary_iff_of_isLink G hab]
      exact ⟨fun h => h.2, fun h => ⟨heT, h⟩⟩
    simp only [hI, hB]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
  have hA : T ∩ G.innerEdges S ⊆ ↑hTf.toFinset := by
    rw [Set.Finite.coe_toFinset]
    exact Set.inter_subset_left
  have hB : T ∩ G.edgeBoundary S ⊆ ↑hTf.toFinset := by
    rw [Set.Finite.coe_toFinset]
    exact Set.inter_subset_left
  rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, ← Finset.mul_sum,
    ncard_eq_sum_ite _ hA, ncard_eq_sum_ite _ hB]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun e _ => by congr)
  · exact Finset.sum_congr rfl (fun e _ => by congr)

/-- **Cut identity.** For a finite vertex set `S` of a multigraph with finitely many edges, the
degrees over `S` equal twice the number of edges with both ends in `S` (loops included) plus the
number of edges leaving `S`. -/
theorem sum_degree_eq_two_mul_inner_add_boundary (hE : E(G).Finite) {S : Set α} (hSf : S.Finite) :
    ∑ x ∈ hSf.toFinset, G.degree x = 2 * (G.innerEdges S).ncard + (G.edgeBoundary S).ncard := by
  have h := sum_selectedDegree_eq_two_mul_inner_add_boundary G (subset_refl E(G)) hE hSf
  rw [Set.inter_eq_right.mpr (innerEdges_subset G S),
    Set.inter_eq_right.mpr (edgeBoundary_subset (G := G) S)] at h
  simpa only [selectedDegree_edgeSet] using h

/-- Summing degrees over the vertex set counts every edge twice. -/
theorem sum_degree_eq_two_mul_ncard_edgeSet (hV : V(G).Finite) (hE : E(G).Finite) :
    ∑ x ∈ hV.toFinset, G.degree x = 2 * E(G).ncard := by
  have h := sum_degree_eq_two_mul_inner_add_boundary G hE hV
  have hin : G.innerEdges V(G) = E(G) := by
    ext e
    constructor
    · intro he
      exact innerEdges_subset G V(G) he
    · intro he
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
      exact ⟨x, hxy.left_mem, y, hxy.right_mem, hxy⟩
  have hbd : G.edgeBoundary V(G) = ∅ := by
    ext e
    constructor
    · rintro ⟨x, _, y, hy, hxy⟩
      exact absurd hxy.right_mem hy
    · intro he
      simp at he
  rw [hin, hbd, Set.ncard_empty] at h
  simpa using h

/-- The incidence and loop counts at a vertex add up to its degree. -/
theorem ncard_inc_add_ncard_isLoopAt_eq_degree (x : α) :
    {e | G.Inc e x}.ncard + {e | G.IsLoopAt e x}.ncard = G.degree x := by
  unfold degree
  simp only [← Nat.card_coe_set_eq]
  rfl

/-- An edge leaving a singleton `{v}` joins `v` to another vertex. -/
theorem exists_isLink_of_mem_edgeBoundary_singleton {e : β} {v : α}
    (he : e ∈ G.edgeBoundary {v}) : ∃ w, G.IsLink e v w ∧ w ≠ v := by
  obtain ⟨x, hx, y, hy, h⟩ := he
  have hx' : x = v := hx
  subst hx'
  exact ⟨y, h, fun h' => hy (Set.mem_singleton_iff.2 h')⟩

end Graph
