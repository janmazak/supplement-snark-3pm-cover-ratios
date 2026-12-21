module

public import SnarkBounds.CC4SevenEighths
public import SnarkBounds.CC4SevenQLocal
public import SnarkBounds.CC4SevenNLocal
public import Mathlib.Data.List.GetD

@[expose] public section


/-!
# Label maps for the cc4 poles `Q` and `N`

The vertex types of `cc4SevenPole L` are `Fin 32` (for `Q`) and `Fin 8` (for `N`).  To index
the internal edges and the vertex constraints of a block by natural numbers, every local
vertex is written as a label `lab L v : Nat`, with inverse `vtx L`.  The bit order of the
internal edges is the one of the local matching tables (`qEdges`, `nEdgesNat`), and the
vertex constraints are the tables `qCons`, `nCons`.

The facts proved here are finite checks by `decide` (one per letter): the label
enumeration of the internal edges is exactly the edge set of the pole, it is injective, the
incidence of a label with an edge index agrees with the constraint table, exact constraints
occur only at nonterminals, and the terminal labels are pairwise distinct.
-/

namespace SnarkBounds.CC4SevenCharge

open SnarkBounds SnarkBounds.CC4SevenBits SnarkBounds.CC4SevenQLocal SnarkBounds.CC4SevenNLocal
open SimpleGraph

/-- Internal edges of `N` in bit order: the list of `cc4NEdges` (`CC4DilutionBase`). -/
def nEdgesNat : List (Nat × Nat) :=
  [(0, 1), (0, 5), (1, 2), (1, 6), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7)]

/-- Internal edges of a letter in bit order. -/
def edgesNat : CC4SevenLetter → List (Nat × Nat)
  | .Q => qEdges
  | .N => nEdgesNat

/-- Number of internal edges of a letter (`46` for `Q`, `10` for `N`). -/
def nInt (L : CC4SevenLetter) : Nat := (edgesNat L).length

/-- Vertex constraints of a letter, indexed by the vertex label. -/
def consOf : CC4SevenLetter → List (List Nat × Bool)
  | .Q => qCons
  | .N => nCons

/-- Number of vertices of a letter. -/
def nVert : CC4SevenLetter → Nat
  | .Q => 32
  | .N => 8

/-- Left terminal labels `(2,9)` of `Q` and `(2,3)` of `N`. -/
def leftLab : CC4SevenLetter → Fin 2 → Nat
  | .Q => ![2, 9]
  | .N => ![2, 3]

/-- Right terminal labels `(20,30)` of `Q` and `(0,4)` of `N`. -/
def rightLab : CC4SevenLetter → Fin 2 → Nat
  | .Q => ![20, 30]
  | .N => ![0, 4]

/-- The local vertex with label `a`. -/
def vtx : (L : CC4SevenLetter) → Nat → (cc4SevenPole L).Vertex
  | .Q, a => Fin.ofNat 32 a
  | .N, a => Fin.ofNat 8 a

/-- The label of a local vertex. -/
def lab : (L : CC4SevenLetter) → (cc4SevenPole L).Vertex → Nat
  | .Q, v => (v : Fin 32).val
  | .N, v => (v : Fin 8).val

/-- First label of the `k`-th internal edge of a letter. -/
def endA (L : CC4SevenLetter) (k : Nat) : Nat := ((edgesNat L).getD k (0, 0)).1

/-- Second label of the `k`-th internal edge of a letter. -/
def endB (L : CC4SevenLetter) (k : Nat) : Nat := ((edgesNat L).getD k (0, 0)).2

theorem vtx_lab (L : CC4SevenLetter) (v : (cc4SevenPole L).Vertex) : vtx L (lab L v) = v := by
  cases L
  · exact (by decide : ∀ v : Fin 32, Fin.ofNat 32 v.val = v) v
  · exact (by decide : ∀ v : Fin 8, Fin.ofNat 8 v.val = v) v

theorem lab_lt (L : CC4SevenLetter) (v : (cc4SevenPole L).Vertex) : lab L v < nVert L := by
  cases L
  · exact (v : Fin 32).isLt
  · exact (v : Fin 8).isLt

theorem cc4SevenPole_left (L : CC4SevenLetter) (ℓ : Fin 2) :
    (cc4SevenPole L).left ℓ = vtx L (leftLab L ℓ) := by
  cases L <;> fin_cases ℓ <;> rfl

theorem cc4SevenPole_right (L : CC4SevenLetter) (ℓ : Fin 2) :
    (cc4SevenPole L).right ℓ = vtx L (rightLab L ℓ) := by
  cases L <;> fin_cases ℓ <;> rfl

/-! ## Finite facts (one `decide` per letter) -/

theorem qEdges_length : (edgesNat .Q).length = 46 := by decide
theorem nEdges_length : (edgesNat .N).length = 10 := by decide

theorem edgesNat_lt_Q : ∀ k < 46, endA .Q k < 32 ∧ endB .Q k < 32 := by decide
theorem edgesNat_lt_N : ∀ k < 10, endA .N k < 8 ∧ endB .N k < 8 := by decide

theorem loopless_Q : ∀ v : Fin 32, s(v, v) ∉ cc4SevenQEdges := by decide +kernel
theorem loopless_N : ∀ v : Fin 8, s(v, v) ∉ cc4NEdges := by decide +kernel

/-- Every enumerated internal edge is an edge of the pole, and conversely. -/
theorem edge_Q_mem : ∀ k < 46, s((Fin.ofNat 32 (endA .Q k) : Fin 32), Fin.ofNat 32 (endB .Q k))
    ∈ cc4SevenQEdges := by
  decide +kernel

theorem edge_Q_cover : ∀ e ∈ cc4SevenQEdges, ∃ k < 46,
    e = s((Fin.ofNat 32 (endA .Q k) : Fin 32), Fin.ofNat 32 (endB .Q k)) := by
  decide +kernel

theorem edge_Q_inj : ∀ j < 46, ∀ k < 46,
    s((Fin.ofNat 32 (endA .Q j) : Fin 32), Fin.ofNat 32 (endB .Q j)) =
      s((Fin.ofNat 32 (endA .Q k) : Fin 32), Fin.ofNat 32 (endB .Q k)) → j = k := by
  decide +kernel

theorem edge_N_mem : ∀ k < 10, s((Fin.ofNat 8 (endA .N k) : Fin 8), Fin.ofNat 8 (endB .N k))
    ∈ cc4NEdges := by
  decide +kernel

theorem edge_N_cover : ∀ e ∈ cc4NEdges, ∃ k < 10,
    e = s((Fin.ofNat 8 (endA .N k) : Fin 8), Fin.ofNat 8 (endB .N k)) := by
  decide +kernel

theorem edge_N_inj : ∀ j < 10, ∀ k < 10,
    s((Fin.ofNat 8 (endA .N j) : Fin 8), Fin.ofNat 8 (endB .N j)) =
      s((Fin.ofNat 8 (endA .N k) : Fin 8), Fin.ofNat 8 (endB .N k)) → j = k := by
  decide +kernel

/-- Incidence of a vertex label with an edge index agrees with the constraint table. -/
theorem incidence_Q : ∀ a < 32, ∀ k < 46,
    (a = endA .Q k ∨ a = endB .Q k) ↔ k ∈ ((consOf .Q).getD a ([], true)).1 := by
  decide +kernel

theorem incidence_N : ∀ a < 8, ∀ k < 10,
    (a = endA .N k ∨ a = endB .N k) ↔ k ∈ ((consOf .N).getD a ([], true)).1 := by
  decide +kernel

/-- Exact constraints live only at nonterminal labels. -/
theorem exact_nonterminal_Q : ∀ a < 32, ((consOf .Q).getD a ([], true)).2 = true →
    ∀ ℓ : Fin 2, a ≠ leftLab .Q ℓ ∧ a ≠ rightLab .Q ℓ := by
  decide +kernel

theorem exact_nonterminal_N : ∀ a < 8, ((consOf .N).getD a ([], true)).2 = true →
    ∀ ℓ : Fin 2, a ≠ leftLab .N ℓ ∧ a ≠ rightLab .N ℓ := by
  decide +kernel

/-- The four terminals of each letter are pairwise distinct. -/
theorem terminals_distinct (L : CC4SevenLetter) (ℓ ℓ' : Fin 2) :
    leftLab L ℓ ≠ rightLab L ℓ' ∧ (ℓ ≠ ℓ' → leftLab L ℓ ≠ leftLab L ℓ' ∧ rightLab L ℓ ≠ rightLab L ℓ') := by
  cases L <;> fin_cases ℓ <;> fin_cases ℓ' <;> decide

/-- The constraint table has one entry per vertex. -/
theorem consOf_length (L : CC4SevenLetter) : (consOf L).length = nVert L := by
  cases L <;> rfl

theorem nInt_le (L : CC4SevenLetter) : nInt L ≤ 46 := by cases L <;> decide

theorem nInt_Q : nInt .Q = 46 := qEdges_length
theorem nInt_N : nInt .N = 10 := nEdges_length

theorem nVert_Q : nVert .Q = 32 := rfl
theorem nVert_N : nVert .N = 8 := rfl

theorem endA_lt (L : CC4SevenLetter) (k : Nat) (hk : k < nInt L) :
    endA L k < nVert L ∧ endB L k < nVert L := by
  cases L
  · have := edgesNat_lt_Q k (by simpa [nInt_Q] using hk)
    exact ⟨by simpa [nVert_Q] using this.1, by simpa [nVert_Q] using this.2⟩
  · have := edgesNat_lt_N k (by simpa [nInt_N] using hk)
    exact ⟨by simpa [nVert_N] using this.1, by simpa [nVert_N] using this.2⟩

/-- The enumerated internal edge `k` is an edge of the pole of the letter. -/
theorem edge_mem (L : CC4SevenLetter) (k : Nat) (hk : k < nInt L) :
    s(vtx L (endA L k), vtx L (endB L k)) ∈ (cc4SevenPole L).graph.edgeFinset := by
  cases L
  · rw [show (cc4SevenPole .Q).graph.edgeFinset = cc4SevenQEdges from
      Cubic.GraphData.graphOfEdgeFinset_edgeFinset _ loopless_Q]
    exact edge_Q_mem k (by simpa [nInt_Q] using hk)
  · rw [show (cc4SevenPole .N).graph.edgeFinset = cc4NEdges from
      Cubic.GraphData.graphOfEdgeFinset_edgeFinset _ loopless_N]
    exact edge_N_mem k (by simpa [nInt_N] using hk)

/-- Every internal edge of the pole is enumerated. -/
theorem edge_cover (L : CC4SevenLetter) (e : Sym2 (cc4SevenPole L).Vertex)
    (he : e ∈ (cc4SevenPole L).graph.edgeFinset) :
    ∃ k, k < nInt L ∧ e = s(vtx L (endA L k), vtx L (endB L k)) := by
  cases L
  · rw [show (cc4SevenPole .Q).graph.edgeFinset = cc4SevenQEdges from
      Cubic.GraphData.graphOfEdgeFinset_edgeFinset _ loopless_Q] at he
    obtain ⟨k, hk, hke⟩ := edge_Q_cover e he
    exact ⟨k, by simpa [nInt_Q] using hk, hke⟩
  · rw [show (cc4SevenPole .N).graph.edgeFinset = cc4NEdges from
      Cubic.GraphData.graphOfEdgeFinset_edgeFinset _ loopless_N] at he
    obtain ⟨k, hk, hke⟩ := edge_N_cover e he
    exact ⟨k, by simpa [nInt_N] using hk, hke⟩

/-- Distinct enumerated internal edges are distinct edges of the pole. -/
theorem edge_inj (L : CC4SevenLetter) (j k : Nat) (hj : j < nInt L) (hk : k < nInt L)
    (h : s(vtx L (endA L j), vtx L (endB L j)) = s(vtx L (endA L k), vtx L (endB L k))) :
    j = k := by
  cases L
  · exact edge_Q_inj j (by simpa [nInt_Q] using hj) k (by simpa [nInt_Q] using hk) h
  · exact edge_N_inj j (by simpa [nInt_N] using hj) k (by simpa [nInt_N] using hk) h

theorem incidence (L : CC4SevenLetter) (a : Nat) (ha : a < nVert L) (k : Nat) (hk : k < nInt L) :
    (a = endA L k ∨ a = endB L k) ↔ k ∈ ((consOf L).getD a ([], true)).1 := by
  cases L
  · exact incidence_Q a (by simpa [nVert_Q] using ha) k (by simpa [nInt_Q] using hk)
  · exact incidence_N a (by simpa [nVert_N] using ha) k (by simpa [nInt_N] using hk)

theorem exact_nonterminal (L : CC4SevenLetter) (a : Nat) (ha : a < nVert L)
    (hex : ((consOf L).getD a ([], true)).2 = true) (ℓ : Fin 2) :
    a ≠ leftLab L ℓ ∧ a ≠ rightLab L ℓ := by
  cases L
  · exact exact_nonterminal_Q a (by simpa [nVert_Q] using ha) hex ℓ
  · exact exact_nonterminal_N a (by simpa [nVert_N] using ha) hex ℓ

/-- Every constraint of a letter is the table entry of some vertex label. -/
theorem consOf_mem (L : CC4SevenLetter) (c : List Nat × Bool) (hc : c ∈ consOf L) :
    ∃ a, a < nVert L ∧ (consOf L).getD a ([], true) = c := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hc
  refine ⟨a, by rw [← consOf_length L]; exact ha, ?_⟩
  rw [List.getD_eq_getElem _ _ ha]

/-- Every constraint of `Q` is duplicate-free and has positions below `46`. -/
theorem cons_nodup_Q : ∀ a < 32, ((consOf .Q).getD a ([], true)).1.Nodup := by decide +kernel
theorem cons_lt_Q : ∀ a < 32, ∀ k ∈ ((consOf .Q).getD a ([], true)).1, k < 46 := by decide +kernel
theorem cons_nodup_N : ∀ a < 8, ((consOf .N).getD a ([], true)).1.Nodup := by decide +kernel
theorem cons_lt_N : ∀ a < 8, ∀ k ∈ ((consOf .N).getD a ([], true)).1, k < 10 := by decide +kernel

/-- The constraint of a vertex label, as a list of edge indices: duplicate-free, bounded, and
exactly the internal edges at that label. -/
theorem consOf_facts (L : CC4SevenLetter) (a : Nat) (ha : a < nVert L) :
    ((consOf L).getD a ([], true)).1.Nodup ∧
      (∀ k ∈ ((consOf L).getD a ([], true)).1, k < nInt L) ∧
      (∀ k, k < nInt L → (k ∈ ((consOf L).getD a ([], true)).1 ↔
        (a = endA L k ∨ a = endB L k))) := by
  refine ⟨?_, ?_, ?_⟩
  · cases L
    · exact cons_nodup_Q a (by simpa [nVert_Q] using ha)
    · exact cons_nodup_N a (by simpa [nVert_N] using ha)
  · cases L
    · intro k hk; have := cons_lt_Q a (by simpa [nVert_Q] using ha) k hk; simpa [nInt_Q] using this
    · intro k hk; have := cons_lt_N a (by simpa [nVert_N] using ha) k hk; simpa [nInt_N] using this
  · intro k hk
    exact (incidence L a ha k hk).symm

end SnarkBounds.CC4SevenCharge
