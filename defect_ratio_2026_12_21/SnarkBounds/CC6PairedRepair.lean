module

public import SnarkBounds.CC6Base
public import SnarkBounds.GraphProperties
public import SnarkBounds.CyclicConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Cubic.Matching.External.Edmonds

@[expose] public section


/-!
# Paired-block repair of the cyclic-connectivity-six construction

This file records the reordered base graph behind the word
`(A^(2*k) B^(2*l))^2`.  It deliberately stops at explicit, named proof
interfaces for the difficult graph-theoretic facts.  In particular, this is
not an axiom-bearing wrapper around the old grouped construction.
-/

namespace SnarkBounds

open Cubic.CircuitSuperposition

open Finset SimpleGraph

abbrev CC6PairedBaseVertex (k l : Nat) := CC6BaseVertex (2 * k) (2 * l) 1

def cc6PairedActiveCount (k : Nat) : Nat := 4 * k
def cc6PairedNeutralCount (l : Nat) : Nat := 4 * l
def cc6PairedCellCount (k l : Nat) : Nat := 4 * k + 4 * l
def cc6PairedHalfCellCount (k l : Nat) : Nat := 2 * k + 2 * l
def cc6PairedHalfLength (k l : Nat) : Nat := 10 * k + 2 * l
def cc6PairedLength (k l : Nat) : Nat := 2 * cc6PairedHalfLength k l

def cc6PairedParameterCondition (k l : Nat) : Prop :=
  0 < k ∧ (0 < l ∨ Odd k)

theorem cc6PairedLength_eq (k l : Nat) :
    cc6PairedLength k l = 20 * k + 4 * l := by
  dsimp [cc6PairedLength, cc6PairedHalfLength]
  ring

theorem cc6PairedCellCount_eq (k l : Nat) :
    cc6PairedCellCount k l = 2 * cc6PairedHalfCellCount k l := by
  dsimp [cc6PairedCellCount, cc6PairedHalfCellCount]
  ring

theorem cc6PairedLength_pos (k l : Nat) (hk : 0 < k) :
    0 < cc6PairedLength k l := by
  dsimp [cc6PairedLength, cc6PairedHalfLength]
  omega

theorem cc6PairedHalfLength_pos (k l : Nat) (hk : 0 < k) :
    0 < cc6PairedHalfLength k l := by
  dsimp [cc6PairedHalfLength]
  omega

theorem cc6PairedCircuitHalf_lt_two (k l : Nat) (hk : 0 < k)
    (i : Fin (cc6PairedLength k l)) :
    i.val / cc6PairedHalfLength k l < 2 := by
  apply (Nat.div_lt_iff_lt_mul (cc6PairedHalfLength_pos k l hk)).2
  simpa [cc6PairedLength] using i.isLt

theorem cc6PairedCircuitLocal_lt_half (k l : Nat) (hk : 0 < k)
    (i : Fin (cc6PairedLength k l)) :
    i.val % cc6PairedHalfLength k l < cc6PairedHalfLength k l :=
  Nat.mod_lt _ (cc6PairedHalfLength_pos k l hk)

/-! The new circuit order.  The underlying old base labels are retained,
but the circuit is read as two identical halves. -/

def cc6PairedCircuitVertex (k l : Nat) (hk : 0 < k)
    (i : Fin (cc6PairedLength k l)) : CC6PairedBaseVertex k l := by
  let H := cc6PairedHalfLength k l
  have hH : 0 < H := by
    dsimp [H, cc6PairedHalfLength]
    omega
  let h := i.val / H
  let j := i.val % H
  have hij : i.val < 2 * H := by
    simpa [cc6PairedLength, H] using i.isLt
  have hh : h < 2 := by
    apply (Nat.div_lt_iff_lt_mul hH).2
    exact hij
  have hjH : j < H := Nat.mod_lt _ hH
  by_cases hj : j < 10 * k
  · have hj5 : j / 5 < 2 * k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).2
      omega
    have hcell : h * (2 * k) + j / 5 < 2 * (2 * k) := by
      have h0 : h = 0 ∨ h = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.mp
          (Nat.lt_succ_iff.mp (by simpa using hh))
      rcases h0 with h0 | h1
      · simp [h0]
        omega
      · simp [h1]
        omega
    exact cc6ActiveBaseVertex (2 * k) (2 * l) 1
      ⟨h * (2 * k) + j / 5, by
        dsimp [cc6ActiveCellCount]
        exact hcell⟩
      (cc6P3CircuitVertex
        ⟨j % 5, Nat.mod_lt j (by decide : 0 < 5)⟩)
  · have hloc : j - 10 * k < 2 * l := by
      dsimp [H, cc6PairedHalfLength] at hjH
      omega
    have hcell : h * (2 * l) + (j - 10 * k) < 2 * (2 * l) := by
      have h0 : h = 0 ∨ h = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.mp
          (Nat.lt_succ_iff.mp (by simpa using hh))
      rcases h0 with h0 | h1
      · simp [h0]
        omega
      · simp [h1]
        omega
    exact cc6NeutralBaseVertex (2 * k) (2 * l) 1
      ⟨h * (2 * l) + (j - 10 * k), by
        dsimp [cc6NeutralCellCount]
        exact hcell⟩

/-! The physical cell order used for antipodal columns. -/

def cc6PairedCellEndVertex (k l : Nat) (hk : 0 < k)
    (q : Fin (cc6PairedCellCount k l)) : CC6PairedBaseVertex k l := by
  let H := cc6PairedHalfCellCount k l
  have hH : 0 < H := by
    dsimp [H, cc6PairedHalfCellCount]
    omega
  let h := q.val / H
  let j := q.val % H
  have hq : q.val < 2 * H := by
    rw [← cc6PairedCellCount_eq k l]
    simp
  have hh : h < 2 := by
    apply (Nat.div_lt_iff_lt_mul hH).2
    exact hq
  have hjH : j < H := by
    exact Nat.mod_lt _ hH
  have hj := Nat.mod_lt q.val hH
  by_cases hjA : j < 2 * k
  · have hc : h * (2 * k) + j < 2 * (2 * k) := by
      have h0 : h = 0 ∨ h = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.mp
          (Nat.lt_succ_iff.mp (by simpa using hh))
      rcases h0 with h0 | h1
      · simp [h0]
        omega
      · simp [h1]
        omega
    exact cc6ActiveBaseVertex (2 * k) (2 * l) 1
      ⟨h * (2 * k) + j, by
        dsimp [cc6ActiveCellCount]
        exact hc⟩ 3
  · dsimp [H, cc6PairedHalfCellCount] at hjA hjH
    have hc : h * (2 * l) + (j - 2 * k) < 2 * (2 * l) := by
      have h0 : h = 0 ∨ h = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.mp
          (Nat.lt_succ_iff.mp (by simpa using hh))
      rcases h0 with h0 | h1
      · simp [h0]
        omega
      · simp [h1]
        omega
    exact cc6NeutralBaseVertex (2 * k) (2 * l) 1
      ⟨h * (2 * l) + (j - 2 * k), by
        dsimp [cc6NeutralCellCount]
        exact hc⟩

/-! Raw reordered base relation: old P3 internal edges, the new cyclic
adjacency, and antipodal end-vertices in the new cell order. -/

def cc6PairedBaseRel (k l : Nat) (hk : 0 < k)
    [NeZero (cc6PairedLength k l)]
    (a b : CC6PairedBaseVertex k l) : Prop :=
  (∃ c : Fin (cc6ActiveCellCount (2 * k) 1),
    ∃ u v : CC6P3Vertex, cc6P3Graph.Adj u v ∧
      ((a = cc6ActiveBaseVertex (2 * k) (2 * l) 1 c u ∧
        b = cc6ActiveBaseVertex (2 * k) (2 * l) 1 c v) ∨
       (b = cc6ActiveBaseVertex (2 * k) (2 * l) 1 c u ∧
        a = cc6ActiveBaseVertex (2 * k) (2 * l) 1 c v))) ∨
  (∃ i : Fin (cc6PairedLength k l),
    (a = cc6PairedCircuitVertex k l hk i ∧
      b = cc6PairedCircuitVertex k l hk
        (circuitNext (cc6PairedLength k l) i)) ∨
    (b = cc6PairedCircuitVertex k l hk i ∧
      a = cc6PairedCircuitVertex k l hk
        (circuitNext (cc6PairedLength k l) i))) ∨
  (∃ i : Fin (cc6PairedHalfCellCount k l),
    let left : Fin (cc6PairedCellCount k l) :=
      ⟨i.val, by
        have hi := i.isLt
        rw [cc6PairedCellCount_eq k l]
        omega⟩
    let right : Fin (cc6PairedCellCount k l) :=
      ⟨i.val + cc6PairedHalfCellCount k l, by
        have hi := i.isLt
        rw [cc6PairedCellCount_eq k l]
        omega⟩
    (a = cc6PairedCellEndVertex k l hk left ∧
      b = cc6PairedCellEndVertex k l hk right) ∨
    (b = cc6PairedCellEndVertex k l hk left ∧
      a = cc6PairedCellEndVertex k l hk right))

noncomputable def cc6PairedBaseGraph (k l : Nat) (hk : 0 < k) :
    SimpleGraph (CC6PairedBaseVertex k l) :=
  if h : 0 < cc6PairedLength k l then
    letI : NeZero (cc6PairedLength k l) := ⟨Nat.ne_of_gt h⟩
    SimpleGraph.fromRel (cc6PairedBaseRel k l hk)
  else ⊥

/-! These are exact remaining proof targets for the eventual CircuitData
construction. -/

def cc6PairedCircuitVertex_injective_goal (k l : Nat) (hk : 0 < k) : Prop :=
  Function.Injective (cc6PairedCircuitVertex k l hk)

def cc6PairedCircuitAdj_goal (k l : Nat) (hk : 0 < k) : Prop :=
  letI : NeZero (cc6PairedLength k l) :=
    ⟨Nat.ne_of_gt (cc6PairedLength_pos k l hk)⟩
  ∀ i : Fin (cc6PairedLength k l),
      (cc6PairedBaseGraph k l hk).Adj (cc6PairedCircuitVertex k l hk i)
      (cc6PairedCircuitVertex k l hk
        (circuitNext (cc6PairedLength k l) i))

def cc6PairedCircuitData_goal (k l : Nat) (hk : 0 < k) : Prop :=
  cc6PairedCircuitVertex_injective_goal k l hk ∧
    cc6PairedCircuitAdj_goal k l hk

/-! Once the two local circuit obligations are supplied, this is the actual
`CircuitData` object consumed by the generic `circuitSuperposition` builder.
The constructor makes the dependency explicit and carries no proof by
itself. -/

noncomputable def cc6PairedCircuitData (k l : Nat) (hk : 0 < k)
    (hdata : cc6PairedCircuitVertex_injective_goal k l hk ∧
      cc6PairedCircuitAdj_goal k l hk) : CircuitData := by
  letI : NeZero (cc6PairedLength k l) :=
    ⟨Nat.ne_of_gt (cc6PairedLength_pos k l hk)⟩
  exact
    { BaseVertex := CC6PairedBaseVertex k l
      baseFintype := inferInstance
      baseDecidableEq := inferInstance
      baseGraph := cc6PairedBaseGraph k l hk
      baseDecidableAdj := Classical.decRel _
      length := cc6PairedLength k l
      length_pos := cc6PairedLength_pos k l hk
      circuitVertex := cc6PairedCircuitVertex k l hk
      circuitVertex_injective := hdata.1
      circuitAdj := hdata.2 }

noncomputable def cc6PairedGraph (k l : Nat) (hk : 0 < k)
    (hdata : cc6PairedCircuitVertex_injective_goal k l hk ∧
      cc6PairedCircuitAdj_goal k l hk) :
    SimpleGraph
      (CircuitSuperpositionVertex (cc6PairedCircuitData k l hk hdata)
        cc6ProperSuperedge) :=
  circuitSuperposition (cc6PairedCircuitData k l hk hdata) cc6ProperSuperedge

def cc6PairedGraph_card_goal (k l : Nat) (hk : 0 < k)
    (hdata : cc6PairedCircuitVertex_injective_goal k l hk ∧
      cc6PairedCircuitAdj_goal k l hk) : Prop :=
  Fintype.card
      (CircuitSuperpositionVertex (cc6PairedCircuitData k l hk hdata)
        cc6ProperSuperedge) = 396 * k + 76 * l

def cc6PairedCubic_goal (k l : Nat) (hk : 0 < k)
    (hdata : cc6PairedCircuitVertex_injective_goal k l hk ∧
      cc6PairedCircuitAdj_goal k l hk) : Prop :=
  letI : DecidableRel (cc6PairedGraph k l hk hdata).Adj :=
    Classical.decRel _
  IsCubic (cc6PairedGraph k l hk hdata)

/-! The finite P/N/T matching targets remain specified in the handoff
until a block-certificate type is added. A certificate must
carry three perfect matchings, its boundary state, the transition equation,
and its exact uncovered-edge count.  The intended three counts are 6, 0, 0.
The reflection target below is concrete and records the required involution
on the two half indices. -/

def cc6PairedHalfSwap (h : Fin 2) : Fin 2 :=
  ⟨1 - h.val, by omega⟩

theorem cc6PairedHalfSwap_involutive (h : Fin 2) :
    cc6PairedHalfSwap (cc6PairedHalfSwap h) = h := by
  fin_cases h <;> rfl

def cc6PairedCircuitGraphTarget (k l : Nat) (hk : 0 < k)
    (hdata : cc6PairedCircuitVertex_injective_goal k l hk ∧
      cc6PairedCircuitAdj_goal k l hk) : Prop :=
  cc6PairedGraph_card_goal k l hk hdata ∧
    cc6PairedCubic_goal k l hk hdata

def cc6PairedAttaining_goal (k l : Nat) (hk : 0 < k)
    (hdata : cc6PairedCircuitVertex_injective_goal k l hk ∧
      cc6PairedCircuitAdj_goal k l hk) : Prop := by
  let G := cc6PairedGraph k l hk hdata
  letI : DecidableRel G.Adj := Classical.decRel _
  exact ∃ M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
    (G.edgeFinset \ ((M0.1 ∪ M1.1) ∪ M2.1)).card = 6 * k

def cc6PairedLower_goal (k l : Nat) (hk : 0 < k)
    (hdata : cc6PairedCircuitVertex_injective_goal k l hk ∧
      cc6PairedCircuitAdj_goal k l hk) : Prop := by
  let G := cc6PairedGraph k l hk hdata
  letI : DecidableRel G.Adj := Classical.decRel _
  exact ∀ M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
    6 * k ≤ (G.edgeFinset \ ((M0.1 ∪ M1.1) ∪ M2.1)).card

def cc6PairedStructural_goal (k l : Nat) (hk : 0 < k)
    (hdata : cc6PairedCircuitVertex_injective_goal k l hk ∧
      cc6PairedCircuitAdj_goal k l hk) : Prop := by
  let G := cc6PairedGraph k l hk hdata
  letI : DecidableRel G.Adj := Classical.decRel _
  exact SimpleGraph.CyclicallyExactly G 6 ∧ G.girth = 6





end SnarkBounds
