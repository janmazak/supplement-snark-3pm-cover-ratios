module

public import SnarkBounds.DefectRatio.CC6Word
public import SnarkBounds.DefectRatio.PetersenCOddFactors
public import SnarkBounds.DefectRatio.CC6Unit
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Open-block potential bounds for `P_6` (`118`) and `N_6` (`58`) (`lem:cc6blocks`)

Formalizes Lemma `lem:cc6blocks` of `defect_ratio.tex`:
- For every open-block 3-matching triple `(a, b, c)` on `P_6`,
  `3 + boundaryH a.leftD b.leftD c.leftD <= openBlockUncov .P a b c + boundaryH a.rightD b.rightD c.rightD`.
- For every open-block 3-matching triple `(a, b, c)` on `N_6`,
  `boundaryH a.leftD b.leftD c.leftD <= openBlockUncov .N a b c + boundaryH a.rightD b.rightD c.rightD`.
- Explicit attaining witnesses from `common.json` with shared boundary state `[4, 2, 4]`,
  achieving uncovered count `3` on `P_6` and `0` on `N_6` with `boundaryH = 1`.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph Cubic.Petersen

/-! ## 1. Open-block perfect matchings and connector potential -/

/-- A perfect matching restricted to block `L` (`P_6` or `N_6`) together with its
left and right dangling connector incidences. -/
structure OpenBlockPM (L : CC6Letter) where
  intern : Finset (Sym2 (Fin (cc6PoleSize L)))
  intern_sub : intern ⊆ (cc6PoleGraph L).edgeFinset
  leftD : Fin 3 → Bool
  rightD : Fin 3 → Bool
  deg_one : ∀ v : Fin (cc6PoleSize L),
    (intern.filter (fun e => v ∈ e)).card +
    (∑ j : Fin 3, if leftD j = true ∧ cc6Left L j = v then 1 else 0) +
    (∑ j : Fin 3, if rightD j = true ∧ cc6Right L j = v then 1 else 0) = 1

/-- Number of charged edges of block `L` (internal links plus right-leaving
dangling edges) left uncovered by `(a, b, c)`. -/
def openBlockUncov (L : CC6Letter) (a b c : OpenBlockPM L) : Nat :=
  ((cc6PoleGraph L).edgeFinset.filter (fun e => e ∉ a.intern ∧ e ∉ b.intern ∧ e ∉ c.intern)).card +
  (∑ j : Fin 3, if a.rightD j = false ∧ b.rightD j = false ∧ c.rightD j = false then 1 else 0)

/-- Multiplicity of lane `j` among three boundary indicator vectors. -/
def boundaryMult (f0 f1 f2 : Fin 3 → Bool) (j : Fin 3) : Nat :=
  (if f0 j = true then 1 else 0) + (if f1 j = true then 1 else 0) + (if f2 j = true then 1 else 0)

/-- Potential `h(sigma)`: `1` iff all `3` connector edges are singletons and two
layers agree (equivalently one layer avoids all three connector edges). -/
def boundaryH (f0 f1 f2 : Fin 3 → Bool) : Nat :=
  if boundaryMult f0 f1 f2 0 = 1 ∧ boundaryMult f0 f1 f2 1 = 1 ∧ boundaryMult f0 f1 f2 2 = 1 ∧
      (¬ (f0 0 = true ∨ f0 1 = true ∨ f0 2 = true) ∨
       ¬ (f1 0 = true ∨ f1 1 = true ∨ f1 2 = true) ∨
       ¬ (f2 0 = true ∨ f2 1 = true ∨ f2 2 = true))
  then 1 else 0

private lemma sum_indicator_mem_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    (e : Sym2 V) (hnotdiag : ¬ e.IsDiag) :
    (∑ v : V, if v ∈ e then 1 else 0) = 2 := by
  rcases e with ⟨u, v⟩
  have huv : u ≠ v := fun h => hnotdiag (by subst h; simp)
  have hsum : (∑ x : V, if x ∈ s(u, v) then (1 : Nat) else 0) =
      ∑ x : V, ((if x = u then 1 else 0) + (if x = v then 1 else 0)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Sym2.mem_iff]
    by_cases hxu : x = u <;> by_cases hxv : x = v
    · exfalso; exact huv (hxu.symm.trans hxv)
    · simp [hxu, huv]
    · simp [hxv, huv.symm]
    · simp [hxu, hxv]
  rw [hsum, Finset.sum_add_distrib]
  simp

/-- Handshake parity on even-order blocks (`118` or `58`): left and right
connector parities of any `OpenBlockPM` are equal. -/
theorem openBlockPM_boundary_parity {L : CC6Letter} (M : OpenBlockPM L) :
    (∑ j : Fin 3, if M.leftD j = true then 1 else 0) % 2 =
    (∑ j : Fin 3, if M.rightD j = true then 1 else 0) % 2 := by
  have hsum : (∑ v : Fin (cc6PoleSize L),
      ((M.intern.filter (fun e => v ∈ e)).card +
        (∑ j : Fin 3, if M.leftD j = true ∧ cc6Left L j = v then 1 else 0) +
        (∑ j : Fin 3, if M.rightD j = true ∧ cc6Right L j = v then 1 else 0))) =
      ∑ _v : Fin (cc6PoleSize L), (1 : Nat) :=
    Finset.sum_congr rfl fun v _ => M.deg_one v
  have hcardV : (∑ _v : Fin (cc6PoleSize L), (1 : Nat)) = cc6PoleSize L := by
    simp
  have hint_sum :
      (∑ v : Fin (cc6PoleSize L), (M.intern.filter (fun e => v ∈ e)).card) = 2 * M.intern.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have heach : ∀ e ∈ M.intern, (∑ v : Fin (cc6PoleSize L), if v ∈ e then 1 else 0) = 2 :=
      fun e he => sum_indicator_mem_eq_two e
        ((cc6PoleGraph L).not_isDiag_of_mem_edgeSet ((cc6PoleGraph L).mem_edgeFinset.mp (M.intern_sub he)))
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  have hleft_sum :
      (∑ v : Fin (cc6PoleSize L), ∑ j : Fin 3, if M.leftD j = true ∧ cc6Left L j = v then 1 else 0) =
      ∑ j : Fin 3, if M.leftD j = true then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : M.leftD j = true
    · simp [hj, eq_comm]
    · simp [hj]
  have hright_sum :
      (∑ v : Fin (cc6PoleSize L), ∑ j : Fin 3, if M.rightD j = true ∧ cc6Right L j = v then 1 else 0) =
      ∑ j : Fin 3, if M.rightD j = true then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : M.rightD j = true
    · simp [hj, eq_comm]
    · simp [hj]
  simp only [Finset.sum_add_distrib] at hsum
  rw [hcardV, hint_sum, hleft_sum, hright_sum] at hsum
  cases L <;> dsimp [cc6PoleSize] at hsum <;> omega

/-! ## 2. Block slots and reflection for `P_6` and `N_6` -/

/-- Edges and dangling connectors of block `L`. -/
inductive PoleSlot (L : CC6Letter)
  | internal (e : Sym2 (Fin (cc6PoleSize L)))
  | left (j : Fin 3)
  | right (j : Fin 3)

/-- Decidable equality of `PoleSlot`, spelled out instead of `deriving DecidableEq`.
The derived instance casts along `h : e = e'` in its `isTrue` branch, and kernel reduction
(`decide +kernel`) gets stuck on that cast when `e` and `e'` are equal `Sym2` values with
different representatives (e.g. `s(a, b)` and `s(b, a)`). The instance below is the same relation. -/
instance instDecidableEqPoleSlot (L : CC6Letter) : DecidableEq (PoleSlot L) := fun a b =>
  match a, b with
  | .internal e, .internal e' =>
    if h : e = e' then isTrue (congrArg PoleSlot.internal h)
    else isFalse (fun h' => h (PoleSlot.internal.inj h'))
  | .left j, .left j' =>
    if h : j = j' then isTrue (congrArg PoleSlot.left h)
    else isFalse (fun h' => h (PoleSlot.left.inj h'))
  | .right j, .right j' =>
    if h : j = j' then isTrue (congrArg PoleSlot.right h)
    else isFalse (fun h' => h (PoleSlot.right.inj h'))
  | .internal _, .left _ => isFalse (by intro h; cases h)
  | .internal _, .right _ => isFalse (by intro h; cases h)
  | .left _, .internal _ => isFalse (by intro h; cases h)
  | .left _, .right _ => isFalse (by intro h; cases h)
  | .right _, .internal _ => isFalse (by intro h; cases h)
  | .right _, .left _ => isFalse (by intro h; cases h)

/-- Indicator for whether `M` contains slot `s`. -/
def slotMem {L : CC6Letter} (M : OpenBlockPM L) : PoleSlot L → Bool
  | .internal e => decide (e ∈ M.intern)
  | .left j => M.leftD j
  | .right j => M.rightD j

/-- Incidence predicate between a vertex `v` of `L` and a slot `s`. -/
def slotIncident (L : CC6Letter) (v : Fin (cc6PoleSize L)) : PoleSlot L → Bool
  | .internal e => decide (v ∈ e)
  | .left j => decide (v = cc6Left L j)
  | .right j => decide (v = cc6Right L j)

/-- Embed vertex `v : Fin 19` of the `q`-th unit `Z_q` (`q : Fin 6`) into `P_6`. -/
def p6UnitVert (q : Fin 6) (v : Fin 19) : Fin 118 :=
  if h : v.val < 18 then ⟨10 + 18 * q.val + v.val, by have := q.isLt; omega⟩
  else ⟨p6CycleVert q, by fin_cases q <;> decide⟩

/-- Embed vertex `v : Fin 19` of the `q`-th unit `Z_q` (`q : Fin 3`) into `N_6`. -/
def n6UnitVert (q : Fin 3) (v : Fin 19) : Fin 58 :=
  if h : v.val < 18 then ⟨4 + 18 * q.val + v.val, by have := q.isLt; omega⟩
  else ⟨n6CycleVert q, by fin_cases q <;> decide⟩

/-- Lift a Petersen edge into `Sym2 (Fin (cc6PoleSize .P))` (the `P_6` vertex type, which is `Fin 118`). -/
def petLiftEdge (e : Sym2 (Fin 10)) : Sym2 (Fin (cc6PoleSize .P)) :=
  e.map (fun x : Fin 10 => (⟨x.val, by show x.val < 118; omega⟩ : Fin (cc6PoleSize .P)))

private theorem petLiftEdge_injective : Function.Injective petLiftEdge := by
  intro e1 e2 h
  rcases e1 with ⟨a1, b1⟩
  rcases e2 with ⟨a2, b2⟩
  simp only [petLiftEdge, Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha : a1 = a2 := Fin.ext (Fin.mk.inj_iff.mp h1)
    have hb : b1 = b2 := Fin.ext (Fin.mk.inj_iff.mp h2)
    subst ha; subst hb; rfl
  · have ha : a1 = b2 := Fin.ext (Fin.mk.inj_iff.mp h1)
    have hb : b1 = a2 := Fin.ext (Fin.mk.inj_iff.mp h2)
    subst ha; subst hb; exact Sym2.eq_swap

/-- Map each edge index `idx : EdgeIndexU` (`0..31`) of unit `q : Fin 6` into a slot of `P_6`. -/
def p6UnitSlot (q : Fin 6) (idx : EdgeIndexU) : PoleSlot .P :=
  if h : idx.val < 25 then
    let ab := unitLinkEnds ⟨idx.val, h⟩
    .internal s(p6UnitVert q ab.1, p6UnitVert q ab.2)
  else if idx.val = 25 then
    if hq : q.val = 0 then .left 0
    else .internal s(p6UnitVert ⟨q.val - 1, by omega⟩ 0, p6UnitVert q 9)
  else if idx.val = 26 then
    if hq : q.val = 0 then .left 1
    else .internal s(p6UnitVert ⟨q.val - 1, by omega⟩ 1, p6UnitVert q 12)
  else if idx.val = 27 then
    if hq : q.val = 0 then .left 2
    else .internal s(p6UnitVert ⟨q.val - 1, by omega⟩ 14, p6UnitVert q 18)
  else if idx.val = 28 then
    .internal (petLiftEdge (petEdge (cycleIncIndices q).2.1))
  else if idx.val = 29 then
    if hq : q.val = 5 then .right 0
    else .internal s(p6UnitVert q 0, p6UnitVert ⟨q.val + 1, by omega⟩ 9)
  else if idx.val = 30 then
    if hq : q.val = 5 then .right 1
    else .internal s(p6UnitVert q 1, p6UnitVert ⟨q.val + 1, by omega⟩ 12)
  else
    if hq : q.val = 5 then .right 2
    else .internal s(p6UnitVert q 14, p6UnitVert ⟨q.val + 1, by omega⟩ 18)

/-- Map each edge index `idx : EdgeIndexU` (`0..31`) of unit `q : Fin 3` into a slot of `N_6`. -/
def n6UnitSlot (q : Fin 3) (idx : EdgeIndexU) : PoleSlot .N :=
  if h : idx.val < 25 then
    let ab := unitLinkEnds ⟨idx.val, h⟩
    .internal s(n6UnitVert q ab.1, n6UnitVert q ab.2)
  else if idx.val = 25 then
    if hq : q.val = 0 then .left 0
    else .internal s(n6UnitVert ⟨q.val - 1, by omega⟩ 0, n6UnitVert q 9)
  else if idx.val = 26 then
    if hq : q.val = 0 then .left 1
    else .internal s(n6UnitVert ⟨q.val - 1, by omega⟩ 1, n6UnitVert q 12)
  else if idx.val = 27 then
    if hq : q.val = 0 then .left 2
    else .internal s(n6UnitVert ⟨q.val - 1, by omega⟩ 14, n6UnitVert q 18)
  else if idx.val = 28 then
    .internal s(Fin.ofNat 58 (n6CycleVert q), (3 : Fin 58))
  else if idx.val = 29 then
    if hq : q.val = 2 then .right 0
    else .internal s(n6UnitVert q 0, n6UnitVert ⟨q.val + 1, by omega⟩ 9)
  else if idx.val = 30 then
    if hq : q.val = 2 then .right 1
    else .internal s(n6UnitVert q 1, n6UnitVert ⟨q.val + 1, by omega⟩ 12)
  else
    if hq : q.val = 2 then .right 2
    else .internal s(n6UnitVert q 14, n6UnitVert ⟨q.val + 1, by omega⟩ 18)

private def isP6InternalEdge (e : Sym2 (Fin 118)) : Bool :=
  (List.finRange 174).any fun i => decide (s((p6LinkEnds i).1, (p6LinkEnds i).2) = e)

private def isN6InternalEdge (e : Sym2 (Fin 58)) : Bool :=
  (List.finRange 84).any fun i => decide (s((n6LinkEnds i).1, (n6LinkEnds i).2) = e)

private theorem isP6InternalEdge_iff (e : Sym2 (Fin 118)) :
    isP6InternalEdge e = true ↔ e ∈ (cc6PoleGraph .P).edgeFinset := by
  change ((List.finRange 174).any fun i => decide (s((p6LinkEnds i).1, (p6LinkEnds i).2) = e)) = true ↔
    e ∈ p6Graph.edgeFinset
  rw [p6Graph_edgeFinset, p6EdgesFinset, List.mem_toFinset, List.mem_map, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, of_decide_eq_true he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, decide_eq_true he⟩

private theorem isN6InternalEdge_iff (e : Sym2 (Fin 58)) :
    isN6InternalEdge e = true ↔ e ∈ (cc6PoleGraph .N).edgeFinset := by
  change ((List.finRange 84).any fun i => decide (s((n6LinkEnds i).1, (n6LinkEnds i).2) = e)) = true ↔
    e ∈ n6Graph.edgeFinset
  rw [n6Graph_edgeFinset, n6EdgesFinset, List.mem_toFinset, List.mem_map, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, of_decide_eq_true he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, decide_eq_true he⟩

/-! ### Finite geometric reflections for `P_6` -/

private theorem p6UnitSlot_inj_check :
    (List.finRange 6).all (fun q => (List.finRange 32).all fun i =>
      (List.finRange 32).all fun j => decide (p6UnitSlot q i = p6UnitSlot q j → i = j)) = true := by
  decide +kernel

private theorem p6UnitSlot_inc_fwd_check :
    (List.finRange 6).all (fun q => (List.finRange 19).all fun v =>
      (List.finRange 32).all fun idx =>
        decide (unitIncidentB v idx = true → slotIncident .P (p6UnitVert q v) (p6UnitSlot q idx) = true)) = true := by
  decide +kernel

private theorem p6UnitSlot_inc_rev_edge_check :
    p6Links.all (fun ab =>
      let e : Sym2 (Fin 118) := s(Fin.ofNat 118 ab.1, Fin.ofNat 118 ab.2)
      (List.finRange 6).all fun q => (List.finRange 19).all fun v =>
        !(decide (p6UnitVert q v ∈ e)) ||
        (List.finRange 32).any fun idx => unitIncidentB v idx && decide (p6UnitSlot q idx = .internal e)) = true := by
  decide +kernel

private theorem p6UnitSlot_inc_rev_left_check :
    (List.finRange 3).all (fun j =>
      (List.finRange 6).all fun q => (List.finRange 19).all fun v =>
        !(decide ((p6UnitVert q v).val = (cc6Left .P j).val)) ||
        (List.finRange 32).any fun idx => unitIncidentB v idx && decide (p6UnitSlot q idx = .left j)) = true := by
  decide +kernel

private theorem p6UnitSlot_inc_rev_right_check :
    (List.finRange 3).all (fun j =>
      (List.finRange 6).all fun q => (List.finRange 19).all fun v =>
        !(decide ((p6UnitVert q v).val = (cc6Right .P j).val)) ||
        (List.finRange 32).any fun idx => unitIncidentB v idx && decide (p6UnitSlot q idx = .right j)) = true := by
  decide +kernel

private def p6ChargedIndices : List EdgeIndexU :=
  (List.finRange 32).filter fun idx => decide (idx.val < 25 ∨ 28 ≤ idx.val)

private theorem p6_link_partition_check :
    p6Links.all (fun ab =>
      let e : Sym2 (Fin (cc6PoleSize .P)) := s(Fin.ofNat 118 ab.1, Fin.ofNat 118 ab.2)
      ([9, 11, 12] : List (Fin 15)).any (fun pi => decide (petLiftEdge (petEdge pi) = e)) ||
      (List.finRange 6).any fun q => p6ChargedIndices.any fun idx =>
        decide (p6UnitSlot q idx = .internal e)) = true := by
  decide +kernel

/-- Every edge of `cc6PoleGraph .P` is the lift of a link of `p6Links`. -/
private theorem p6_edge_is_link (e : Sym2 (Fin 118)) (he : e ∈ (cc6PoleGraph .P).edgeFinset) :
    ∃ ab ∈ p6Links, s(Fin.ofNat 118 ab.1, Fin.ofNat 118 ab.2) = e := by
  have he' : e ∈ p6EdgesFinset := by rwa [← p6Graph_edgeFinset]
  rw [p6EdgesFinset_eq_map, List.mem_toFinset, List.mem_map] at he'
  obtain ⟨ab, hab, heq⟩ := he'
  exact ⟨ab, hab, heq⟩

private theorem p6_link_far_or_charged (e : Sym2 (Fin 118)) (he : e ∈ (cc6PoleGraph .P).edgeFinset) :
    (∃ pe ∈ farStarEdges, petLiftEdge pe = e) ∨
    (∃ q : Fin 6, ∃ idx : EdgeIndexU, (idx.val < 25 ∨ 28 ≤ idx.val) ∧ p6UnitSlot q idx = .internal e) := by
  have he' : e ∈ p6EdgesFinset := by rwa [← p6Graph_edgeFinset]
  rw [p6EdgesFinset_eq_map, List.mem_toFinset, List.mem_map] at he'
  obtain ⟨ab, hab, rfl⟩ := he'
  have hchk := List.all_eq_true.mp p6_link_partition_check ab hab
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨pi, hpi, heq⟩ | ⟨q, _, idx, hidx, heq⟩
  · left
    refine ⟨petEdge pi, ?_, heq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi
    rcases hpi with rfl | rfl | rfl <;> simp [farStarEdges]
  · right
    simp only [p6ChargedIndices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hidx
    exact ⟨q, idx, hidx, heq⟩

private theorem p6UnitSlot_join_eq (q : Fin 6) (hq : q.val < 5) (l : Fin 3) :
    p6UnitSlot q ⟨29 + l.val, by omega⟩ = p6UnitSlot ⟨q.val + 1, by omega⟩ ⟨25 + l.val, by omega⟩ := by
  fin_cases q <;> fin_cases l <;> first | omega | decide +revert

private theorem p6UnitSlot_spoke_eq (q : Fin 6) :
    p6UnitSlot q 28 = .internal (petLiftEdge (petEdge (cycleIncIndices q).2.1)) := by
  fin_cases q <;> decide

private theorem p6UnitSlot_left_eq (l : Fin 3) :
    p6UnitSlot 0 ⟨25 + l.val, by omega⟩ = .left l := by
  fin_cases l <;> decide

private theorem p6UnitSlot_right_eq (l : Fin 3) :
    p6UnitSlot 5 ⟨29 + l.val, by omega⟩ = .right l := by
  fin_cases l <;> decide

/-! ### Finite geometric reflections for `N_6` -/

private theorem n6UnitSlot_inj_check :
    (List.finRange 3).all (fun q => (List.finRange 32).all fun i =>
      (List.finRange 32).all fun j => decide (n6UnitSlot q i = n6UnitSlot q j → i = j)) = true := by
  decide +kernel

private theorem n6UnitSlot_inc_fwd_check :
    (List.finRange 3).all (fun q => (List.finRange 19).all fun v =>
      (List.finRange 32).all fun idx =>
        decide (unitIncidentB v idx = true → slotIncident .N (n6UnitVert q v) (n6UnitSlot q idx) = true)) = true := by
  decide +kernel

private theorem n6UnitSlot_inc_rev_edge_check :
    (List.finRange 84).all (fun k =>
      let e := s((n6LinkEnds k).1, (n6LinkEnds k).2)
      (List.finRange 3).all fun q => (List.finRange 19).all fun v =>
        !(decide (n6UnitVert q v ∈ e)) ||
        (List.finRange 32).any fun idx => unitIncidentB v idx && decide (n6UnitSlot q idx = .internal e)) = true := by
  decide +kernel

private theorem n6UnitSlot_inc_rev_left_check :
    (List.finRange 3).all (fun j =>
      (List.finRange 3).all fun q => (List.finRange 19).all fun v =>
        !(decide ((n6UnitVert q v).val = (cc6Left .N j).val)) ||
        (List.finRange 32).any fun idx => unitIncidentB v idx && decide (n6UnitSlot q idx = .left j)) = true := by
  decide +kernel

private theorem n6UnitSlot_inc_rev_right_check :
    (List.finRange 3).all (fun j =>
      (List.finRange 3).all fun q => (List.finRange 19).all fun v =>
        !(decide ((n6UnitVert q v).val = (cc6Right .N j).val)) ||
        (List.finRange 32).any fun idx => unitIncidentB v idx && decide (n6UnitSlot q idx = .right j)) = true := by
  decide +kernel

private theorem n6_link_partition_check :
    (List.finRange 84).all (fun k =>
      let e := s((n6LinkEnds k).1, (n6LinkEnds k).2)
      (List.finRange 3).any fun q => p6ChargedIndices.any fun idx =>
        decide (n6UnitSlot q idx = .internal e)) = true := by
  decide +kernel

/-- Every edge of `cc6PoleGraph .N` is the lift of a link index `k : Fin 84`. -/
private theorem n6_edge_is_link (e : Sym2 (Fin 58)) (he : e ∈ (cc6PoleGraph .N).edgeFinset) :
    ∃ k : Fin 84, s((n6LinkEnds k).1, (n6LinkEnds k).2) = e := by
  have he' : e ∈ n6EdgesFinset := by rwa [← n6Graph_edgeFinset]
  rw [n6EdgesFinset, List.mem_toFinset, List.mem_map] at he'
  obtain ⟨k, _, heq⟩ := he'
  exact ⟨k, heq⟩

private theorem n6_link_charged (e : Sym2 (Fin 58)) (he : e ∈ (cc6PoleGraph .N).edgeFinset) :
    ∃ q : Fin 3, ∃ idx : EdgeIndexU, (idx.val < 25 ∨ 28 ≤ idx.val) ∧ n6UnitSlot q idx = .internal e := by
  have he' : e ∈ n6EdgesFinset := by rwa [← n6Graph_edgeFinset]
  rw [n6EdgesFinset, List.mem_toFinset, List.mem_map] at he'
  obtain ⟨k, hk, rfl⟩ := he'
  have hchk := List.all_eq_true.mp n6_link_partition_check k hk
  simp only [List.any_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨q, _, idx, hidx, heq⟩ := hchk
  simp only [p6ChargedIndices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hidx
  exact ⟨q, idx, hidx, heq⟩

private theorem n6UnitSlot_join_eq (q : Fin 3) (hq : q.val < 2) (l : Fin 3) :
    n6UnitSlot q ⟨29 + l.val, by omega⟩ = n6UnitSlot ⟨q.val + 1, by omega⟩ ⟨25 + l.val, by omega⟩ := by
  fin_cases q <;> fin_cases l <;> first | omega | decide +revert

private theorem n6UnitSlot_left_eq (l : Fin 3) :
    n6UnitSlot 0 ⟨25 + l.val, by omega⟩ = .left l := by
  fin_cases l <;> decide

private theorem n6UnitSlot_right_eq (l : Fin 3) :
    n6UnitSlot 2 ⟨29 + l.val, by omega⟩ = .right l := by
  fin_cases l <;> decide

/-! ## 3. Pulling open-block matchings back to 19-vertex units -/

/-- Pull an open-block matching on `P_6` back to its `q`-th 19-vertex unit `Z_q`. -/
def pullUnitP (M : OpenBlockPM .P) (q : Fin 6) : Finset EdgeIndexU :=
  Finset.univ.filter fun idx => slotMem M (p6UnitSlot q idx) = true

/-- Pull an open-block matching on `N_6` back to its `q`-th 19-vertex unit `Z_q`. -/
def pullUnitN (M : OpenBlockPM .N) (q : Fin 3) : Finset EdgeIndexU :=
  Finset.univ.filter fun idx => slotMem M (n6UnitSlot q idx) = true

private lemma sum_three_eq_sum_fin3 (M : OpenBlockPM L) :
    ((M.intern.filter (fun e => v ∈ e)).card +
     (∑ j : Fin 3, if M.leftD j = true ∧ cc6Left L j = v then 1 else 0) +
     (∑ j : Fin 3, if M.rightD j = true ∧ cc6Right L j = v then 1 else 0)) = 1 →
    (M.intern.filter (fun e => v ∈ e)).card +
    ((Finset.univ : Finset (Fin 3)).filter fun j => M.leftD j = true ∧ v = cc6Left L j).card +
    ((Finset.univ : Finset (Fin 3)).filter fun j => M.rightD j = true ∧ v = cc6Right L j).card = 1 := by
  intro h
  have hL : ((Finset.univ : Finset (Fin 3)).filter fun j => M.leftD j = true ∧ v = cc6Left L j).card =
      ∑ j : Fin 3, if M.leftD j = true ∧ cc6Left L j = v then 1 else 0 := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => if_congr
      ⟨fun hh => ⟨hh.1, hh.2.symm⟩, fun hh => ⟨hh.1, hh.2.symm⟩⟩ rfl rfl
  have hR : ((Finset.univ : Finset (Fin 3)).filter fun j => M.rightD j = true ∧ v = cc6Right L j).card =
      ∑ j : Fin 3, if M.rightD j = true ∧ cc6Right L j = v then 1 else 0 := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => if_congr
      ⟨fun hh => ⟨hh.1, hh.2.symm⟩, fun hh => ⟨hh.1, hh.2.symm⟩⟩ rfl rfl
  rw [hL, hR]
  exact h

theorem pullUnitP_isPM (M : OpenBlockPM .P) (q : Fin 6) : IsPerfectMatchingU (pullUnitP M q) := by
  intro v
  let u : Fin (cc6PoleSize .P) := p6UnitVert q v
  let A := M.intern.filter (fun e => u ∈ e)
  let B := (Finset.univ : Finset (Fin 3)).filter (fun j => M.leftD j = true ∧ u = cc6Left .P j)
  let C := (Finset.univ : Finset (Fin 3)).filter (fun j => M.rightD j = true ∧ u = cc6Right .P j)
  let S : Finset (PoleSlot .P) :=
    A.map ⟨PoleSlot.internal, fun _ _ h => by cases h; rfl⟩ ∪
    B.map ⟨PoleSlot.left, fun _ _ h => by cases h; rfl⟩ ∪
    C.map ⟨PoleSlot.right, fun _ _ h => by cases h; rfl⟩
  have hd1 : Disjoint (A.map ⟨PoleSlot.internal, fun _ _ h => by cases h; rfl⟩)
      (B.map ⟨PoleSlot.left, fun _ _ h => by cases h; rfl⟩) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  have hd2 : Disjoint (A.map ⟨PoleSlot.internal, fun _ _ h => by cases h; rfl⟩ ∪
      B.map ⟨PoleSlot.left, fun _ _ h => by cases h; rfl⟩)
      (C.map ⟨PoleSlot.right, fun _ _ h => by cases h; rfl⟩) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_union, Finset.mem_map] at h1 h2
    rcases h2 with ⟨_, _, h⟩
    rcases h1 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'.trans h.symm
  have hS_card : S.card = 1 := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_map, Finset.card_map, Finset.card_map]
    dsimp [A, B, C]
    exact sum_three_eq_sum_fin3 M (M.deg_one u)
  rw [← hS_card]
  apply Finset.card_bij (fun idx _ => p6UnitSlot q idx)
  · intro idx hidx
    simp only [Finset.mem_filter, pullUnitP, Finset.mem_univ, true_and] at hidx
    rcases hidx with ⟨hmem, hinc⟩
    have hsi : slotIncident .P u (p6UnitSlot q idx) = true := by
      have h1 := List.all_eq_true.mp p6UnitSlot_inc_fwd_check q (List.mem_finRange q)
      have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
      have h3 := List.all_eq_true.mp h2 idx (List.mem_finRange idx)
      exact of_decide_eq_true h3 hinc
    cases hsp : p6UnitSlot q idx with
    | internal e =>
      rw [hsp] at hmem hsi
      simp only [slotMem, decide_eq_true_eq] at hmem
      simp only [slotIncident, decide_eq_true_eq] at hsi
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨hmem, hsi⟩, rfl⟩))))
    | left j =>
      rw [hsp] at hmem hsi
      simp only [slotMem] at hmem
      simp only [slotIncident, decide_eq_true_eq] at hsi
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem, hsi⟩, rfl⟩))))
    | right j =>
      rw [hsp] at hmem hsi
      simp only [slotMem] at hmem
      simp only [slotIncident, decide_eq_true_eq] at hsi
      exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem, hsi⟩, rfl⟩))
  · intro i1 _ i2 _ heq
    have h1 := List.all_eq_true.mp p6UnitSlot_inj_check q (List.mem_finRange q)
    have h2 := List.all_eq_true.mp h1 i1 (List.mem_finRange i1)
    have h3 := List.all_eq_true.mp h2 i2 (List.mem_finRange i2)
    exact of_decide_eq_true h3 heq
  · intro s hs
    dsimp [S, A, B, C] at hs
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter] at hs
    rcases hs with (⟨e, ⟨heM, heu⟩, rfl⟩ | ⟨j, ⟨_, hjM, hju⟩, rfl⟩) | ⟨j, ⟨_, hjM, hju⟩, rfl⟩
    · obtain ⟨ab, hab, rfl⟩ := p6_edge_is_link e (M.intern_sub heM)
      have h1 := List.all_eq_true.mp p6UnitSlot_inc_rev_edge_check ab hab
      have h2 := List.all_eq_true.mp h1 q (List.mem_finRange q)
      have h3 := List.all_eq_true.mp h2 v (List.mem_finRange v)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
      rcases h3 with hnot | ⟨idx, _, hinc, hslot⟩
      · exact absurd heu hnot
      · refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinc⟩, hslot⟩
        rw [hslot]; simp only [slotMem, decide_eq_true_eq]; exact heM
    · have h1 := List.all_eq_true.mp p6UnitSlot_inc_rev_left_check j (List.mem_finRange j)
      have h2 := List.all_eq_true.mp h1 q (List.mem_finRange q)
      have h3 := List.all_eq_true.mp h2 v (List.mem_finRange v)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
      rcases h3 with hnot | ⟨idx, _, hinc, hslot⟩
      · exact absurd (congrArg Fin.val hju) hnot
      · refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinc⟩, hslot⟩
        rw [hslot]; exact hjM
    · have h1 := List.all_eq_true.mp p6UnitSlot_inc_rev_right_check j (List.mem_finRange j)
      have h2 := List.all_eq_true.mp h1 q (List.mem_finRange q)
      have h3 := List.all_eq_true.mp h2 v (List.mem_finRange v)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
      rcases h3 with hnot | ⟨idx, _, hinc, hslot⟩
      · exact absurd (congrArg Fin.val hju) hnot
      · refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinc⟩, hslot⟩
        rw [hslot]; exact hjM

theorem pullUnitN_isPM (M : OpenBlockPM .N) (q : Fin 3) : IsPerfectMatchingU (pullUnitN M q) := by
  intro v
  let u : Fin (cc6PoleSize .N) := n6UnitVert q v
  let A := M.intern.filter (fun e => u ∈ e)
  let B := (Finset.univ : Finset (Fin 3)).filter (fun j => M.leftD j = true ∧ u = cc6Left .N j)
  let C := (Finset.univ : Finset (Fin 3)).filter (fun j => M.rightD j = true ∧ u = cc6Right .N j)
  let S : Finset (PoleSlot .N) :=
    A.map ⟨PoleSlot.internal, fun _ _ h => by cases h; rfl⟩ ∪
    B.map ⟨PoleSlot.left, fun _ _ h => by cases h; rfl⟩ ∪
    C.map ⟨PoleSlot.right, fun _ _ h => by cases h; rfl⟩
  have hd1 : Disjoint (A.map ⟨PoleSlot.internal, fun _ _ h => by cases h; rfl⟩)
      (B.map ⟨PoleSlot.left, fun _ _ h => by cases h; rfl⟩) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  have hd2 : Disjoint (A.map ⟨PoleSlot.internal, fun _ _ h => by cases h; rfl⟩ ∪
      B.map ⟨PoleSlot.left, fun _ _ h => by cases h; rfl⟩)
      (C.map ⟨PoleSlot.right, fun _ _ h => by cases h; rfl⟩) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_union, Finset.mem_map] at h1 h2
    rcases h2 with ⟨_, _, h⟩
    rcases h1 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'.trans h.symm
  have hS_card : S.card = 1 := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_map, Finset.card_map, Finset.card_map]
    dsimp [A, B, C]
    exact sum_three_eq_sum_fin3 M (M.deg_one u)
  rw [← hS_card]
  apply Finset.card_bij (fun idx _ => n6UnitSlot q idx)
  · intro idx hidx
    simp only [Finset.mem_filter, pullUnitN, Finset.mem_univ, true_and] at hidx
    rcases hidx with ⟨hmem, hinc⟩
    have hsi : slotIncident .N u (n6UnitSlot q idx) = true := by
      have h1 := List.all_eq_true.mp n6UnitSlot_inc_fwd_check q (List.mem_finRange q)
      have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
      have h3 := List.all_eq_true.mp h2 idx (List.mem_finRange idx)
      exact of_decide_eq_true h3 hinc
    cases hsp : n6UnitSlot q idx with
    | internal e =>
      rw [hsp] at hmem hsi
      simp only [slotMem, decide_eq_true_eq] at hmem
      simp only [slotIncident, decide_eq_true_eq] at hsi
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨hmem, hsi⟩, rfl⟩))))
    | left j =>
      rw [hsp] at hmem hsi
      simp only [slotMem] at hmem
      simp only [slotIncident, decide_eq_true_eq] at hsi
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem, hsi⟩, rfl⟩))))
    | right j =>
      rw [hsp] at hmem hsi
      simp only [slotMem] at hmem
      simp only [slotIncident, decide_eq_true_eq] at hsi
      exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem, hsi⟩, rfl⟩))
  · intro i1 _ i2 _ heq
    have h1 := List.all_eq_true.mp n6UnitSlot_inj_check q (List.mem_finRange q)
    have h2 := List.all_eq_true.mp h1 i1 (List.mem_finRange i1)
    have h3 := List.all_eq_true.mp h2 i2 (List.mem_finRange i2)
    exact of_decide_eq_true h3 heq
  · intro s hs
    dsimp [S, A, B, C] at hs
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter] at hs
    rcases hs with (⟨e, ⟨heM, heu⟩, rfl⟩ | ⟨j, ⟨_, hjM, hju⟩, rfl⟩) | ⟨j, ⟨_, hjM, hju⟩, rfl⟩
    · obtain ⟨k, rfl⟩ := n6_edge_is_link e (M.intern_sub heM)
      have h1 := List.all_eq_true.mp n6UnitSlot_inc_rev_edge_check k (List.mem_finRange k)
      have h2 := List.all_eq_true.mp h1 q (List.mem_finRange q)
      have h3 := List.all_eq_true.mp h2 v (List.mem_finRange v)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
      rcases h3 with hnot | ⟨idx, _, hinc, hslot⟩
      · exact absurd heu hnot
      · refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinc⟩, hslot⟩
        rw [hslot]; simp only [slotMem, decide_eq_true_eq]; exact heM
    · have h1 := List.all_eq_true.mp n6UnitSlot_inc_rev_left_check j (List.mem_finRange j)
      have h2 := List.all_eq_true.mp h1 q (List.mem_finRange q)
      have h3 := List.all_eq_true.mp h2 v (List.mem_finRange v)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
      rcases h3 with hnot | ⟨idx, _, hinc, hslot⟩
      · exact absurd (congrArg Fin.val hju) hnot
      · refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinc⟩, hslot⟩
        rw [hslot]; exact hjM
    · have h1 := List.all_eq_true.mp n6UnitSlot_inc_rev_right_check j (List.mem_finRange j)
      have h2 := List.all_eq_true.mp h1 q (List.mem_finRange q)
      have h3 := List.all_eq_true.mp h2 v (List.mem_finRange v)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
      rcases h3 with hnot | ⟨idx, _, hinc, hslot⟩
      · exact absurd (congrArg Fin.val hju) hnot
      · refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinc⟩, hslot⟩
        rw [hslot]; exact hjM

/-! ## 4. Connector correspondence between adjacent units and boundaries -/

private lemma pullUnitP_join_mem (M : OpenBlockPM .P) (q : Fin 6) (hq : q.val < 5) (l : Fin 3) :
    (⟨29 + l.val, by omega⟩ : EdgeIndexU) ∈ pullUnitP M q ↔
      (⟨25 + l.val, by omega⟩ : EdgeIndexU) ∈ pullUnitP M ⟨q.val + 1, by omega⟩ := by
  simp only [pullUnitP, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [p6UnitSlot_join_eq q hq l]

private lemma pullUnitP_oddOut_eq_oddIn_succ (M : OpenBlockPM .P) (q : Fin 6) (hq : q.val < 5) :
    unitOddOutFin (pullUnitP M q) = unitOddInFin (pullUnitP M ⟨q.val + 1, by omega⟩) := by
  unfold unitOddOutFin unitOddInFin
  rw [show (29 : EdgeIndexU) = ⟨29 + (0 : Fin 3).val, by decide⟩ from rfl,
    show (30 : EdgeIndexU) = ⟨29 + (1 : Fin 3).val, by decide⟩ from rfl,
    show (31 : EdgeIndexU) = ⟨29 + (2 : Fin 3).val, by decide⟩ from rfl,
    show (25 : EdgeIndexU) = ⟨25 + (0 : Fin 3).val, by decide⟩ from rfl,
    show (26 : EdgeIndexU) = ⟨25 + (1 : Fin 3).val, by decide⟩ from rfl,
    show (27 : EdgeIndexU) = ⟨25 + (2 : Fin 3).val, by decide⟩ from rfl]
  simp only [pullUnitP_join_mem M q hq]

private lemma pullUnitP_left_mem (M : OpenBlockPM .P) (l : Fin 3) :
    (⟨25 + l.val, by omega⟩ : EdgeIndexU) ∈ pullUnitP M 0 ↔ M.leftD l = true := by
  simp only [pullUnitP, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [p6UnitSlot_left_eq l]; rfl

private lemma pullUnitP_right_mem (M : OpenBlockPM .P) (l : Fin 3) :
    (⟨29 + l.val, by omega⟩ : EdgeIndexU) ∈ pullUnitP M 5 ↔ M.rightD l = true := by
  simp only [pullUnitP, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [p6UnitSlot_right_eq l]; rfl

private lemma pullUnitP_h_join (a b c : OpenBlockPM .P) (q : Fin 6) (hq : q.val < 5) :
    unitHFin (pullUnitP a q) (pullUnitP b q) (pullUnitP c q) 29 30 31 =
      unitHFin (pullUnitP a ⟨q.val + 1, by omega⟩) (pullUnitP b ⟨q.val + 1, by omega⟩)
        (pullUnitP c ⟨q.val + 1, by omega⟩) 25 26 27 := by
  unfold unitHFin unitEdgeCard
  rw [show (29 : EdgeIndexU) = ⟨29 + (0 : Fin 3).val, by decide⟩ from rfl,
    show (30 : EdgeIndexU) = ⟨29 + (1 : Fin 3).val, by decide⟩ from rfl,
    show (31 : EdgeIndexU) = ⟨29 + (2 : Fin 3).val, by decide⟩ from rfl,
    show (25 : EdgeIndexU) = ⟨25 + (0 : Fin 3).val, by decide⟩ from rfl,
    show (26 : EdgeIndexU) = ⟨25 + (1 : Fin 3).val, by decide⟩ from rfl,
    show (27 : EdgeIndexU) = ⟨25 + (2 : Fin 3).val, by decide⟩ from rfl]
  have h0a := pullUnitP_join_mem a q hq 0; have h0b := pullUnitP_join_mem b q hq 0; have h0c := pullUnitP_join_mem c q hq 0
  have h1a := pullUnitP_join_mem a q hq 1; have h1b := pullUnitP_join_mem b q hq 1; have h1c := pullUnitP_join_mem c q hq 1
  have h2a := pullUnitP_join_mem a q hq 2; have h2b := pullUnitP_join_mem b q hq 2; have h2c := pullUnitP_join_mem c q hq 2
  simp only [h0a, h0b, h0c, h1a, h1b, h1c, h2a, h2b, h2c]

private lemma pullUnitP_h_left (a b c : OpenBlockPM .P) :
    unitHFin (pullUnitP a 0) (pullUnitP b 0) (pullUnitP c 0) 25 26 27 =
      boundaryH a.leftD b.leftD c.leftD := by
  unfold unitHFin unitEdgeCard boundaryH boundaryMult
  rw [show (25 : EdgeIndexU) = ⟨25 + (0 : Fin 3).val, by decide⟩ from rfl,
    show (26 : EdgeIndexU) = ⟨25 + (1 : Fin 3).val, by decide⟩ from rfl,
    show (27 : EdgeIndexU) = ⟨25 + (2 : Fin 3).val, by decide⟩ from rfl]
  have h0a := pullUnitP_left_mem a 0; have h0b := pullUnitP_left_mem b 0; have h0c := pullUnitP_left_mem c 0
  have h1a := pullUnitP_left_mem a 1; have h1b := pullUnitP_left_mem b 1; have h1c := pullUnitP_left_mem c 1
  have h2a := pullUnitP_left_mem a 2; have h2b := pullUnitP_left_mem b 2; have h2c := pullUnitP_left_mem c 2
  simp only [h0a, h0b, h0c, h1a, h1b, h1c, h2a, h2b, h2c]

private lemma pullUnitP_h_right (a b c : OpenBlockPM .P) :
    unitHFin (pullUnitP a 5) (pullUnitP b 5) (pullUnitP c 5) 29 30 31 =
      boundaryH a.rightD b.rightD c.rightD := by
  unfold unitHFin unitEdgeCard boundaryH boundaryMult
  rw [show (29 : EdgeIndexU) = ⟨29 + (0 : Fin 3).val, by decide⟩ from rfl,
    show (30 : EdgeIndexU) = ⟨29 + (1 : Fin 3).val, by decide⟩ from rfl,
    show (31 : EdgeIndexU) = ⟨29 + (2 : Fin 3).val, by decide⟩ from rfl]
  have h0a := pullUnitP_right_mem a 0; have h0b := pullUnitP_right_mem b 0; have h0c := pullUnitP_right_mem c 0
  have h1a := pullUnitP_right_mem a 1; have h1b := pullUnitP_right_mem b 1; have h1c := pullUnitP_right_mem c 1
  have h2a := pullUnitP_right_mem a 2; have h2b := pullUnitP_right_mem b 2; have h2c := pullUnitP_right_mem c 2
  simp only [h0a, h0b, h0c, h1a, h1b, h1c, h2a, h2b, h2c]

private lemma pullUnitN_join_mem (M : OpenBlockPM .N) (q : Fin 3) (hq : q.val < 2) (l : Fin 3) :
    (⟨29 + l.val, by omega⟩ : EdgeIndexU) ∈ pullUnitN M q ↔
      (⟨25 + l.val, by omega⟩ : EdgeIndexU) ∈ pullUnitN M ⟨q.val + 1, by omega⟩ := by
  simp only [pullUnitN, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [n6UnitSlot_join_eq q hq l]

private lemma pullUnitN_left_mem (M : OpenBlockPM .N) (l : Fin 3) :
    (⟨25 + l.val, by omega⟩ : EdgeIndexU) ∈ pullUnitN M 0 ↔ M.leftD l = true := by
  simp only [pullUnitN, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [n6UnitSlot_left_eq l]; rfl

private lemma pullUnitN_right_mem (M : OpenBlockPM .N) (l : Fin 3) :
    (⟨29 + l.val, by omega⟩ : EdgeIndexU) ∈ pullUnitN M 2 ↔ M.rightD l = true := by
  simp only [pullUnitN, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [n6UnitSlot_right_eq l]; rfl

private lemma pullUnitN_h_join (a b c : OpenBlockPM .N) (q : Fin 3) (hq : q.val < 2) :
    unitHFin (pullUnitN a q) (pullUnitN b q) (pullUnitN c q) 29 30 31 =
      unitHFin (pullUnitN a ⟨q.val + 1, by omega⟩) (pullUnitN b ⟨q.val + 1, by omega⟩)
        (pullUnitN c ⟨q.val + 1, by omega⟩) 25 26 27 := by
  unfold unitHFin unitEdgeCard
  rw [show (29 : EdgeIndexU) = ⟨29 + (0 : Fin 3).val, by decide⟩ from rfl,
    show (30 : EdgeIndexU) = ⟨29 + (1 : Fin 3).val, by decide⟩ from rfl,
    show (31 : EdgeIndexU) = ⟨29 + (2 : Fin 3).val, by decide⟩ from rfl,
    show (25 : EdgeIndexU) = ⟨25 + (0 : Fin 3).val, by decide⟩ from rfl,
    show (26 : EdgeIndexU) = ⟨25 + (1 : Fin 3).val, by decide⟩ from rfl,
    show (27 : EdgeIndexU) = ⟨25 + (2 : Fin 3).val, by decide⟩ from rfl]
  have h0a := pullUnitN_join_mem a q hq 0; have h0b := pullUnitN_join_mem b q hq 0; have h0c := pullUnitN_join_mem c q hq 0
  have h1a := pullUnitN_join_mem a q hq 1; have h1b := pullUnitN_join_mem b q hq 1; have h1c := pullUnitN_join_mem c q hq 1
  have h2a := pullUnitN_join_mem a q hq 2; have h2b := pullUnitN_join_mem b q hq 2; have h2c := pullUnitN_join_mem c q hq 2
  simp only [h0a, h0b, h0c, h1a, h1b, h1c, h2a, h2b, h2c]

private lemma pullUnitN_h_left (a b c : OpenBlockPM .N) :
    unitHFin (pullUnitN a 0) (pullUnitN b 0) (pullUnitN c 0) 25 26 27 =
      boundaryH a.leftD b.leftD c.leftD := by
  unfold unitHFin unitEdgeCard boundaryH boundaryMult
  rw [show (25 : EdgeIndexU) = ⟨25 + (0 : Fin 3).val, by decide⟩ from rfl,
    show (26 : EdgeIndexU) = ⟨25 + (1 : Fin 3).val, by decide⟩ from rfl,
    show (27 : EdgeIndexU) = ⟨25 + (2 : Fin 3).val, by decide⟩ from rfl]
  have h0a := pullUnitN_left_mem a 0; have h0b := pullUnitN_left_mem b 0; have h0c := pullUnitN_left_mem c 0
  have h1a := pullUnitN_left_mem a 1; have h1b := pullUnitN_left_mem b 1; have h1c := pullUnitN_left_mem c 1
  have h2a := pullUnitN_left_mem a 2; have h2b := pullUnitN_left_mem b 2; have h2c := pullUnitN_left_mem c 2
  simp only [h0a, h0b, h0c, h1a, h1b, h1c, h2a, h2b, h2c]

private lemma pullUnitN_h_right (a b c : OpenBlockPM .N) :
    unitHFin (pullUnitN a 2) (pullUnitN b 2) (pullUnitN c 2) 29 30 31 =
      boundaryH a.rightD b.rightD c.rightD := by
  unfold unitHFin unitEdgeCard boundaryH boundaryMult
  rw [show (29 : EdgeIndexU) = ⟨29 + (0 : Fin 3).val, by decide⟩ from rfl,
    show (30 : EdgeIndexU) = ⟨29 + (1 : Fin 3).val, by decide⟩ from rfl,
    show (31 : EdgeIndexU) = ⟨29 + (2 : Fin 3).val, by decide⟩ from rfl]
  have h0a := pullUnitN_right_mem a 0; have h0b := pullUnitN_right_mem b 0; have h0c := pullUnitN_right_mem c 0
  have h1a := pullUnitN_right_mem a 1; have h1b := pullUnitN_right_mem b 1; have h1c := pullUnitN_right_mem c 1
  have h2a := pullUnitN_right_mem a 2; have h2b := pullUnitN_right_mem b 2; have h2c := pullUnitN_right_mem c 2
  simp only [h0a, h0b, h0c, h1a, h1b, h1c, h2a, h2b, h2c]

/-! ## 5. Petersen `C`-odd factors from open-block matchings of `P_6` -/

/-- Edge of `Cubic.Petersen.graph` retained in the `C`-odd factor projected from `M`. -/
noncomputable def petFactorPred (M : OpenBlockPM .P) (e : Sym2 (Fin 10)) : Bool := by
  classical
  exact
    (decide (e ∈ farStarEdges) && decide ((petLiftEdge e : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern)) ||
    (List.finRange 6).any fun q =>
      (decide (e = petEdge (cycleIncIndices q).2.1) && decide ((petLiftEdge e : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern)) ||
      (decide (e = petEdge (cycleIncIndices q).2.2) && decide (unitOddOutFin (pullUnitP M q) = 1))

/-- Project an open-block matching on `P_6` to a `C`-odd factor on `Cubic.Petersen.graph`. -/
noncomputable def petFactorOfP (M : OpenBlockPM .P) : Finset (Sym2 (Fin 10)) :=
  Cubic.Petersen.graph.edgeFinset.filter fun e => petFactorPred M e = true

private theorem pet_edge_partition_check :
    (List.finRange 15).all (fun i =>
      let e := petEdge i
      let far := decide (i = 9 ∨ i = 11 ∨ i = 12)
      let spk := (List.finRange 6).any fun q => decide (i = (cycleIncIndices q).2.1)
      let cyc := (List.finRange 6).any fun q => decide (i = (cycleIncIndices q).2.2)
      decide (e ∈ Cubic.Petersen.graph.edgeFinset) &&
      ((if far then 1 else 0) + (if spk then 1 else 0) + (if cyc then 1 else 0) == 1)) = true := by
  decide +kernel

private theorem p6_offcycle_inc_check :
    ([4, 6, 7, 9] : List (Fin 10)).all (fun u =>
      p6Links.all fun ab =>
        let e : Sym2 (Fin (cc6PoleSize .P)) := s(Fin.ofNat 118 ab.1, Fin.ofNat 118 ab.2)
        decide ((⟨u.val, by show u.val < 118; omega⟩ : Fin (cc6PoleSize .P)) ∈ e →
          (List.finRange 15).any fun i => decide (u ∈ petEdge i ∧ petLiftEdge (petEdge i) = e))) = true := by
  decide +kernel

private theorem p6_offcycle_not_term_check :
    ([4, 6, 7, 9] : List (Fin 10)).all (fun u =>
      (List.finRange 3).all fun j =>
        decide (u.val ≠ (cc6Left .P j).val ∧ u.val ≠ (cc6Right .P j).val)) = true := by
  decide +kernel

private theorem p6_cycle_inc_distinct_check :
    (List.finRange 6).all (fun q =>
      let (eIn, eThird, eOut) := cycleIncIndices q
      decide (eIn ≠ eThird ∧ eIn ≠ eOut ∧ eThird ≠ eOut ∧
        eIn = (cycleIncIndices ⟨(q.val + 5) % 6, by omega⟩).2.2)) = true := by
  decide +kernel

private theorem p6_offcycle_edges_pet :
    (List.finRange 15).all (fun i =>
      ([4, 6, 7, 9] : List (Fin 10)).all fun u =>
        decide (u ∈ petEdge i → i = 9 ∨ i = 11 ∨ i = 12 ∨
          (∃ q : Fin 6, i = (cycleIncIndices q).2.1))) = true := by
  decide +kernel

private lemma petEdge_mem_farStar_iff (i : Fin 15) :
    petEdge i ∈ farStarEdges ↔ i = 9 ∨ i = 11 ∨ i = 12 := by
  simp only [farStarEdges, Finset.mem_insert, Finset.mem_singleton, petEdge_injective.eq_iff]

private lemma petFactorOfP_mem_iff (M : OpenBlockPM .P) (i : Fin 15) :
    petEdge i ∈ petFactorOfP M ↔ petFactorPred M (petEdge i) = true := by
  unfold petFactorOfP
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨petEdge_mem_graph i, h⟩⟩

private lemma pullUnitP_spoke_iff (M : OpenBlockPM .P) (q : Fin 6) :
    (28 : EdgeIndexU) ∈ pullUnitP M q ↔
      (petLiftEdge (petEdge (cycleIncIndices q).2.1) : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern := by
  unfold pullUnitP
  rw [Finset.mem_filter, p6UnitSlot_spoke_eq q]
  simp only [Finset.mem_univ, true_and, slotMem, decide_eq_true_eq]

open Classical in
private lemma petFactorPred_petEdge (M : OpenBlockPM .P) (i : Fin 15) :
    petFactorPred M (petEdge i) = (((decide (i = 9 ∨ i = 11 ∨ i = 12) &&
        decide ((petLiftEdge (petEdge i) : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern)) ||
      (List.finRange 6).any fun q =>
        (decide (i = (cycleIncIndices q).2.1) &&
          decide ((petLiftEdge (petEdge i) : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern)) ||
        (decide (i = (cycleIncIndices q).2.2) && decide (unitOddOutFin (pullUnitP M q) = 1)))) := by
  unfold petFactorPred
  simp only [petEdge_mem_farStar_iff, petEdge_injective.eq_iff]

/-- Closed facts about the Petersen index table used by the `C`-odd factor lemmas. -/
private theorem pet_index_far_ne : ∀ j ∈ ([9, 11, 12] : List (Fin 15)), ∀ q : Fin 6,
    j ≠ (cycleIncIndices q).2.1 ∧ j ≠ (cycleIncIndices q).2.2 := by
  decide +kernel

private theorem pet_index_spk_ne_cyc : ∀ q q' : Fin 6,
    (cycleIncIndices q).2.1 ≠ (cycleIncIndices q').2.2 := by
  decide +kernel

private theorem pet_index_cyc_ne_spk : ∀ q q' : Fin 6,
    (cycleIncIndices q).2.2 ≠ (cycleIncIndices q').2.1 := by
  decide +kernel

private theorem pet_index_cyc_inj : ∀ q q' : Fin 6,
    (cycleIncIndices q).2.2 = (cycleIncIndices q').2.2 → q = q' := by
  decide +kernel

private theorem pet_index_spk_far : ∀ q : Fin 6,
    (cycleIncIndices q).2.1 ≠ 9 ∧ (cycleIncIndices q).2.1 ≠ 11 ∧ (cycleIncIndices q).2.1 ≠ 12 := by
  decide +kernel

private theorem pet_index_cyc_far : ∀ q : Fin 6,
    (cycleIncIndices q).2.2 ≠ 9 ∧ (cycleIncIndices q).2.2 ≠ 11 ∧ (cycleIncIndices q).2.2 ≠ 12 := by
  decide +kernel

open Classical in
private lemma petFactorOfP_far_iff (M : OpenBlockPM .P) {e : Sym2 (Fin 10)} (he : e ∈ farStarEdges) :
    e ∈ petFactorOfP M ↔ (petLiftEdge e : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern := by
  obtain ⟨i, rfl⟩ := petEdge_surjective e (by
    simp only [farStarEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact petEdge_mem_graph _)
  have hi : i = 9 ∨ i = 11 ∨ i = 12 := (petEdge_mem_farStar_iff i).mp he
  have hfar : i ∈ ([9, 11, 12] : List (Fin 15)) := by
    rcases hi with rfl | rfl | rfl <;> simp
  have hnone : (List.finRange 6).any (fun q => (decide (i = (cycleIncIndices q).2.1) &&
      decide ((petLiftEdge (petEdge i) : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern)) ||
      (decide (i = (cycleIncIndices q).2.2) && decide (unitOddOutFin (pullUnitP M q) = 1))) = false := by
    rw [List.any_eq_false]
    intro q _
    have h := pet_index_far_ne i hfar q
    simp [h.1, h.2]
  rw [petFactorOfP_mem_iff, petFactorPred_petEdge, hnone]
  simp [hi]

open Classical in
private lemma petFactorOfP_spoke_iff (M : OpenBlockPM .P) (q : Fin 6) :
    petEdge (cycleIncIndices q).2.1 ∈ petFactorOfP M ↔ (28 : EdgeIndexU) ∈ pullUnitP M q := by
  have h28 : (28 : EdgeIndexU) ∈ pullUnitP M q ↔
      (petLiftEdge (petEdge (cycleIncIndices q).2.1) : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern := by
    unfold pullUnitP
    rw [Finset.mem_filter, p6UnitSlot_spoke_eq q]
    simp only [Finset.mem_univ, true_and, slotMem, decide_eq_true_eq]
  rw [h28, petFactorOfP_mem_iff, petFactorPred_petEdge]
  have hf := pet_index_spk_far q
  have hnf : decide ((cycleIncIndices q).2.1 = 9 ∨ (cycleIncIndices q).2.1 = 11 ∨
      (cycleIncIndices q).2.1 = 12) = false := by
    rw [decide_eq_false_iff_not]
    rintro (h | h | h)
    · exact hf.1 h
    · exact hf.2.1 h
    · exact hf.2.2 h
  have hany : (List.finRange 6).any (fun q' =>
      (decide ((cycleIncIndices q).2.1 = (cycleIncIndices q').2.1) &&
        decide ((petLiftEdge (petEdge (cycleIncIndices q).2.1) : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern)) ||
      (decide ((cycleIncIndices q).2.1 = (cycleIncIndices q').2.2) &&
        decide (unitOddOutFin (pullUnitP M q') = 1))) =
      decide ((petLiftEdge (petEdge (cycleIncIndices q).2.1) : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern) := by
    by_cases hL : (petLiftEdge (petEdge (cycleIncIndices q).2.1) : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern
    · rw [decide_eq_true hL, List.any_eq_true]
      exact ⟨q, List.mem_finRange q, by simp [pet_index_spk_ne_cyc q q]⟩
    · rw [decide_eq_false hL, List.any_eq_false]
      intro q' _
      simp [pet_index_spk_ne_cyc q q']
  rw [hnf, hany]
  simp

open Classical in
private lemma petFactorOfP_cycle_iff (M : OpenBlockPM .P) (q : Fin 6) :
    petEdge (cycleIncIndices q).2.2 ∈ petFactorOfP M ↔ unitOddOutFin (pullUnitP M q) = 1 := by
  rw [petFactorOfP_mem_iff, petFactorPred_petEdge]
  have hf := pet_index_cyc_far q
  have hnf : decide ((cycleIncIndices q).2.2 = 9 ∨ (cycleIncIndices q).2.2 = 11 ∨
      (cycleIncIndices q).2.2 = 12) = false := by
    rw [decide_eq_false_iff_not]
    rintro (h | h | h)
    · exact hf.1 h
    · exact hf.2.1 h
    · exact hf.2.2 h
  have hany : (List.finRange 6).any (fun q' =>
      (decide ((cycleIncIndices q).2.2 = (cycleIncIndices q').2.1) &&
        decide ((petLiftEdge (petEdge (cycleIncIndices q).2.2) : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern)) ||
      (decide ((cycleIncIndices q).2.2 = (cycleIncIndices q').2.2) &&
        decide (unitOddOutFin (pullUnitP M q') = 1))) =
      decide (unitOddOutFin (pullUnitP M q) = 1) := by
    by_cases hU : unitOddOutFin (pullUnitP M q) = 1
    · rw [decide_eq_true hU, List.any_eq_true]
      exact ⟨q, List.mem_finRange q, by simp [hU, pet_index_cyc_ne_spk q q]⟩
    · rw [decide_eq_false hU, List.any_eq_false]
      intro q' _
      by_cases hqq : q' = q
      · rw [hqq]
        simp [hU, pet_index_cyc_ne_spk q q]
      · have hne : (cycleIncIndices q).2.2 ≠ (cycleIncIndices q').2.2 :=
          fun h => hqq (pet_index_cyc_inj q q' h).symm
        simp [pet_index_cyc_ne_spk q q', hne]
  rw [hnf, hany]
  simp

private theorem p6_cycle_inc_spec (q : Fin 6) (i : Fin 15) :
    (⟨p6CycleVert q, by fin_cases q <;> decide⟩ : Fin 10) ∈ petEdge i ↔
      i = (cycleIncIndices q).1 ∨ i = (cycleIncIndices q).2.1 ∨ i = (cycleIncIndices q).2.2 := by
  fin_cases q <;> fin_cases i <;> decide

private theorem petFactorOfP_isCOddFactor (M : OpenBlockPM .P) :
    IsCOddFactor (petFactorOfP M) := by
  have hsub : petFactorOfP M ⊆ Cubic.Petersen.graph.edgeFinset := Finset.filter_subset _ _
  have hoff : ∀ u : Fin 10, u ∉ cycleVerts →
      ((petFactorOfP M).filter (fun e => u ∈ e)).card = 1 := by
    intro u hu
    have hall4679 : ∀ w : Fin 10, w ∉ cycleVerts → w ∈ ([4, 6, 7, 9] : List (Fin 10)) := by
      decide
    have hu4679 : u ∈ ([4, 6, 7, 9] : List (Fin 10)) := hall4679 u hu
    obtain ⟨u118, hu118⟩ : ∃ x : Fin (cc6PoleSize .P), x.val = u.val :=
      ⟨⟨u.val, by show u.val < 118; omega⟩, rfl⟩
    have hnot_term : (∑ j : Fin 3, if M.leftD j = true ∧ cc6Left .P j = u118 then 1 else 0) = 0 ∧
        (∑ j : Fin 3, if M.rightD j = true ∧ cc6Right .P j = u118 then 1 else 0) = 0 := by
      have hnt := List.all_eq_true.mp p6_offcycle_not_term_check u hu4679
      constructor <;> apply Finset.sum_eq_zero <;> intro j _ <;>
        have hlt := of_decide_eq_true (List.all_eq_true.mp hnt j (List.mem_finRange j))
      · rw [ite_eq_right (fun h => hlt.1 ((congrArg Fin.val h.2).trans hu118).symm)]
      · rw [ite_eq_right (fun h => hlt.2 ((congrArg Fin.val h.2).trans hu118).symm)]
    have hdeg1 : (M.intern.filter (fun e => u118 ∈ e)).card = 1 := by
      have h := M.deg_one u118
      omega
    rw [← hdeg1]
    apply Finset.card_bij (fun e _ => petLiftEdge e)
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨heF, heu⟩ := he
      obtain ⟨i, rfl⟩ := petEdge_surjective e (hsub heF)
      have hcase := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp p6_offcycle_edges_pet i (List.mem_finRange i)) u hu4679) heu
      have hu_mem : u118 ∈ (petLiftEdge (petEdge i) : Sym2 (Fin (cc6PoleSize .P))) := by
        unfold petLiftEdge
        exact Sym2.mem_map.mpr ⟨u, heu, Fin.ext hu118.symm⟩
      refine Finset.mem_filter.mpr ⟨?_, hu_mem⟩
      rcases hcase with rfl | rfl | rfl | ⟨q, rfl⟩
      · exact (petFactorOfP_far_iff M (by simp [farStarEdges])).mp heF
      · exact (petFactorOfP_far_iff M (by simp [farStarEdges])).mp heF
      · exact (petFactorOfP_far_iff M (by simp [farStarEdges])).mp heF
      · exact (pullUnitP_spoke_iff M q).mp ((petFactorOfP_spoke_iff M q).mp heF)
    · intro e1 _ e2 _ h; exact petLiftEdge_injective h
    · intro e he
      obtain ⟨heM, heu⟩ := Finset.mem_filter.mp he
      obtain ⟨ab, hab, rfl⟩ := p6_edge_is_link e (M.intern_sub heM)
      have hmem : (⟨u.val, by show u.val < 118; omega⟩ : Fin (cc6PoleSize .P)) ∈
          (s(Fin.ofNat 118 ab.1, Fin.ofNat 118 ab.2) : Sym2 (Fin (cc6PoleSize .P))) := by
        rw [show (⟨u.val, by show u.val < 118; omega⟩ : Fin (cc6PoleSize .P)) = u118 from Fin.ext hu118.symm]
        exact heu
      have hchk := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp p6_offcycle_inc_check u hu4679) ab hab) hmem
      simp only [List.any_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨i, _, hi_u, hi_eq⟩ := hchk
      have hcase := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp p6_offcycle_edges_pet i (List.mem_finRange i)) u hu4679) hi_u
      refine ⟨petEdge i, Finset.mem_filter.mpr ⟨?_, hi_u⟩, hi_eq⟩
      rcases hcase with rfl | rfl | rfl | ⟨q, rfl⟩
      · rw [petFactorOfP_far_iff M (by simp [farStarEdges]), hi_eq]; exact heM
      · rw [petFactorOfP_far_iff M (by simp [farStarEdges]), hi_eq]; exact heM
      · rw [petFactorOfP_far_iff M (by simp [farStarEdges]), hi_eq]; exact heM
      · have hm : (petLiftEdge (petEdge (cycleIncIndices q).2.1) : Sym2 (Fin (cc6PoleSize .P))) ∈ M.intern := by
          rw [hi_eq]; exact heM
        exact (petFactorOfP_spoke_iff M q).mpr ((pullUnitP_spoke_iff M q).mpr hm)
  refine ⟨hsub, fun v => ?_, hoff⟩
  by_cases hv : v ∈ cycleVerts
  · obtain ⟨q, hqv⟩ : ∃ q : Fin 6, p6CycleVert q = v.val := by
      simp only [cycleVerts, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    have hv_eq : v = ⟨p6CycleVert q, by fin_cases q <;> decide⟩ := Fin.ext hqv.symm
    let e0 := petEdge (cycleIncIndices q).1
    let e1 := petEdge (cycleIncIndices q).2.1
    let e2 := petEdge (cycleIncIndices q).2.2
    have hdist := of_decide_eq_true (List.all_eq_true.mp p6_cycle_inc_distinct_check q (List.mem_finRange q))
    have h01 : e0 ≠ e1 := fun h => hdist.1 (petEdge_injective h)
    have h02 : e0 ≠ e2 := fun h => hdist.2.1 (petEdge_injective h)
    have h12 : e1 ≠ e2 := fun h => hdist.2.2.1 (petEdge_injective h)
    have hset : (petFactorOfP M).filter (fun e => v ∈ e) =
        ({e0, e1, e2} : Finset (Sym2 (Fin 10))).filter (fun e => e ∈ petFactorOfP M) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨heF, hev⟩
        obtain ⟨i, rfl⟩ := petEdge_surjective e (hsub heF)
        rw [hv_eq] at hev
        have hinc := (p6_cycle_inc_spec q i).mp hev
        refine ⟨?_, heF⟩
        rcases hinc with rfl | rfl | rfl <;> simp [e0, e1, e2]
      · rintro ⟨hmem, heF⟩
        refine ⟨heF, ?_⟩
        rw [hv_eq]
        rcases hmem with rfl | rfl | rfl
        · exact (p6_cycle_inc_spec q _).mpr (Or.inl rfl)
        · exact (p6_cycle_inc_spec q _).mpr (Or.inr (Or.inl rfl))
        · exact (p6_cycle_inc_spec q _).mpr (Or.inr (Or.inr rfl))
    have hcard_eq : ((petFactorOfP M).filter (fun e => v ∈ e)).card =
        (if e0 ∈ petFactorOfP M then 1 else 0) +
        (if e1 ∈ petFactorOfP M then 1 else 0) +
        (if e2 ∈ petFactorOfP M then 1 else 0) := by
      rw [hset]
      by_cases b0 : e0 ∈ petFactorOfP M <;>
        by_cases b1 : e1 ∈ petFactorOfP M <;>
        by_cases b2 : e2 ∈ petFactorOfP M <;>
        simp [b0, b1, b2, h01, h02, h12, Finset.filter_insert, Finset.filter_singleton]
    let prev : Fin 6 := ⟨(q.val + 5) % 6, by omega⟩
    have he0_prev : e0 = petEdge (cycleIncIndices prev).2.2 := by
      exact congrArg petEdge hdist.2.2.2
    have hmod_in : unitOddInFin (pullUnitP M q) < 2 := Nat.mod_lt _ (by decide)
    have hmod_out : unitOddOutFin (pullUnitP M q) < 2 := Nat.mod_lt _ (by decide)
    have hb0 : (if e0 ∈ petFactorOfP M then 1 else 0) = unitOddInFin (pullUnitP M q) := by
      simp only [he0_prev, petFactorOfP_cycle_iff M prev]
      have hprev_eq : unitOddOutFin (pullUnitP M prev) = unitOddInFin (pullUnitP M q) := by
        by_cases hq0 : q.val = 0
        · have hprev5 : prev = 5 := Fin.ext (by dsimp [prev]; omega)
          have hq0' : q = 0 := Fin.ext hq0
          rw [hprev5, hq0']
          unfold unitOddOutFin unitOddInFin
          rw [show (29 : EdgeIndexU) = ⟨29 + (0 : Fin 3).val, by decide⟩ from rfl,
            show (30 : EdgeIndexU) = ⟨29 + (1 : Fin 3).val, by decide⟩ from rfl,
            show (31 : EdgeIndexU) = ⟨29 + (2 : Fin 3).val, by decide⟩ from rfl,
            show (25 : EdgeIndexU) = ⟨25 + (0 : Fin 3).val, by decide⟩ from rfl,
            show (26 : EdgeIndexU) = ⟨25 + (1 : Fin 3).val, by decide⟩ from rfl,
            show (27 : EdgeIndexU) = ⟨25 + (2 : Fin 3).val, by decide⟩ from rfl]
          simp only [pullUnitP_right_mem, pullUnitP_left_mem]
          have hp := openBlockPM_boundary_parity M
          simp only [Fin.sum_univ_three] at hp ⊢
          exact hp.symm
        · have hprev_lt : prev.val < 5 := by dsimp [prev]; omega
          have hq_succ : (⟨prev.val + 1, by omega⟩ : Fin 6) = q := by
            ext; dsimp [prev]; omega
          rw [pullUnitP_oddOut_eq_oddIn_succ M prev hprev_lt, hq_succ]
      rw [hprev_eq]
      change (if unitOddInFin (pullUnitP M q) = 1 then 1 else 0) = unitOddInFin (pullUnitP M q)
      split_ifs with heq <;> omega
    have hb1 : (if e1 ∈ petFactorOfP M then 1 else 0) = unitOnFFin (pullUnitP M q) := by
      simp only [e1, petFactorOfP_spoke_iff M q]
      unfold unitOnFFin; rfl
    have hb2 : (if e2 ∈ petFactorOfP M then 1 else 0) = unitOddOutFin (pullUnitP M q) := by
      simp only [e2, petFactorOfP_cycle_iff M q]
      split_ifs with heq <;> omega
    rw [hcard_eq, hb0, hb1, hb2]
    rcases unit_matching_parity (pullUnitP M q) (pullUnitP_isPM M q) with h1 | h3
    · rw [h1]; exact ⟨0, rfl⟩
    · rw [h3]; exact ⟨1, rfl⟩
  · rw [hoff v hv]; exact ⟨0, rfl⟩

/-! ## 6. Main potential bounds `p6_blocks_bound` and `n6_blocks_bound` -/

private theorem p6_charged_slot_inj_check :
    (List.finRange 6).all (fun q1 => p6ChargedIndices.all fun i1 =>
      (List.finRange 6).all fun q2 => p6ChargedIndices.all fun i2 =>
        decide (p6UnitSlot q1 i1 = p6UnitSlot q2 i2 → q1 = q2 ∧ i1 = i2)) = true := by
  decide +kernel

private theorem p6_charged_not_far_check :
    (List.finRange 6).all (fun q => p6ChargedIndices.all fun idx =>
      ([9, 11, 12] : List (Fin 15)).all fun pi =>
        decide (p6UnitSlot q idx ≠ .internal (petLiftEdge (petEdge pi)))) = true := by
  decide +kernel

private theorem p6_charged_valid_slot_check :
    (List.finRange 6).all (fun q => p6ChargedIndices.all fun idx =>
      match p6UnitSlot q idx with
      | .internal e => isP6InternalEdge e
      | .left _ => false
      | .right _ => decide (q = 5)) = true := by
  decide +kernel

private theorem n6_charged_slot_inj_check :
    (List.finRange 3).all (fun q1 => p6ChargedIndices.all fun i1 =>
      (List.finRange 3).all fun q2 => p6ChargedIndices.all fun i2 =>
        decide (n6UnitSlot q1 i1 = n6UnitSlot q2 i2 → q1 = q2 ∧ i1 = i2)) = true := by
  decide +kernel

private theorem n6_charged_valid_slot_check :
    (List.finRange 3).all (fun q => p6ChargedIndices.all fun idx =>
      match n6UnitSlot q idx with
      | .internal e => isN6InternalEdge e
      | .left _ => false
      | .right _ => decide (q = 2)) = true := by
  decide +kernel

private lemma unitUncov_eq_card_filter (a b c : Finset EdgeIndexU) :
    unitUncov a b c =
      (Finset.univ.filter fun idx : EdgeIndexU =>
        (idx.val < 25 ∨ 28 ≤ idx.val) ∧ idx ∉ a ∧ idx ∉ b ∧ idx ∉ c).card := by
  unfold unitUncov
  let allC : Finset EdgeIndexU := Finset.univ.filter fun idx : EdgeIndexU => idx.val < 25 ∨ 28 ≤ idx.val
  have h29 : allC.card = 29 := by decide
  have hsdiff : allC \ (Finset.univ.filter fun i : EdgeIndexU => (i.val < 25 ∨ 28 ≤ i.val) ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)) =
      Finset.univ.filter fun idx : EdgeIndexU =>
        (idx.val < 25 ∨ 28 ≤ idx.val) ∧ idx ∉ a ∧ idx ∉ b ∧ idx ∉ c := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, allC, not_and, not_or]
    tauto
  have hsub : Finset.univ.filter (fun i : EdgeIndexU => (i.val < 25 ∨ 28 ≤ i.val) ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)) ⊆ allC := by
    intro i hi; simp_all [allC]
  have hadd : (allC \ Finset.univ.filter fun i : EdgeIndexU => (i.val < 25 ∨ 28 ≤ i.val) ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)).card +
      (Finset.univ.filter fun i : EdgeIndexU => (i.val < 25 ∨ 28 ≤ i.val) ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)).card = allC.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hsub]
  rw [hsdiff, h29] at hadd
  omega

private lemma p6_uncov_partition_le (a b c : OpenBlockPM .P) :
    (farStarEdges.filter fun e => e ∉ petFactorOfP a ∧ e ∉ petFactorOfP b ∧ e ∉ petFactorOfP c).card +
      ∑ q : Fin 6, unitUncov (pullUnitP a q) (pullUnitP b q) (pullUnitP c q) ≤
      openBlockUncov .P a b c := by
  let uncovSlots : Finset (PoleSlot .P) :=
    ((cc6PoleGraph .P).edgeFinset.filter (fun e => e ∉ a.intern ∧ e ∉ b.intern ∧ e ∉ c.intern)).map
      ⟨PoleSlot.internal, fun _ _ h => by cases h; rfl⟩ ∪
    ((Finset.univ : Finset (Fin 3)).filter (fun j => a.rightD j = false ∧ b.rightD j = false ∧ c.rightD j = false)).map
      ⟨PoleSlot.right, fun _ _ h => by cases h; rfl⟩
  have hd_lr : Disjoint
      (((cc6PoleGraph .P).edgeFinset.filter (fun e => e ∉ a.intern ∧ e ∉ b.intern ∧ e ∉ c.intern)).map
        ⟨PoleSlot.internal, fun _ _ h => by cases h; rfl⟩)
      (((Finset.univ : Finset (Fin 3)).filter (fun j => a.rightD j = false ∧ b.rightD j = false ∧ c.rightD j = false)).map
        ⟨PoleSlot.right, fun _ _ h => by cases h; rfl⟩) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  have hcard_uncov : uncovSlots.card = openBlockUncov .P a b c := by
    dsimp [uncovSlots]
    rw [Finset.card_union_of_disjoint hd_lr, Finset.card_map, Finset.card_map]
    unfold openBlockUncov
    simp only [Finset.card_filter]
  let farSet := farStarEdges.filter fun e => e ∉ petFactorOfP a ∧ e ∉ petFactorOfP b ∧ e ∉ petFactorOfP c
  let unitSet (q : Fin 6) := Finset.univ.filter fun idx : EdgeIndexU =>
    (idx.val < 25 ∨ 28 ≤ idx.val) ∧ idx ∉ pullUnitP a q ∧ idx ∉ pullUnitP b q ∧ idx ∉ pullUnitP c q
  let farSlots : Finset (PoleSlot .P) := farSet.map
    ⟨fun e => .internal (petLiftEdge e), fun _ _ h => petLiftEdge_injective (by injection h)⟩
  let unitSlots (q : Fin 6) : Finset (PoleSlot .P) :=
    (unitSet q).map ⟨p6UnitSlot q, fun i1 i2 h =>
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
        p6UnitSlot_inj_check q (List.mem_finRange q)) i1 (List.mem_finRange i1)) i2 (List.mem_finRange i2)) h⟩
  have hunit_disj : ∀ q1 ∈ (Finset.univ : Finset (Fin 6)), ∀ q2 ∈ (Finset.univ : Finset (Fin 6)),
      q1 ≠ q2 → Disjoint (unitSlots q1) (unitSlots q2) := by
    intro q1 _ q2 _ hne
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [unitSlots, unitSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    obtain ⟨i1, ⟨hc1, _⟩, rfl⟩ := hs1
    obtain ⟨i2, ⟨hc2, _⟩, heq⟩ := hs2
    have hci1 : i1 ∈ p6ChargedIndices := by
      simp [p6ChargedIndices, hc1]
    have hci2 : i2 ∈ p6ChargedIndices := by
      simp [p6ChargedIndices, hc2]
    have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp p6_charged_slot_inj_check q1 (List.mem_finRange q1))
        i1 hci1) q2 (List.mem_finRange q2)) i2 hci2) heq.symm
    exact hne h.1
  have hfar_disj : Disjoint farSlots (Finset.univ.biUnion unitSlots) := by
    rw [Finset.disjoint_left]
    intro s hsf hsu
    simp only [farSlots, farSet, Finset.mem_map, Finset.mem_filter] at hsf
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, unitSlots, unitSet,
      Finset.mem_map, Finset.mem_filter] at hsu
    obtain ⟨pe, ⟨hpe, _⟩, rfl⟩ := hsf
    obtain ⟨q, idx, ⟨hc, _⟩, heq⟩ := hsu
    have hci : idx ∈ p6ChargedIndices := by simp [p6ChargedIndices, hc]
    have hpi : ∃ pi ∈ ([9, 11, 12] : List (Fin 15)), petEdge pi = pe := by
      simp only [farStarEdges, Finset.mem_insert, Finset.mem_singleton] at hpe
      rcases hpe with rfl | rfl | rfl
      · exact ⟨9, by simp, rfl⟩
      · exact ⟨11, by simp, rfl⟩
      · exact ⟨12, by simp, rfl⟩
    obtain ⟨pi, hpi_mem, rfl⟩ := hpi
    have hneq := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp p6_charged_not_far_check q (List.mem_finRange q)) idx hci) pi hpi_mem)
    exact hneq heq
  have hsub_slots : farSlots ∪ Finset.univ.biUnion unitSlots ⊆ uncovSlots := by
    intro s hs
    simp only [Finset.mem_union, farSlots, farSet, Finset.mem_map,
      Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, unitSlots, unitSet] at hs
    rcases hs with ⟨pe, ⟨hpe, hna, hnb, hnc⟩, rfl⟩ | ⟨q, idx, ⟨hc, hna, hnb, hnc⟩, rfl⟩
    · have hmemG : petLiftEdge pe ∈ (cc6PoleGraph .P).edgeFinset := by
        refine (isP6InternalEdge_iff _).mp ?_
        simp only [farStarEdges, Finset.mem_insert, Finset.mem_singleton] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide
      have hna' : petLiftEdge pe ∉ a.intern := fun h => hna ((petFactorOfP_far_iff a hpe).mpr h)
      have hnb' : petLiftEdge pe ∉ b.intern := fun h => hnb ((petFactorOfP_far_iff b hpe).mpr h)
      have hnc' : petLiftEdge pe ∉ c.intern := fun h => hnc ((petFactorOfP_far_iff c hpe).mpr h)
      simp only [uncovSlots, Finset.mem_union, Finset.mem_map, Finset.mem_filter]
      left; exact ⟨petLiftEdge pe, ⟨hmemG, hna', hnb', hnc'⟩, rfl⟩
    · have hci : idx ∈ p6ChargedIndices := by simp [p6ChargedIndices, hc]
      have hval := List.all_eq_true.mp (List.all_eq_true.mp p6_charged_valid_slot_check
        q (List.mem_finRange q)) idx hci
      have hmema : slotMem a (p6UnitSlot q idx) ≠ true := fun h => by
        apply hna; simp [pullUnitP, h]
      have hmemb : slotMem b (p6UnitSlot q idx) ≠ true := fun h => by
        apply hnb; simp [pullUnitP, h]
      have hmemc : slotMem c (p6UnitSlot q idx) ≠ true := fun h => by
        apply hnc; simp [pullUnitP, h]
      cases hsp : p6UnitSlot q idx with
      | internal e =>
        rw [hsp] at hval hmema hmemb hmemc
        have heG : e ∈ (cc6PoleGraph .P).edgeFinset := (isP6InternalEdge_iff e).mp hval
        have hna_int : e ∉ a.intern := fun h => hmema (by simp [slotMem, h])
        have hnb_int : e ∉ b.intern := fun h => hmemb (by simp [slotMem, h])
        have hnc_int : e ∉ c.intern := fun h => hmemc (by simp [slotMem, h])
        simp only [uncovSlots, Finset.mem_union, Finset.mem_map, Finset.mem_filter]
        left; exact ⟨e, ⟨heG, hna_int, hnb_int, hnc_int⟩, hsp.symm⟩
      | left j =>
        rw [hsp] at hval; cases hval
      | right j =>
        rw [hsp] at hmema hmemb hmemc
        simp only [slotMem, Bool.not_eq_true] at hmema hmemb hmemc
        simp only [uncovSlots, Finset.mem_union, Finset.mem_map,
          Finset.mem_filter, Finset.mem_univ, true_and]
        right; exact ⟨j, ⟨hmema, hmemb, hmemc⟩, hsp.symm⟩
  rw [← hcard_uncov]
  have hle := Finset.card_le_card hsub_slots
  rw [Finset.card_union_of_disjoint hfar_disj, Finset.card_biUnion hunit_disj, Finset.card_map] at hle
  have hsum_eq : ∑ q : Fin 6, (unitSlots q).card =
      ∑ q : Fin 6, unitUncov (pullUnitP a q) (pullUnitP b q) (pullUnitP c q) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_map, unitUncov_eq_card_filter]
  dsimp only [farSet] at hle
  omega

/-- Lower bound for `P_6` (`lem:cc6blocks`): for every open-block 3-matching `(a, b, c)`,
`3 + h(left) <= uncov(a, b, c) + h(right)`. -/
theorem p6_blocks_bound (a b c : OpenBlockPM .P) :
    3 + boundaryH a.leftD b.leftD c.leftD ≤
      openBlockUncov .P a b c + boundaryH a.rightD b.rightD c.rightD := by
  let F0 := petFactorOfP a
  let F1 := petFactorOfP b
  let F2 := petFactorOfP c
  have hpet := petersen_cOddCost_ge_three F0 F1 F2
    (petFactorOfP_isCOddFactor a) (petFactorOfP_isCOddFactor b) (petFactorOfP_isCOddFactor c)
  have hunit_q : ∀ q : Fin 6,
      cycleVertexCost F0 F1 F2 q + unitHFin (pullUnitP a q) (pullUnitP b q) (pullUnitP c q) 25 26 27 ≤
        unitUncov (pullUnitP a q) (pullUnitP b q) (pullUnitP c q) +
        unitHFin (pullUnitP a q) (pullUnitP b q) (pullUnitP c q) 29 30 31 := by
    intro q
    set ua := pullUnitP a q with hua
    set ub := pullUnitP b q with hub_def
    set uc := pullUnitP c q with huc
    have hub := unit_potential_bound ua ub uc
      (pullUnitP_isPM a q) (pullUnitP_isPM b q) (pullUnitP_isPM c q)
    dsimp only at hub
    have hin : edgeMult F0 F1 F2 (petEdge (cycleIncIndices q).1) =
        unitOddInFin ua + unitOddInFin ub + unitOddInFin uc := by
      let prev : Fin 6 := ⟨(q.val + 5) % 6, by omega⟩
      have hdist := of_decide_eq_true (List.all_eq_true.mp p6_cycle_inc_distinct_check q (List.mem_finRange q))
      have he0 : petEdge (cycleIncIndices q).1 = petEdge (cycleIncIndices prev).2.2 :=
        congrArg petEdge hdist.2.2.2
      have hmem : ∀ M : OpenBlockPM .P,
          (if petEdge (cycleIncIndices q).1 ∈ petFactorOfP M then 1 else 0) = unitOddInFin (pullUnitP M q) := by
        intro M
        simp only [he0, petFactorOfP_cycle_iff M prev]
        have hprev_eq : unitOddOutFin (pullUnitP M prev) = unitOddInFin (pullUnitP M q) := by
          by_cases hq0 : q.val = 0
          · have hprev5 : prev = 5 := Fin.ext (by dsimp [prev]; omega)
            have hq0' : q = 0 := Fin.ext hq0
            rw [hprev5, hq0']
            unfold unitOddOutFin unitOddInFin
            rw [show (29 : EdgeIndexU) = ⟨29 + (0 : Fin 3).val, by decide⟩ from rfl,
              show (30 : EdgeIndexU) = ⟨29 + (1 : Fin 3).val, by decide⟩ from rfl,
              show (31 : EdgeIndexU) = ⟨29 + (2 : Fin 3).val, by decide⟩ from rfl,
              show (25 : EdgeIndexU) = ⟨25 + (0 : Fin 3).val, by decide⟩ from rfl,
              show (26 : EdgeIndexU) = ⟨25 + (1 : Fin 3).val, by decide⟩ from rfl,
              show (27 : EdgeIndexU) = ⟨25 + (2 : Fin 3).val, by decide⟩ from rfl]
            simp only [pullUnitP_right_mem, pullUnitP_left_mem]
            have hp := openBlockPM_boundary_parity M
            simp only [Fin.sum_univ_three] at hp
            exact hp.symm
          · have hprev_lt : prev.val < 5 := by dsimp [prev]; omega
            have hq_succ : (⟨prev.val + 1, by omega⟩ : Fin 6) = q := by ext; dsimp [prev]; omega
            rw [pullUnitP_oddOut_eq_oddIn_succ M prev hprev_lt, hq_succ]
        rw [hprev_eq]
        have hmod2 : unitOddInFin (pullUnitP M q) < 2 := Nat.mod_lt _ (by decide)
        split_ifs with heq <;> omega
      unfold edgeMult; dsimp only [F0, F1, F2]
      rw [hmem a, hmem b, hmem c]
    have hthird : edgeMult F0 F1 F2 (petEdge (cycleIncIndices q).2.1) =
        unitOnFFin ua + unitOnFFin ub + unitOnFFin uc := by
      have hmem : ∀ M : OpenBlockPM .P,
          (if petEdge (cycleIncIndices q).2.1 ∈ petFactorOfP M then 1 else 0) = unitOnFFin (pullUnitP M q) := by
        intro M; simp only [petFactorOfP_spoke_iff M q]; rfl
      unfold edgeMult; dsimp only [F0, F1, F2]
      rw [hmem a, hmem b, hmem c]
    have hout : edgeMult F0 F1 F2 (petEdge (cycleIncIndices q).2.2) =
        unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc := by
      have hmem : ∀ M : OpenBlockPM .P,
          (if petEdge (cycleIncIndices q).2.2 ∈ petFactorOfP M then 1 else 0) = unitOddOutFin (pullUnitP M q) := by
        intro M; simp only [petFactorOfP_cycle_iff M q]
        have hmod2 : unitOddOutFin (pullUnitP M q) < 2 := Nat.mod_lt _ (by decide)
        split_ifs with heq <;> omega
      unfold edgeMult; dsimp only [F0, F1, F2]
      rw [hmem a, hmem b, hmem c]
    have hvc : cycleVertexCost F0 F1 F2 q ≤
        (if unitProperFin ua ub uc then
          (if 1 ≤ unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc then
            unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc - 1
          else 1 - (unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc))
        else
          max (if 1 ≤ unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc then
            unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc - 1
          else 1 - (unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc)) 1) := by
      unfold cycleVertexCost
      dsimp only
      rw [hin, hthird, hout]
      by_cases hp : unitProperFin ua ub uc
      · have hm : unitOddInFin ua + unitOddInFin ub + unitOddInFin uc = 1 ∧
            unitOnFFin ua + unitOnFFin ub + unitOnFFin uc = 1 ∧
            unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc = 1 := by
          unfold unitProperFin at hp
          omega
        simp [hp, hm]
      · have hpa := unit_matching_parity ua (pullUnitP_isPM a q)
        have hpb := unit_matching_parity ub (pullUnitP_isPM b q)
        have hpc := unit_matching_parity uc (pullUnitP_isPM c q)
        have hnot : ¬(unitOddInFin ua + unitOddInFin ub + unitOddInFin uc = 1 ∧
            unitOnFFin ua + unitOnFFin ub + unitOnFFin uc = 1 ∧
            unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc = 1) := by
          intro hm
          apply hp
          unfold unitProperFin
          omega
        simp only [hp, hnot, ↓reduceIte]
        by_cases h1 : 1 ≤ unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc
        · simp only [h1, ↓reduceIte]
          have habs : Int.natAbs (((unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc : Nat) : Int) - 1) =
              unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc - 1 := by omega
          rw [habs]
        · simp only [h1, ↓reduceIte]
          have habs : Int.natAbs (((unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc : Nat) : Int) - 1) =
              1 - (unitOddOutFin ua + unitOddOutFin ub + unitOddOutFin uc) := by omega
          rw [habs]
    by_cases hp : unitProperFin ua ub uc
    · simp only [hp, ↓reduceIte] at hub hvc
      split_ifs at hub hvc <;> omega
    · simp only [hp, ↓reduceIte] at hub hvc
      split_ifs at hub hvc <;> omega
  have hsum_q := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) fun q _ => hunit_q q
  simp only [Finset.sum_add_distrib] at hsum_q
  have htel : ∑ q : Fin 6, unitHFin (pullUnitP a q) (pullUnitP b q) (pullUnitP c q) 25 26 27 +
      boundaryH a.rightD b.rightD c.rightD =
      boundaryH a.leftD b.leftD c.leftD +
      ∑ q : Fin 6, unitHFin (pullUnitP a q) (pullUnitP b q) (pullUnitP c q) 29 30 31 := by
    simp only [Fin.sum_univ_six]
    have hj0 : unitHFin (pullUnitP a 0) (pullUnitP b 0) (pullUnitP c 0) 29 30 31 =
        unitHFin (pullUnitP a 1) (pullUnitP b 1) (pullUnitP c 1) 25 26 27 := pullUnitP_h_join a b c 0 (by decide)
    have hj1 : unitHFin (pullUnitP a 1) (pullUnitP b 1) (pullUnitP c 1) 29 30 31 =
        unitHFin (pullUnitP a 2) (pullUnitP b 2) (pullUnitP c 2) 25 26 27 := pullUnitP_h_join a b c 1 (by decide)
    have hj2 : unitHFin (pullUnitP a 2) (pullUnitP b 2) (pullUnitP c 2) 29 30 31 =
        unitHFin (pullUnitP a 3) (pullUnitP b 3) (pullUnitP c 3) 25 26 27 := pullUnitP_h_join a b c 2 (by decide)
    have hj3 : unitHFin (pullUnitP a 3) (pullUnitP b 3) (pullUnitP c 3) 29 30 31 =
        unitHFin (pullUnitP a 4) (pullUnitP b 4) (pullUnitP c 4) 25 26 27 := pullUnitP_h_join a b c 3 (by decide)
    have hj4 : unitHFin (pullUnitP a 4) (pullUnitP b 4) (pullUnitP c 4) 29 30 31 =
        unitHFin (pullUnitP a 5) (pullUnitP b 5) (pullUnitP c 5) 25 26 27 := pullUnitP_h_join a b c 4 (by decide)
    rw [pullUnitP_h_left, pullUnitP_h_right, hj0, hj1, hj2, hj3, hj4]
    omega
  have hpart := p6_uncov_partition_le a b c
  unfold petersenCOddCost at hpet
  dsimp only [F0, F1, F2] at hpet hsum_q
  omega

/-- Lower bound for `N_6` (`lem:cc6blocks`): for every open-block 3-matching `(a, b, c)`,
`h(left) <= uncov(a, b, c) + h(right)`. -/
theorem n6_blocks_bound (a b c : OpenBlockPM .N) :
    boundaryH a.leftD b.leftD c.leftD ≤
      openBlockUncov .N a b c + boundaryH a.rightD b.rightD c.rightD := by
  have hunit_q : ∀ q : Fin 3,
      unitHFin (pullUnitN a q) (pullUnitN b q) (pullUnitN c q) 25 26 27 ≤
        unitUncov (pullUnitN a q) (pullUnitN b q) (pullUnitN c q) +
        unitHFin (pullUnitN a q) (pullUnitN b q) (pullUnitN c q) 29 30 31 := by
    intro q
    have hub := unit_potential_bound (pullUnitN a q) (pullUnitN b q) (pullUnitN c q)
      (pullUnitN_isPM a q) (pullUnitN_isPM b q) (pullUnitN_isPM c q)
    omega
  have hsum_q := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun q _ => hunit_q q
  simp only [Finset.sum_add_distrib] at hsum_q
  have htel : ∑ q : Fin 3, unitHFin (pullUnitN a q) (pullUnitN b q) (pullUnitN c q) 25 26 27 +
      boundaryH a.rightD b.rightD c.rightD =
      boundaryH a.leftD b.leftD c.leftD +
      ∑ q : Fin 3, unitHFin (pullUnitN a q) (pullUnitN b q) (pullUnitN c q) 29 30 31 := by
    simp only [Fin.sum_univ_three]
    have hj0 : unitHFin (pullUnitN a 0) (pullUnitN b 0) (pullUnitN c 0) 29 30 31 =
        unitHFin (pullUnitN a 1) (pullUnitN b 1) (pullUnitN c 1) 25 26 27 := pullUnitN_h_join a b c 0 (by decide)
    have hj1 : unitHFin (pullUnitN a 1) (pullUnitN b 1) (pullUnitN c 1) 29 30 31 =
        unitHFin (pullUnitN a 2) (pullUnitN b 2) (pullUnitN c 2) 25 26 27 := pullUnitN_h_join a b c 1 (by decide)
    rw [pullUnitN_h_left, pullUnitN_h_right, hj0, hj1]
    omega
  have hpart : ∑ q : Fin 3, unitUncov (pullUnitN a q) (pullUnitN b q) (pullUnitN c q) ≤
      openBlockUncov .N a b c := by
    let uncovSlots : Finset (PoleSlot .N) :=
      ((cc6PoleGraph .N).edgeFinset.filter (fun e => e ∉ a.intern ∧ e ∉ b.intern ∧ e ∉ c.intern)).map
        ⟨PoleSlot.internal, fun _ _ h => by cases h; rfl⟩ ∪
      ((Finset.univ : Finset (Fin 3)).filter (fun j => a.rightD j = false ∧ b.rightD j = false ∧ c.rightD j = false)).map
        ⟨PoleSlot.right, fun _ _ h => by cases h; rfl⟩
    have hd_lr : Disjoint
        (((cc6PoleGraph .N).edgeFinset.filter (fun e => e ∉ a.intern ∧ e ∉ b.intern ∧ e ∉ c.intern)).map
          ⟨PoleSlot.internal, fun _ _ h => by cases h; rfl⟩)
        (((Finset.univ : Finset (Fin 3)).filter (fun j => a.rightD j = false ∧ b.rightD j = false ∧ c.rightD j = false)).map
          ⟨PoleSlot.right, fun _ _ h => by cases h; rfl⟩) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
    have hcard_uncov : uncovSlots.card = openBlockUncov .N a b c := by
      dsimp [uncovSlots]
      rw [Finset.card_union_of_disjoint hd_lr, Finset.card_map, Finset.card_map]
      unfold openBlockUncov
      simp only [Finset.card_filter]
    let unitSet (q : Fin 3) := Finset.univ.filter fun idx : EdgeIndexU =>
      (idx.val < 25 ∨ 28 ≤ idx.val) ∧ idx ∉ pullUnitN a q ∧ idx ∉ pullUnitN b q ∧ idx ∉ pullUnitN c q
    let unitSlots (q : Fin 3) : Finset (PoleSlot .N) :=
      (unitSet q).map ⟨n6UnitSlot q, fun i1 i2 h =>
        of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
          n6UnitSlot_inj_check q (List.mem_finRange q)) i1 (List.mem_finRange i1)) i2 (List.mem_finRange i2)) h⟩
    have hunit_disj : ∀ q1 ∈ (Finset.univ : Finset (Fin 3)), ∀ q2 ∈ (Finset.univ : Finset (Fin 3)),
        q1 ≠ q2 → Disjoint (unitSlots q1) (unitSlots q2) := by
      intro q1 _ q2 _ hne
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [unitSlots, unitSet, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
      obtain ⟨i1, ⟨hc1, _⟩, rfl⟩ := hs1
      obtain ⟨i2, ⟨hc2, _⟩, heq⟩ := hs2
      have hci1 : i1 ∈ p6ChargedIndices := by simp [p6ChargedIndices, hc1]
      have hci2 : i2 ∈ p6ChargedIndices := by simp [p6ChargedIndices, hc2]
      have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp (List.all_eq_true.mp n6_charged_slot_inj_check q1 (List.mem_finRange q1))
          i1 hci1) q2 (List.mem_finRange q2)) i2 hci2) heq.symm
      exact hne h.1
    have hsub_slots : Finset.univ.biUnion unitSlots ⊆ uncovSlots := by
      intro s hs
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, unitSlots, unitSet,
        Finset.mem_map, Finset.mem_filter] at hs
      obtain ⟨q, idx, ⟨hc, hna, hnb, hnc⟩, rfl⟩ := hs
      have hci : idx ∈ p6ChargedIndices := by simp [p6ChargedIndices, hc]
      have hval := List.all_eq_true.mp (List.all_eq_true.mp n6_charged_valid_slot_check
        q (List.mem_finRange q)) idx hci
      have hmema : slotMem a (n6UnitSlot q idx) ≠ true := fun h => by
        apply hna; simp [pullUnitN, h]
      have hmemb : slotMem b (n6UnitSlot q idx) ≠ true := fun h => by
        apply hnb; simp [pullUnitN, h]
      have hmemc : slotMem c (n6UnitSlot q idx) ≠ true := fun h => by
        apply hnc; simp [pullUnitN, h]
      cases hsp : n6UnitSlot q idx with
      | internal e =>
        rw [hsp] at hval hmema hmemb hmemc
        have heG : e ∈ (cc6PoleGraph .N).edgeFinset := (isN6InternalEdge_iff e).mp hval
        have hna_int : e ∉ a.intern := fun h => hmema (by simp [slotMem, h])
        have hnb_int : e ∉ b.intern := fun h => hmemb (by simp [slotMem, h])
        have hnc_int : e ∉ c.intern := fun h => hmemc (by simp [slotMem, h])
        simp only [uncovSlots, Finset.mem_union, Finset.mem_map, Finset.mem_filter]
        left; refine ⟨e, ⟨heG, hna_int, hnb_int, hnc_int⟩, ?_⟩
        show PoleSlot.internal e = n6UnitSlot q idx
        rw [hsp]
      | left j =>
        rw [hsp] at hval; cases hval
      | right j =>
        rw [hsp] at hmema hmemb hmemc
        simp only [slotMem, Bool.not_eq_true] at hmema hmemb hmemc
        simp only [uncovSlots, Finset.mem_union, Finset.mem_map,
          Finset.mem_filter, Finset.mem_univ, true_and]
        right; refine ⟨j, ⟨hmema, hmemb, hmemc⟩, ?_⟩
        show PoleSlot.right j = n6UnitSlot q idx
        rw [hsp]
    rw [← hcard_uncov]
    have hle := Finset.card_le_card hsub_slots
    rw [Finset.card_biUnion hunit_disj] at hle
    have hsum_eq : ∑ q : Fin 3, (unitSlots q).card =
        ∑ q : Fin 3, unitUncov (pullUnitN a q) (pullUnitN b q) (pullUnitN c q) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.card_map, unitUncov_eq_card_filter]
    omega
  omega

end SnarkBounds.DefectRatio
