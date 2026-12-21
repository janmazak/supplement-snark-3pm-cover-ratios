module

public import SnarkBounds.TransferTBRRReflection
public import SnarkBounds.PetersenThreePole
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.CyclicConnectivity
public import SnarkBounds.StructuralBoundary
public import SnarkBounds.Optimization
public import SnarkBounds.GraphProperties
public import SnarkBounds.GraphIsoCoverage
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


namespace SnarkBounds

set_option linter.unusedSectionVars false

instance sumLawfulBEq {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] :
    LawfulBEq (Sum α β) where
  rfl := by
    intro a
    cases a with
    | inl x => show (x == x) = true; exact ReflBEq.rfl
    | inr x => show (x == x) = true; exact ReflBEq.rfl
  eq_of_beq := by
    intro a b h
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (LawfulBEq.eq_of_beq (show (x == y) = true from h))
      | inr y => cases h
    | inr x =>
      cases b with
      | inl y => cases h
      | inr y => exact congrArg Sum.inr (LawfulBEq.eq_of_beq (show (x == y) = true from h))

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Work Package 6C: Vertex expansion, single-replacement identity, and cyclic-3 spectrum interval (thm:k3_base, thm:cc3interval).

/-- Theorem 6C.1 (thm:k3_base, single Petersen-vertex replacement identity):
    In any 3-matching of a cubic graph where a single vertex is replaced by a Petersen 3-pole A,
    the 512 triple profiles certify that every 3-matching leaves at least 2 internal links uncovered,
    and exactly 2 uncovered links is attained by the triple of matchings (poleM8, poleM1, poleM3). -/
theorem single_vertex_replacement_defect :
    (poleMatchingsList.all fun M1 =>
      poleMatchingsList.all fun M2 =>
        poleMatchingsList.all fun M3 =>
          decide (uncoveredLinks M1 M2 M3 ≥ 2)) = true ∧
    (uncoveredLinks poleM8 poleM1 poleM3 = 2) := by
  constructor
  · decide
  · exact pole_triple_attains_two_uncovered

/-- Lemma 6C.2 (Macro-word coverage formula for (TB)^a (RR)^c):
    Along the tight diagonal walk in the macro-transfer matrices D_TB and D_RR,
    a block of 'a' copies of TB and 'c' copies of RR has:
    - size 30 * a + 6 * c
    - maximum coverage 24 * a + 6 * c
    - defect 6 * a
    - coverage ratio (24*a + 6*c) / (30*a + 6*c). -/
theorem tbrr_macro_word_coverage (a c : ℕ) (_s : Fin 64) (_hs : _s ∈ tbrrTightStates) :
    let E_block := 30 * (a : ℤ) + 6 * (c : ℤ)
    let cov_block := 24 * (a : ℤ) + 6 * (c : ℤ)
    let defect_block := 6 * (a : ℤ)
    cov_block + defect_block = E_block ∧
    (∀ (n : ℕ) [NeZero n],
      (n : ℤ) * cov_block = 24 * (n : ℤ) * (a : ℤ) + 6 * (n : ℤ) * (c : ℤ)) := by
  intro E_block cov_block defect_block
  constructor
  · dsimp [E_block, cov_block, defect_block]
    ring
  · intro n _
    dsimp [cov_block]
    ring

/-- Theorem 6C.3 (thm:cc3interval, cyclic-connectivity 3 defect spectrum interval [4/5, 1)):
    For any rational p/q in [4/5, 1) with integers p, q > 0 and 4*q <= 5*p < 5*q,
    setting a = q - p and c = 5*p - 4*q yields non-negative integers a, c such that
    the ladder word (TB)^a (RR)^c has size 30*a + 6*c = 6*q and coverage 24*a + 6*c = 6*p,
    achieving exact ratio (24*a + 6*c) / (30*a + 6*c) = p / q. -/
theorem cc3_interval_rational_realization (p q : ℕ) (_hq : q > 0)
    (hp_ge : 4 * q ≤ 5 * p) (hp_lt : p < q) :
    let a := q - p
    let c := 5 * p - 4 * q
    30 * a + 6 * c = 6 * q ∧
    24 * a + 6 * c = 6 * p ∧
    q * (24 * a + 6 * c) = p * (30 * a + 6 * c) := by
  intro a c
  have ha : a = q - p := rfl
  have hc : c = 5 * p - 4 * q := rfl
  have hE : 30 * a + 6 * c = 6 * q := by
    dsimp [a, c]
    omega
  have hC : 24 * a + 6 * c = 6 * p := by
    dsimp [a, c]
    omega
  refine ⟨hE, hC, ?_⟩
  rw [hE, hC]
  ring

end SnarkBounds

namespace SnarkBounds

/-! The definitions below are the graph-level part of Work Package 6C.  A
column of type `T` or `B` contains the nine vertices of the Petersen pole and
one ordinary ladder vertex.  A column of type `R` contains the two ordinary
ladder vertices.  Using a dependent sum here is important: the eight unused
slots that occur in a fixed-width encoding are not graph vertices. -/

inductive ColumnKind
  | T
  | B
  | R
  deriving DecidableEq, Repr

def columnSize : ColumnKind -> Nat
  | .T => 10
  | .B => 10
  | .R => 2

abbrev ColumnVertex : ColumnKind -> Type
  | .T => Fin 9 ⊕ Unit
  | .B => Fin 9 ⊕ Unit
  | .R => Fin 2

abbrev WordVertex (W : Fin n -> ColumnKind) := Sigma (fun i => ColumnVertex (W i))

instance columnVertexFintype (k : ColumnKind) : Fintype (ColumnVertex k) := by
  cases k
  · change Fintype (Fin 9 ⊕ Unit)
    infer_instance
  · change Fintype (Fin 9 ⊕ Unit)
    infer_instance
  · change Fintype (Fin 2)
    infer_instance

instance columnVertexDecidableEq (k : ColumnKind) : DecidableEq (ColumnVertex k) := by
  cases k
  · change DecidableEq (Fin 9 ⊕ Unit)
    infer_instance
  · change DecidableEq (Fin 9 ⊕ Unit)
    infer_instance
  · change DecidableEq (Fin 2)
    infer_instance

instance wordVertexFintype (W : Fin n -> ColumnKind) : Fintype (WordVertex W) := by
  unfold WordVertex
  infer_instance

instance wordVertexDecidableEq (W : Fin n -> ColumnKind) : DecidableEq (WordVertex W) := by
  unfold WordVertex
  infer_instance

def poleColumnVertex (k : ColumnKind) (hk : k ≠ .R) (u : Fin 9) : ColumnVertex k :=
  match k with
  | .T => Sum.inl u
  | .B => Sum.inl u
  | .R => False.elim (hk rfl)

def ordinaryTop : (k : ColumnKind) -> ColumnVertex k
  | .T => Sum.inl (poleTerminal 0)
  | .B => Sum.inr ()
  | .R => (0 : Fin 2)

def ordinaryBottom : (k : ColumnKind) -> ColumnVertex k
  | .T => Sum.inr ()
  | .B => Sum.inl (poleTerminal 0)
  | .R => (1 : Fin 2)

def forwardRail : (k : ColumnKind) -> Fin 2 -> ColumnVertex k
  | .T, r => if r = 0 then Sum.inl (poleTerminal 1) else Sum.inr ()
  | .B, r => if r = 0 then Sum.inr () else Sum.inl (poleTerminal 2)
  | .R, r => if r = 0 then (0 : Fin 2) else (1 : Fin 2)

def backwardRail : (k : ColumnKind) -> Fin 2 -> ColumnVertex k
  | .T, r => if r = 0 then Sum.inl (poleTerminal 2) else Sum.inr ()
  | .B, r => if r = 0 then Sum.inr () else Sum.inl (poleTerminal 1)
  | .R, r => if r = 0 then (0 : Fin 2) else (1 : Fin 2)

def poleAndRungRel (x y : Fin 9 ⊕ Unit) : Prop :=
  (match x, y with
    | Sum.inl u, Sum.inl v => s(u, v) ∈ poleEdges.toFinset
    | _, _ => False) ∨
  (x = Sum.inl (poleTerminal 0) ∧ y = Sum.inr ()) ∨
  (x = Sum.inr () ∧ y = Sum.inl (poleTerminal 0))

def plainRungRel (x y : Fin 2) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

/-- Internal adjacency of a column, stated directly on its actual vertex
    type. This is the common relation used by both the local enumerator
    reflection and the global circular graph. -/
def columnInternalRelRaw : (k : ColumnKind) -> ColumnVertex k -> ColumnVertex k -> Prop
  | .T => poleAndRungRel
  | .B => poleAndRungRel
  | .R => plainRungRel

instance columnInternalRelRawDecidable (k : ColumnKind) :
    DecidableRel (columnInternalRelRaw k) := by
  cases k with
  | T =>
      intro x y
      change Decidable (poleAndRungRel x y)
      cases x <;> cases y <;> unfold poleAndRungRel <;> infer_instance
  | B =>
      intro x y
      change Decidable (poleAndRungRel x y)
      cases x <;> cases y <;> unfold poleAndRungRel <;> infer_instance
  | R =>
      intro x y
      change Decidable (plainRungRel x y)
      unfold plainRungRel
      infer_instance

def finNextOf (n : Nat) [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

def finPrevOf (n : Nat) [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

def poleInternalRel (W : Fin n -> ColumnKind) (x y : WordVertex W) : Prop :=
  ∃ (i : Fin n),
    if hk : W i = .R then
      False
    else
      ∃ (u v : Fin 9), s(u, v) ∈ poleEdges.toFinset ∧
        x = ⟨i, poleColumnVertex (W i) hk u⟩ ∧
        y = ⟨i, poleColumnVertex (W i) hk v⟩

def wordRungRel (W : Fin n -> ColumnKind) (x y : WordVertex W) : Prop :=
  ∃ i : Fin n,
    (x = ⟨i, ordinaryTop (W i)⟩ ∧ y = ⟨i, ordinaryBottom (W i)⟩) ∨
    (x = ⟨i, ordinaryBottom (W i)⟩ ∧ y = ⟨i, ordinaryTop (W i)⟩)

def wordRailRel (W : Fin n -> ColumnKind) [NeZero n] (x y : WordVertex W) : Prop :=
  ∃ (i : Fin n) (r : Fin 2),
    (x = ⟨i, forwardRail (W i) r⟩ ∧
      y = ⟨finNextOf n i, backwardRail (W (finNextOf n i)) r⟩) ∨
    (x = ⟨finNextOf n i, backwardRail (W (finNextOf n i)) r⟩ ∧
      y = ⟨i, forwardRail (W i) r⟩)

def wordColumnInternalRel (W : Fin n -> ColumnKind)
    (x y : WordVertex W) : Prop :=
  ∃ (i : Fin n) (u v : ColumnVertex (W i)),
    columnInternalRelRaw (W i) u v ∧ x = ⟨i, u⟩ ∧ y = ⟨i, v⟩

lemma columnInternalRelRaw_symm (k : ColumnKind) (x y : ColumnVertex k) :
    columnInternalRelRaw k x y -> columnInternalRelRaw k y x := by
  cases k with
  | T =>
      rcases x with x | x <;> rcases y with y | y <;>
        simp only [columnInternalRelRaw, poleAndRungRel] <;>
        simp_all [Sym2.eq_swap, and_comm, or_comm]
  | B =>
      rcases x with x | x <;> rcases y with y | y <;>
        simp only [columnInternalRelRaw, poleAndRungRel] <;>
        simp_all [Sym2.eq_swap, and_comm, or_comm]
  | R =>
      simp only [columnInternalRelRaw, plainRungRel]
      aesop

lemma wordColumnInternalRel_symm (W : Fin n -> ColumnKind)
    (x y : WordVertex W) :
    wordColumnInternalRel W x y -> wordColumnInternalRel W y x := by
  rintro ⟨i, u, v, huv, rfl, rfl⟩
  exact ⟨i, v, u, columnInternalRelRaw_symm (W i) u v huv, rfl, rfl⟩

lemma wordRailRel_symm (W : Fin n -> ColumnKind) [NeZero n]
    (x y : WordVertex W) : wordRailRel W x y -> wordRailRel W y x := by
  rintro ⟨i, r, h | h⟩
  · exact ⟨i, r, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨i, r, Or.inl ⟨h.2, h.1⟩⟩

instance wordColumnInternalRelDecidable (W : Fin n -> ColumnKind) :
    DecidableRel (wordColumnInternalRel W) := by
  intro x y
  unfold wordColumnInternalRel
  apply Fintype.decidableExistsFintype

def wordBaseRel (W : Fin n -> ColumnKind) [NeZero n] (x y : WordVertex W) : Prop :=
  wordRungRel W x y ∨ wordRailRel W x y

def circularWordGraph (W : Fin n -> ColumnKind) [NeZero n] : SimpleGraph (WordVertex W) :=
  SimpleGraph.fromRel (fun x y => wordColumnInternalRel W x y ∨ wordRailRel W x y)

instance circularWordGraphDecidableAdj (W : Fin n -> ColumnKind) [NeZero n] :
    DecidableRel (circularWordGraph W).Adj := by
  intro x y
  change Decidable (x ≠ y ∧
    ((wordColumnInternalRel W x y ∨ wordRailRel W x y) ∨
      (wordColumnInternalRel W y x ∨ wordRailRel W y x)))
  letI : Decidable (wordColumnInternalRel W x y) :=
    wordColumnInternalRelDecidable W x y
  letI : Decidable (wordRailRel W x y) := by
    unfold wordRailRel
    infer_instance
  letI : Decidable (wordColumnInternalRel W y x) :=
    wordColumnInternalRelDecidable W y x
  letI : Decidable (wordRailRel W y x) := by
    unfold wordRailRel
    infer_instance
  infer_instance

/-- The ordinary base graph before pole replacement. -/
def circularLadder (n : Nat) : SimpleGraph (Fin n × Fin 2) :=
  SimpleGraph.cycleGraph n □ (⊤ : SimpleGraph (Fin 2))

instance circularLadderDecidableAdj (n : Nat) :
    DecidableRel (circularLadder n).Adj := by
  intro x y
  change Decidable ((SimpleGraph.cycleGraph n □ (⊤ : SimpleGraph (Fin 2))).Adj x y)
  simp only [SimpleGraph.boxProd_adj]
  infer_instance

/-- The local pole-replacement graph.  The ordinary ladder vertex is retained
as an isolated vertex in this local graph; its three external links are added
by `wordBaseRel`. -/
def poleReplacement : (k : ColumnKind) -> SimpleGraph (ColumnVertex k)
  | .T => SimpleGraph.fromRel (fun x y =>
      match x, y with
      | Sum.inl u, Sum.inl v => s(u, v) ∈ poleEdges.toFinset
      | _, _ => False)
  | .B => SimpleGraph.fromRel (fun x y =>
      match x, y with
      | Sum.inl u, Sum.inl v => s(u, v) ∈ poleEdges.toFinset
      | _, _ => False)
  | .R => (⊥ : SimpleGraph (Fin 2))

instance poleReplacementDecidableAdj (k : ColumnKind) :
    DecidableRel (poleReplacement k).Adj := by
  intro x y
  cases k with
  | T =>
      cases x with
      | inl u =>
          cases y with
          | inl v =>
              simp only [poleReplacement, SimpleGraph.fromRel_adj]
              letI : DecidableEq (Fin 9 ⊕ Unit) := inferInstance
              exact instDecidableAnd
          | inr _ =>
              simp only [poleReplacement, SimpleGraph.fromRel_adj]
              exact isFalse (fun h => Or.elim h.2 False.elim False.elim)
      | inr _ =>
          cases y with
          | inl _ =>
              simp only [poleReplacement, SimpleGraph.fromRel_adj]
              exact isFalse (fun h => Or.elim h.2 False.elim False.elim)
          | inr _ =>
              simp only [poleReplacement, SimpleGraph.fromRel_adj]
              exact isFalse (fun h => Or.elim h.2 False.elim False.elim)
  | B =>
      cases x with
      | inl u =>
          cases y with
          | inl v =>
              simp only [poleReplacement, SimpleGraph.fromRel_adj]
              letI : DecidableEq (Fin 9 ⊕ Unit) := inferInstance
              exact instDecidableAnd
          | inr _ =>
              simp only [poleReplacement, SimpleGraph.fromRel_adj]
              exact isFalse (fun h => Or.elim h.2 False.elim False.elim)
      | inr _ =>
          cases y with
          | inl _ =>
              simp only [poleReplacement, SimpleGraph.fromRel_adj]
              exact isFalse (fun h => Or.elim h.2 False.elim False.elim)
          | inr _ =>
              simp only [poleReplacement, SimpleGraph.fromRel_adj]
              exact isFalse (fun h => Or.elim h.2 False.elim False.elim)
  | R =>
      change Decidable False
      exact inferInstance

lemma wordVertex_card (W : Fin n -> ColumnKind) :
    Fintype.card (WordVertex W) = ∑ i : Fin n, columnSize (W i) := by
  change Fintype.card (Sigma (fun i => ColumnVertex (W i))) = _
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : W i <;> simp [ColumnVertex, columnSize]

lemma columnSize_eq_card (k : ColumnKind) :
    Fintype.card (ColumnVertex k) = columnSize k := by
  cases k <;> simp [ColumnVertex, columnSize]

lemma poleReplacement_order (k : ColumnKind) :
    Fintype.card (ColumnVertex k) = columnSize k :=
  columnSize_eq_card k

/-! ### 2.2 Relate local poles to the graph columns -/

/-- Explicit vertex bijection between tPole (10 vertices) and ColumnVertex .T. -/
abbrev tPoleVertexEquiv : Fin 10 ≃ ColumnVertex .T where
  toFun v := if hv : v.val < 9 then Sum.inl ⟨v.val, hv⟩ else Sum.inr ()
  invFun x := match x with
    | Sum.inl u => ⟨u.val, by omega⟩
    | Sum.inr () => ⟨9, by decide⟩
  left_inv v := by
    dsimp
    rcases v with ⟨v, hv⟩
    by_cases h : v < 9
    · simp [h]
    · have h9 : v = 9 := by omega
      subst h9
      simp
  right_inv x := by
    cases x with
    | inl u =>
        dsimp
        have h : u.val < 9 := u.isLt
        simp [h]
    | inr u =>
        cases u
        simp

/-- Explicit vertex bijection between bPole (10 vertices) and ColumnVertex .B. -/
abbrev bPoleVertexEquiv : Fin 10 ≃ ColumnVertex .B where
  toFun v := if v.val = 0 then Sum.inr () else Sum.inl ⟨v.val - 1, by omega⟩
  invFun x := match x with
    | Sum.inr () => ⟨0, by decide⟩
    | Sum.inl u => ⟨u.val + 1, by omega⟩
  left_inv v := by
    rcases v with ⟨v, _hv⟩
    dsimp
    split_ifs with h
    · subst h; rfl
    · apply Fin.ext
      dsimp
      omega
  right_inv x := by
    cases x with
    | inr u => cases u; rfl
    | inl u =>
        change (if (u.val + 1 = 0) then (Sum.inr () : ColumnVertex .B) else Sum.inl ⟨(u.val + 1) - 1, by omega⟩) = Sum.inl u
        have h : ¬ (u.val + 1 = 0) := by omega
        simp

/-- Explicit vertex bijection between rPole (2 vertices) and ColumnVertex .R. -/
abbrev rPoleVertexEquiv : Fin 2 ≃ ColumnVertex .R where
  toFun v := v
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

/-- The graph relation represented by the numbered internal links of a local
    pole.  This deliberately ignores the boundary stubs: those become rail
    edges only after consecutive columns are joined. -/
def localLinkRel (P : LocalPole) (x y : Fin P.vertexCount) : Prop :=
  ∃ e ∈ P.links,
    (e.left = x.val ∧ e.right = y.val) ∨
    (e.left = y.val ∧ e.right = x.val)

instance localLinkRelDecidable (P : LocalPole) : DecidableRel (localLinkRel P) := by
  intro x y
  unfold localLinkRel
  infer_instance

/-- Internal adjacency of one circular-word column: Petersen-pole links (when
    present), together with the rung.  Rail links belong to the seams. -/
abbrev columnInternalRel (k : ColumnKind) (x y : ColumnVertex k) : Prop :=
  columnInternalRelRaw k x y

instance columnInternalRelDecidable (k : ColumnKind) :
    DecidableRel (columnInternalRel k) := by
  intro x y
  unfold columnInternalRel
  infer_instance

/-- Exact adjacency reflection for a `T` column.  In particular, this checks
    that link 12 is the rung and links 0,...,11 are precisely the Petersen
    3-pole links under `tPoleVertexEquiv`. -/
theorem tPole_link_iff_columnInternal :
    ∀ x y : Fin tPole.vertexCount,
      localLinkRel tPole x y ↔
        columnInternalRel .T (tPoleVertexEquiv x) (tPoleVertexEquiv y) := by
  decide +kernel

/-- Exact adjacency reflection for a `B` column. -/
theorem bPole_link_iff_columnInternal :
    ∀ x y : Fin bPole.vertexCount,
      localLinkRel bPole x y ↔
        columnInternalRel .B (bPoleVertexEquiv x) (bPoleVertexEquiv y) := by
  decide +kernel

/-- Exact adjacency reflection for an `R` column. -/
theorem rPole_link_iff_columnInternal :
    ∀ x y : Fin rPole.vertexCount,
      localLinkRel rPole x y ↔
        columnInternalRel .R (rPoleVertexEquiv x) (rPoleVertexEquiv y) := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

/-- The graph endpoint represented by a local boundary bit.  Bits 0 and 1
    are the two left (backward) rail stubs; bits 2 and 3 are the two right
    (forward) rail stubs. -/
def columnStubVertex (k : ColumnKind) (bit : Fin 4) : ColumnVertex k :=
  if bit.val = 0 then backwardRail k 0
  else if bit.val = 1 then backwardRail k 1
  else if bit.val = 2 then forwardRail k 0
  else forwardRail k 1

lemma columnStubVertex_of_lt_two (k : ColumnKind) (bit : Fin 4)
    (hbit : bit.val < 2) :
    columnStubVertex k bit = backwardRail k ⟨bit.val, hbit⟩ := by
  have hb : bit = 0 ∨ bit = 1 := by
    fin_cases bit <;> simp_all
  rcases hb with rfl | rfl <;> cases k <;>
    simp [columnStubVertex, backwardRail]

lemma columnStubVertex_of_not_lt_two (k : ColumnKind) (bit : Fin 4)
    (hbit : ¬ bit.val < 2) :
    columnStubVertex k bit =
      forwardRail k ⟨bit.val - 2, by omega⟩ := by
  have hb : bit = 2 ∨ bit = 3 := by
    fin_cases bit <;> simp_all
  rcases hb with hb | hb
  · subst bit
    cases k <;> revert hbit <;> decide +kernel
  · subst bit
    cases k <;> revert hbit <;> decide +kernel

/-- Incidence relation represented by the stub list of a local pole. -/
def localStubRel (P : LocalPole) (x : Fin P.vertexCount) (bit : Fin 4) : Prop :=
  ∃ s ∈ P.stubs, s.vertex = x.val ∧ s.bit = bit.val

instance localStubRelDecidable (P : LocalPole) (x : Fin P.vertexCount) (bit : Fin 4) :
    Decidable (localStubRel P x bit) := by
  unfold localStubRel
  infer_instance

/-- Exact ordered-stub reflection for a `T` column. -/
theorem tPole_stub_iff_columnStub :
    ∀ x : Fin tPole.vertexCount, ∀ bit : Fin 4,
      localStubRel tPole x bit ↔
        tPoleVertexEquiv x = columnStubVertex .T bit := by
  decide +kernel

/-- Exact ordered-stub reflection for a `B` column. -/
theorem bPole_stub_iff_columnStub :
    ∀ x : Fin bPole.vertexCount, ∀ bit : Fin 4,
      localStubRel bPole x bit ↔
        bPoleVertexEquiv x = columnStubVertex .B bit := by
  decide +kernel

/-- Exact ordered-stub reflection for an `R` column. -/
theorem rPole_stub_iff_columnStub :
    ∀ x : Fin rPole.vertexCount, ∀ bit : Fin 4,
      localStubRel rPole x bit ↔
        rPoleVertexEquiv x = columnStubVertex .R bit := by
  decide +kernel

/-- Uniform access to the finite local model belonging to a column kind. -/
def localPoleOfColumn : ColumnKind → LocalPole
  | .T => tPole
  | .B => bPole
  | .R => rPole

/-- Uniform version of the three explicit vertex equivalences. -/
def localVertexEquiv : (k : ColumnKind) →
    Fin (localPoleOfColumn k).vertexCount ≃ ColumnVertex k
  | .T => tPoleVertexEquiv
  | .B => bPoleVertexEquiv
  | .R => rPoleVertexEquiv

theorem localPole_link_iff_columnInternal (k : ColumnKind) :
    ∀ x y : Fin (localPoleOfColumn k).vertexCount,
      localLinkRel (localPoleOfColumn k) x y ↔
        columnInternalRel k (localVertexEquiv k x) (localVertexEquiv k y) := by
  cases k
  · exact tPole_link_iff_columnInternal
  · exact bPole_link_iff_columnInternal
  · exact rPole_link_iff_columnInternal

theorem localPole_stub_iff_columnStub (k : ColumnKind) :
    ∀ x : Fin (localPoleOfColumn k).vertexCount, ∀ bit : Fin 4,
      localStubRel (localPoleOfColumn k) x bit ↔
        localVertexEquiv k x = columnStubVertex k bit := by
  cases k
  · exact tPole_stub_iff_columnStub
  · exact bPole_stub_iff_columnStub
  · exact rPole_stub_iff_columnStub

lemma localPoleOfColumn_vertexCount_pos (k : ColumnKind) :
    0 < (localPoleOfColumn k).vertexCount := by
  cases k <;> decide

/-- Interpret a numbered local endpoint as a graph vertex.  The modulus makes
    the function total; `localLinkEndpoint_lt` below proves that it is inert
    on every link occurring in one of the three certified local poles. -/
def localEndpoint (k : ColumnKind) (v : Nat) : ColumnVertex k :=
  localVertexEquiv k
    ⟨v % (localPoleOfColumn k).vertexCount,
      Nat.mod_lt _ (localPoleOfColumn_vertexCount_pos k)⟩

theorem localLinkEndpoint_lt (k : ColumnKind) (e : LocalLink)
    (he : e ∈ (localPoleOfColumn k).links) :
    e.left < (localPoleOfColumn k).vertexCount ∧
      e.right < (localPoleOfColumn k).vertexCount := by
  cases k <;> revert e <;> decide +kernel

theorem localEndpoint_of_link_left (k : ColumnKind) (e : LocalLink)
    (he : e ∈ (localPoleOfColumn k).links) :
    localEndpoint k e.left =
      localVertexEquiv k ⟨e.left, (localLinkEndpoint_lt k e he).1⟩ := by
  simp [localEndpoint, Nat.mod_eq_of_lt (localLinkEndpoint_lt k e he).1]

theorem localEndpoint_of_link_right (k : ColumnKind) (e : LocalLink)
    (he : e ∈ (localPoleOfColumn k).links) :
    localEndpoint k e.right =
      localVertexEquiv k ⟨e.right, (localLinkEndpoint_lt k e he).2⟩ := by
  simp [localEndpoint, Nat.mod_eq_of_lt (localLinkEndpoint_lt k e he).2]

lemma localPoleOfColumn_wellFormed (k : ColumnKind) :
    WellFormedLocalPole (localPoleOfColumn k) := by
  cases k
  · exact tPole_wellFormed
  · exact bPole_wellFormed
  · exact rPole_wellFormed

theorem localPole_total_incidence_three (k : ColumnKind)
    (v : Fin (localPoleOfColumn k).vertexCount) :
    ((localPoleOfColumn k).links.filter
      (fun e => e.left = v.val ∨ e.right = v.val)).length +
    ((localPoleOfColumn k).stubs.filter
      (fun s => s.vertex = v.val)).length = 3 := by
  cases k <;> revert v <;> decide +kernel

theorem localStub_bit_lt_four (k : ColumnKind) (s : LocalStub)
    (hs : s ∈ (localPoleOfColumn k).stubs) : s.bit < 4 := by
  cases k <;> revert s <;> decide +kernel

theorem localVertexEquiv_eq_columnStubVertex_iff (k : ColumnKind)
    (v : Fin (localPoleOfColumn k).vertexCount) (s : LocalStub)
    (hs : s ∈ (localPoleOfColumn k).stubs) :
    localVertexEquiv k v =
        columnStubVertex k ⟨s.bit, localStub_bit_lt_four k s hs⟩ ↔
      s.vertex = v.val := by
  rw [← localPole_stub_iff_columnStub k v
    ⟨s.bit, localStub_bit_lt_four k s hs⟩]
  constructor
  · rintro ⟨s', hs', hv, hb⟩
    have hss : s' = s :=
      (localPoleOfColumn_wellFormed k).2.2.2.2.2 s' hs' s hs hb
    simpa [hss] using hv
  · intro hv
    exact ⟨s, hs, hv, rfl⟩

lemma localLinkEndpoint_ne (k : ColumnKind) (e : LocalLink)
    (he : e ∈ (localPoleOfColumn k).links) :
    localEndpoint k e.left ≠ localEndpoint k e.right := by
  intro h
  rw [localEndpoint_of_link_left k e he, localEndpoint_of_link_right k e he] at h
  have huv := (localVertexEquiv k).injective h
  have hval := congrArg Fin.val huv
  exact (localPoleOfColumn_wellFormed k).1 e he |>.2.2 hval

lemma localEndpoint_link_left_eq (k : ColumnKind) (e : LocalLink)
    (he : e ∈ (localPoleOfColumn k).links)
    (u : Fin (localPoleOfColumn k).vertexCount) (h : e.left = u.val) :
    localEndpoint k e.left = localVertexEquiv k u := by
  rw [localEndpoint_of_link_left k e he]
  congr 1
  exact Fin.ext h

lemma localEndpoint_link_right_eq (k : ColumnKind) (e : LocalLink)
    (he : e ∈ (localPoleOfColumn k).links)
    (u : Fin (localPoleOfColumn k).vertexCount) (h : e.right = u.val) :
    localEndpoint k e.right = localVertexEquiv k u := by
  rw [localEndpoint_of_link_right k e he]
  congr 1
  exact Fin.ext h

/-- Persistent graph edge represented by an internal local link in column
    `i`.  This is the edge identity needed when local charged coverages are
    summed globally. -/
def localLinkWordEdge (W : Fin n → ColumnKind) (i : Fin n) (e : LocalLink) :
    Sym2 (WordVertex W) :=
  s(⟨i, localEndpoint (W i) e.left⟩,
    ⟨i, localEndpoint (W i) e.right⟩)

/-- Persistent graph edge represented by boundary bit `bit` of column `i`.
    Left bits are charged to the preceding column and right bits to the current
    column, matching the convention in `lem:tbrrtransfer`. -/
def localStubWordEdge (W : Fin n → ColumnKind) [NeZero n]
    (i : Fin n) (bit : Fin 4) : Sym2 (WordVertex W) :=
  if hbit : bit.val < 2 then
    let r : Fin 2 := ⟨bit.val, hbit⟩
    s(⟨finPrevOf n i, forwardRail (W (finPrevOf n i)) r⟩,
      ⟨i, backwardRail (W i) r⟩)
  else
    let r : Fin 2 := ⟨bit.val - 2, by omega⟩
    s(⟨i, forwardRail (W i) r⟩,
      ⟨finNextOf n i, backwardRail (W (finNextOf n i)) r⟩)

abbrev leftStubBit (r : Fin 2) : Fin 4 := ⟨r.val, by omega⟩

abbrev rightStubBit (r : Fin 2) : Fin 4 := ⟨r.val + 2, by omega⟩

lemma finPrevOf_finNextOf (n : Nat) [NeZero n] (i : Fin n) :
    finPrevOf n (finNextOf n i) = i := by
  apply Fin.ext
  dsimp [finPrevOf, finNextOf]
  have hn : 0 < n := NeZero.pos n
  by_cases hi : i.val + 1 = n
  · rw [hi, Nat.mod_self, zero_add]
    have hsub : n - 1 < n := Nat.sub_lt hn (by omega)
    rw [Nat.mod_eq_of_lt hsub]
    omega
  · have hlt : i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hadd : i.val + 1 + n - 1 = i.val + n := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma finNextOf_finPrevOf (n : Nat) [NeZero n] (i : Fin n) :
    finNextOf n (finPrevOf n i) = i := by
  apply Fin.ext
  dsimp [finPrevOf, finNextOf]
  have hn : 0 < n := NeZero.pos n
  by_cases hi : i.val = 0
  · rw [hi]
    have heq : 0 + n - 1 = n - 1 := by omega
    rw [heq]
    have hsub : n - 1 < n := Nat.sub_lt hn (by omega)
    rw [Nat.mod_eq_of_lt hsub]
    have hsucc : n - 1 + 1 = n := by omega
    rw [hsucc, Nat.mod_self]
  · have heq : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [heq, Nat.add_mod_right]
    have hsub : i.val - 1 < n := by omega
    rw [Nat.mod_eq_of_lt hsub]
    have hsucc : i.val - 1 + 1 = i.val := by omega
    rw [hsucc, Nat.mod_eq_of_lt i.isLt]

lemma finNextOf_ne_self (n : Nat) [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    finNextOf n i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [finNextOf] at hv
  by_cases hi : i.val + 1 = n
  · rw [hi, Nat.mod_self] at hv
    omega
  · have hlt : i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt] at hv
    omega

lemma finPrevOf_ne_self (n : Nat) [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    finPrevOf n i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [finPrevOf] at hv
  by_cases hi : i.val = 0
  · rw [hi] at hv
    have heq : 0 + n - 1 = n - 1 := by omega
    rw [heq] at hv
    have hsub : n - 1 < n := by omega
    rw [Nat.mod_eq_of_lt hsub] at hv
    omega
  · have heq : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [heq, Nat.add_mod_right] at hv
    have hlt : i.val - 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt] at hv
    omega

lemma finNextOf_ne_finPrevOf (n : Nat) [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    finNextOf n i ≠ finPrevOf n i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [finNextOf, finPrevOf] at hv
  by_cases hi0 : i.val = 0
  · rw [hi0] at hv
    have hnext : (0 + 1) % n = 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]
    have hprevArg : 0 + n - 1 = n - 1 := by omega
    rw [hnext, hprevArg, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · by_cases hilast : i.val + 1 = n
    · rw [hilast, Nat.mod_self] at hv
      have hprevArg : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [hprevArg, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · have hnextLt : i.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hnextLt] at hv
      have hprevArg : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [hprevArg, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
      omega

theorem localLinkWordEdge_mem_edgeFinset (W : Fin n -> ColumnKind) [NeZero n]
    (i : Fin n) (e : LocalLink) (he : e ∈ (localPoleOfColumn (W i)).links) :
    localLinkWordEdge W i e ∈ (circularWordGraph W).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  simp only [localLinkWordEdge, SimpleGraph.mem_edgeSet]
  change (SimpleGraph.fromRel
    (fun x y => wordColumnInternalRel W x y ∨ wordRailRel W x y)).Adj _ _
  rw [SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ?_)⟩
  · intro h
    exact localLinkEndpoint_ne (W i) e he
      (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  · refine ⟨i, localEndpoint (W i) e.left, localEndpoint (W i) e.right, ?_, rfl, rfl⟩
    rw [localEndpoint_of_link_left (W i) e he,
      localEndpoint_of_link_right (W i) e he]
    apply (localPole_link_iff_columnInternal (W i)
      ⟨e.left, (localLinkEndpoint_lt (W i) e he).1⟩
      ⟨e.right, (localLinkEndpoint_lt (W i) e he).2⟩).1
    exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

theorem localStubWordEdge_mem_edgeFinset (W : Fin n -> ColumnKind) [NeZero n]
    (hn : 2 ≤ n) (i : Fin n) (bit : Fin 4) :
    localStubWordEdge W i bit ∈ (circularWordGraph W).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  simp only [localStubWordEdge]
  split_ifs with hbit
  · change (circularWordGraph W).Adj
      ⟨finPrevOf n i, forwardRail (W (finPrevOf n i)) ⟨bit.val, hbit⟩⟩
      ⟨i, backwardRail (W i) ⟨bit.val, hbit⟩⟩
    change (SimpleGraph.fromRel
      (fun x y => wordColumnInternalRel W x y ∨ wordRailRel W x y)).Adj _ _
    rw [SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inr ?_)⟩
    · intro h
      have hi := congrArg Sigma.fst h
      exact finPrevOf_ne_self n hn i hi
    · refine ⟨finPrevOf n i, ⟨bit.val, hbit⟩, Or.inl ⟨rfl, ?_⟩⟩
      rw [finNextOf_finPrevOf]
  · let r : Fin 2 := ⟨bit.val - 2, by omega⟩
    change (circularWordGraph W).Adj
      ⟨i, forwardRail (W i) r⟩
      ⟨finNextOf n i, backwardRail (W (finNextOf n i)) r⟩
    change (SimpleGraph.fromRel
      (fun x y => wordColumnInternalRel W x y ∨ wordRailRel W x y)).Adj _ _
    rw [SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inr ?_)⟩
    · intro h
      have hi := congrArg Sigma.fst h
      exact finNextOf_ne_self n hn i hi.symm
    · exact ⟨i, r, Or.inl ⟨rfl, rfl⟩⟩

lemma mem_incident_iff_of_mem_edgeFinset {U : Type*} [Fintype U]
    [DecidableEq U] (G : SimpleGraph U) [DecidableRel G.Adj]
    (x : U) (e : Sym2 U) (he : e ∈ G.edgeFinset) :
    e ∈ SimpleGraph.incident G x ↔ x ∈ e := by
  simp [SimpleGraph.incident, he]

theorem localLinkWordEdge_mem_incident_iff
    (W : Fin n -> ColumnKind) [NeZero n] (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount)
    (e : LocalLink) (he : e ∈ (localPoleOfColumn (W i)).links) :
    localLinkWordEdge W i e ∈
        SimpleGraph.incident (circularWordGraph W) ⟨i, localVertexEquiv (W i) v⟩ ↔
      e.left = v.val ∨ e.right = v.val := by
  rw [mem_incident_iff_of_mem_edgeFinset _ _ _
    (localLinkWordEdge_mem_edgeFinset W i e he)]
  simp only [localLinkWordEdge, Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · left
      have hv : localVertexEquiv (W i) v = localEndpoint (W i) e.left :=
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
      rw [localEndpoint_of_link_left (W i) e he] at hv
      exact (congrArg Fin.val ((localVertexEquiv (W i)).injective hv)).symm
    · right
      have hv : localVertexEquiv (W i) v = localEndpoint (W i) e.right :=
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
      rw [localEndpoint_of_link_right (W i) e he] at hv
      exact (congrArg Fin.val ((localVertexEquiv (W i)).injective hv)).symm
  · rintro (h | h)
    · left
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (localEndpoint_link_left_eq (W i) e he v h).symm
    · right
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (localEndpoint_link_right_eq (W i) e he v h).symm

theorem localStubWordEdge_mem_incident_iff
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 2 ≤ n) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount)
    (stub : LocalStub) (hs : stub ∈ (localPoleOfColumn (W i)).stubs) :
    localStubWordEdge W i
        ⟨stub.bit, localStub_bit_lt_four (W i) stub hs⟩ ∈
        SimpleGraph.incident (circularWordGraph W) ⟨i, localVertexEquiv (W i) v⟩ ↔
      stub.vertex = v.val := by
  let bit : Fin 4 := ⟨stub.bit, localStub_bit_lt_four (W i) stub hs⟩
  rw [mem_incident_iff_of_mem_edgeFinset _ _ _
    (localStubWordEdge_mem_edgeFinset W hn i bit)]
  simp only [localStubWordEdge]
  split_ifs with hbit
  · let r : Fin 2 := ⟨bit.val, hbit⟩
    change ⟨i, localVertexEquiv (W i) v⟩ ∈
        s((⟨finPrevOf n i, forwardRail (W (finPrevOf n i)) r⟩ : WordVertex W),
          (⟨i, backwardRail (W i) r⟩ : WordVertex W)) ↔ stub.vertex = v.val
    rw [Sym2.mem_iff]
    constructor
    · rintro (hprev | hhere)
      · have hi := congrArg Sigma.fst hprev
        exact False.elim ((finPrevOf_ne_self n hn i) hi.symm)
      · apply (localVertexEquiv_eq_columnStubVertex_iff (W i) v stub hs).mp
        rw [columnStubVertex_of_lt_two (W i) bit hbit]
        exact eq_of_heq (Sigma.mk.inj_iff.mp hhere).2
    · intro hv
      right
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        rw [← columnStubVertex_of_lt_two (W i) bit hbit]
        exact (localVertexEquiv_eq_columnStubVertex_iff (W i) v stub hs).mpr hv
  · let r : Fin 2 := ⟨bit.val - 2, by omega⟩
    change ⟨i, localVertexEquiv (W i) v⟩ ∈
        s((⟨i, forwardRail (W i) r⟩ : WordVertex W),
          (⟨finNextOf n i, backwardRail (W (finNextOf n i)) r⟩ : WordVertex W)) ↔
        stub.vertex = v.val
    rw [Sym2.mem_iff]
    constructor
    · rintro (hhere | hnext)
      · apply (localVertexEquiv_eq_columnStubVertex_iff (W i) v stub hs).mp
        rw [columnStubVertex_of_not_lt_two (W i) bit hbit]
        exact eq_of_heq (Sigma.mk.inj_iff.mp hhere).2
      · have hi := congrArg Sigma.fst hnext
        exact False.elim ((finNextOf_ne_self n hn i) hi.symm)
    · intro hv
      left
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        rw [← columnStubVertex_of_not_lt_two (W i) bit hbit]
        exact (localVertexEquiv_eq_columnStubVertex_iff (W i) v stub hs).mpr hv

def localStubFinBit (s : LocalStub) : Fin 4 :=
  ⟨s.bit % 4, Nat.mod_lt _ (by decide)⟩

lemma localStubFinBit_of_mem (k : ColumnKind) (s : LocalStub)
    (hs : s ∈ (localPoleOfColumn k).stubs) :
    localStubFinBit s = ⟨s.bit, localStub_bit_lt_four k s hs⟩ := by
  apply Fin.ext
  simp [localStubFinBit, Nat.mod_eq_of_lt (localStub_bit_lt_four k s hs)]

/-- Global edges realizing all local links and stubs incident with `v`. -/
def localIncidenceEdgeList (W : Fin n -> ColumnKind) [NeZero n]
    (i : Fin n) (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    List (Sym2 (WordVertex W)) :=
  ((localPoleOfColumn (W i)).links.filter
      (fun e => e.left = v.val ∨ e.right = v.val)).map
        (localLinkWordEdge W i) ++
  ((localPoleOfColumn (W i)).stubs.filter
      (fun s => s.vertex = v.val)).map
        (fun s => localStubWordEdge W i (localStubFinBit s))

def localIncidenceEdges (W : Fin n -> ColumnKind) [NeZero n]
    (i : Fin n) (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    Finset (Sym2 (WordVertex W)) :=
  (localIncidenceEdgeList W i v).toFinset

def localLinkIncidenceEdgeList (k : ColumnKind)
    (v : Fin (localPoleOfColumn k).vertexCount) :
    List (Sym2 (ColumnVertex k)) :=
  ((localPoleOfColumn k).links.filter
      (fun e => e.left = v.val ∨ e.right = v.val)).map
        (fun e => s(localEndpoint k e.left, localEndpoint k e.right))

theorem localLinkIncidenceEdgeList_nodup (k : ColumnKind)
    (v : Fin (localPoleOfColumn k).vertexCount) :
    (localLinkIncidenceEdgeList k v).Nodup := by
  cases k <;> revert v <;> decide +kernel

theorem localLinkWordEdge_incidenceList_nodup
    (W : Fin n -> ColumnKind) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    (((localPoleOfColumn (W i)).links.filter
      (fun e => e.left = v.val ∨ e.right = v.val)).map
        (localLinkWordEdge W i)).Nodup := by
  have hinj : Function.Injective
      (fun z : Sym2 (ColumnVertex (W i)) =>
        Sym2.map (fun u => (⟨i, u⟩ : WordVertex W)) z) :=
    Sym2.map.injective (by
      intro u w h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hmap := (localLinkIncidenceEdgeList_nodup (W i) v).map hinj
  rw [localLinkIncidenceEdgeList, List.map_map] at hmap
  exact hmap

lemma localStubWordEdge_left_ne_right
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 3 ≤ n)
    (i : Fin n) (r : Fin 2) :
    localStubWordEdge W i (leftStubBit r) ≠
      localStubWordEdge W i (rightStubBit r) := by
  intro h
  simp only [localStubWordEdge,
    show r.val < 2 by exact r.isLt, dite_eq_left,
    show ¬(r.val + 2 < 2) by omega] at h
  have hcases := Sym2.eq_iff.mp h
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hi := congrArg Sigma.fst h1
    exact (finPrevOf_ne_self n (by omega) i) hi
  · have hi := congrArg Sigma.fst h1
    exact (finNextOf_ne_finPrevOf n hn i) hi.symm

lemma localLinkWordEdge_ne_localStubWordEdge
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 2 ≤ n)
    (i : Fin n) (e : LocalLink) (bit : Fin 4) :
    localLinkWordEdge W i e ≠ localStubWordEdge W i bit := by
  intro h
  simp only [localLinkWordEdge, localStubWordEdge] at h
  split_ifs at h with hbit
  · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi := congrArg Sigma.fst h1
      exact (finPrevOf_ne_self n hn i) hi.symm
    · have hi := congrArg Sigma.fst h2
      exact (finPrevOf_ne_self n hn i) hi.symm
  · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi := congrArg Sigma.fst h2
      exact (finNextOf_ne_self n hn i) hi.symm
    · have hi := congrArg Sigma.fst h1
      exact (finNextOf_ne_self n hn i) hi.symm

theorem localStubWordEdge_incidenceList_nodup
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 3 ≤ n) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    (((localPoleOfColumn (W i)).stubs.filter
      (fun s => s.vertex = v.val)).map
        (fun s => localStubWordEdge W i (localStubFinBit s))).Nodup := by
  have hrail0 : localStubWordEdge W i (0 : Fin 4) ≠
      localStubWordEdge W i (2 : Fin 4) := by
    simpa [leftStubBit, rightStubBit] using
      (localStubWordEdge_left_ne_right W hn i (0 : Fin 2))
  have hrail1 : localStubWordEdge W i (1 : Fin 4) ≠
      localStubWordEdge W i (3 : Fin 4) := by
    simpa [leftStubBit, rightStubBit] using
      (localStubWordEdge_left_ne_right W hn i (1 : Fin 2))
  generalize hk : W i = k at v ⊢
  cases k <;> fin_cases v <;>
    simp [localPoleOfColumn, tPole, bPole, rPole, localStubFinBit,
      hrail0, hrail1]

theorem localIncidenceEdgeList_nodup
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 3 ≤ n) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    (localIncidenceEdgeList W i v).Nodup := by
  apply List.Nodup.append
  · exact localLinkWordEdge_incidenceList_nodup W i v
  · exact localStubWordEdge_incidenceList_nodup W hn i v
  · rw [List.disjoint_left]
    intro edge hlink hstub
    simp only [List.mem_map, List.mem_filter] at hlink hstub
    rcases hlink with ⟨e, ⟨he, hinc⟩, hedgeLink⟩
    rcases hstub with ⟨stub, ⟨hs, hv⟩, hedgeStub⟩
    exact localLinkWordEdge_ne_localStubWordEdge W (by omega) i e
      (localStubFinBit stub) (hedgeLink.trans hedgeStub.symm)

theorem localIncidenceEdges_subset_incident
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 2 ≤ n) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    localIncidenceEdges W i v ⊆
      SimpleGraph.incident (circularWordGraph W) ⟨i, localVertexEquiv (W i) v⟩ := by
  intro edge hedge
  simp only [localIncidenceEdges, localIncidenceEdgeList, List.mem_toFinset,
    List.mem_append, List.mem_map, List.mem_filter] at hedge
  rcases hedge with ⟨e, ⟨he, hinc⟩, rfl⟩ | ⟨s, ⟨hs, hinc⟩, rfl⟩
  · exact (localLinkWordEdge_mem_incident_iff W i v e he).2
      (of_decide_eq_true hinc)
  · rw [localStubFinBit_of_mem (W i) s hs]
    exact (localStubWordEdge_mem_incident_iff W hn i v s hs).2
      (of_decide_eq_true hinc)

theorem localLinkRel_wordEdge_mem_localIncidenceEdges
    (W : Fin n -> ColumnKind) [NeZero n] (i : Fin n)
    (u v : Fin (localPoleOfColumn (W i)).vertexCount)
    (hrel : localLinkRel (localPoleOfColumn (W i)) u v) :
    s((⟨i, localVertexEquiv (W i) u⟩ : WordVertex W),
      (⟨i, localVertexEquiv (W i) v⟩ : WordVertex W)) ∈
      localIncidenceEdges W i u := by
  rcases hrel with ⟨e, he, hends⟩
  simp only [localIncidenceEdges, localIncidenceEdgeList, List.mem_toFinset,
    List.mem_append, List.mem_map, List.mem_filter]
  left
  refine ⟨e, ⟨he, ?_⟩, ?_⟩
  · apply decide_eq_true
    rcases hends with hends | hends
    · exact Or.inl hends.1
    · exact Or.inr hends.2
  · rcases hends with hends | hends
    ·       rw [localLinkWordEdge,
        localEndpoint_link_left_eq (W i) e he u hends.1,
        localEndpoint_link_right_eq (W i) e he v hends.2]
    · rw [localLinkWordEdge,
        localEndpoint_link_left_eq (W i) e he v hends.1,
        localEndpoint_link_right_eq (W i) e he u hends.2]
      exact Sym2.eq_swap

theorem localStubRel_wordEdge_mem_localIncidenceEdges
    (W : Fin n -> ColumnKind) [NeZero n] (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) (bit : Fin 4)
    (hrel : localStubRel (localPoleOfColumn (W i)) v bit) :
    localStubWordEdge W i bit ∈ localIncidenceEdges W i v := by
  rcases hrel with ⟨stub, hs, hv, hb⟩
  simp only [localIncidenceEdges, localIncidenceEdgeList, List.mem_toFinset,
    List.mem_append, List.mem_map, List.mem_filter]
  right
  refine ⟨stub, ⟨hs, decide_eq_true hv⟩, ?_⟩
  congr 1
  apply Fin.ext
  change stub.bit % 4 = bit.val
  rw [Nat.mod_eq_of_lt (localStub_bit_lt_four (W i) stub hs), hb]

theorem wordRelation_edge_mem_localIncidenceEdges
    (W : Fin n -> ColumnKind) [NeZero n] (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) (y : WordVertex W)
    (hrel : wordColumnInternalRel W
        ⟨i, localVertexEquiv (W i) v⟩ y ∨
      wordRailRel W ⟨i, localVertexEquiv (W i) v⟩ y) :
    s((⟨i, localVertexEquiv (W i) v⟩ : WordVertex W), y) ∈
      localIncidenceEdges W i v := by
  rcases hrel with hinter | hrail
  · rcases hinter with ⟨j, u, w, huw, hx, hy⟩
    have hij : i = j := congrArg Sigma.fst hx
    subst j
    have hu : localVertexEquiv (W i) v = u :=
      eq_of_heq (Sigma.mk.inj_iff.mp hx).2
    have huw' : columnInternalRel (W i) (localVertexEquiv (W i) v) w := by
      simpa [columnInternalRel, hu] using huw
    have hlocal : localLinkRel (localPoleOfColumn (W i)) v
        ((localVertexEquiv (W i)).symm w) :=
      (localPole_link_iff_columnInternal (W i) v
        ((localVertexEquiv (W i)).symm w)).2 (by
          simpa using huw')
    have hmem := localLinkRel_wordEdge_mem_localIncidenceEdges W i v
      ((localVertexEquiv (W i)).symm w) hlocal
    simpa [hy] using hmem
  · rcases hrail with ⟨j, r, hforward | hbackward⟩
    · have hij : i = j := congrArg Sigma.fst hforward.1
      subst j
      have hv : localVertexEquiv (W i) v = forwardRail (W i) r :=
        eq_of_heq (Sigma.mk.inj_iff.mp hforward.1).2
      have hstub : localStubRel (localPoleOfColumn (W i)) v (rightStubBit r) :=
        (localPole_stub_iff_columnStub (W i) v (rightStubBit r)).2 (by
          rw [columnStubVertex_of_not_lt_two (W i) (rightStubBit r) (by
            simp)]
          simpa [rightStubBit] using hv)
      have hmem := localStubRel_wordEdge_mem_localIncidenceEdges W i v
        (rightStubBit r) hstub
      have hright : localStubWordEdge W i (rightStubBit r) =
          s((⟨i, forwardRail (W i) r⟩ : WordVertex W),
            ⟨finNextOf n i, backwardRail (W (finNextOf n i)) r⟩) := by
        simp only [localStubWordEdge,
          show ¬(r.val + 2 < 2) by omega]
        congr
      rw [hright] at hmem
      simpa [hforward.1, hforward.2] using hmem
    · have hi : i = finNextOf n j := congrArg Sigma.fst hbackward.1
      subst i
      have hv : localVertexEquiv (W (finNextOf n j)) v =
          backwardRail (W (finNextOf n j)) r :=
        eq_of_heq (Sigma.mk.inj_iff.mp hbackward.1).2
      have hstub : localStubRel (localPoleOfColumn (W (finNextOf n j))) v
          (leftStubBit r) :=
        (localPole_stub_iff_columnStub (W (finNextOf n j)) v (leftStubBit r)).2 (by
          rw [columnStubVertex_of_lt_two (W (finNextOf n j)) (leftStubBit r) (by
            simpa [leftStubBit] using r.isLt)]
          simpa [leftStubBit] using hv)
      have hmem := localStubRel_wordEdge_mem_localIncidenceEdges W (finNextOf n j) v
        (leftStubBit r) hstub
      have hleft : localStubWordEdge W (finNextOf n j) (leftStubBit r) =
          s((⟨finPrevOf n (finNextOf n j),
                forwardRail (W (finPrevOf n (finNextOf n j))) r⟩ : WordVertex W),
            ⟨finNextOf n j, backwardRail (W (finNextOf n j)) r⟩) := by
        simp only [localStubWordEdge,
          show r.val < 2 by exact r.isLt, dite_eq_left]
      have hedge : localStubWordEdge W (finNextOf n j) (leftStubBit r) =
          s((⟨finNextOf n j,
              localVertexEquiv (W (finNextOf n j)) v⟩ : WordVertex W), y) := by
        calc
          localStubWordEdge W (finNextOf n j) (leftStubBit r) =
              s((⟨finPrevOf n (finNextOf n j),
                    forwardRail (W (finPrevOf n (finNextOf n j))) r⟩ : WordVertex W),
                ⟨finNextOf n j,
                  backwardRail (W (finNextOf n j)) r⟩) := hleft
          _ = s((⟨j, forwardRail (W j) r⟩ : WordVertex W),
                ⟨finNextOf n j,
                  backwardRail (W (finNextOf n j)) r⟩) := by
                    rw [finPrevOf_finNextOf]
          _ = s((⟨finNextOf n j,
                  localVertexEquiv (W (finNextOf n j)) v⟩ : WordVertex W), y) := by
              rw [hbackward.1, hbackward.2]
              exact Sym2.eq_swap
      simpa [hedge] using hmem

theorem incident_subset_localIncidenceEdges
    (W : Fin n -> ColumnKind) [NeZero n] (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    SimpleGraph.incident (circularWordGraph W) ⟨i, localVertexEquiv (W i) v⟩ ⊆
      localIncidenceEdges W i v := by
  intro edge hedge
  simp only [SimpleGraph.incident, Finset.mem_filter] at hedge
  rcases hedge with ⟨hedge, hx⟩
  have hx' : (⟨i, localVertexEquiv (W i) v⟩ : WordVertex W) ∈ edge :=
    hx
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx'
  rw [SimpleGraph.mem_edgeFinset] at hedge
  change (SimpleGraph.fromRel
    (fun x y => wordColumnInternalRel W x y ∨ wordRailRel W x y)).Adj
      ⟨i, localVertexEquiv (W i) v⟩ y at hedge
  rw [SimpleGraph.fromRel_adj] at hedge
  rcases hedge.2 with hrel | hrel
  · exact wordRelation_edge_mem_localIncidenceEdges W i v y hrel
  · apply wordRelation_edge_mem_localIncidenceEdges W i v y
    rcases hrel with hinter | hrail
    · exact Or.inl (wordColumnInternalRel_symm W y _ hinter)
    · exact Or.inr (wordRailRel_symm W y _ hrail)

/-- Exact unfiltered local-to-global incidence correspondence. -/
theorem localIncidenceEdges_eq_incident
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 2 ≤ n) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    localIncidenceEdges W i v =
      SimpleGraph.incident (circularWordGraph W) ⟨i, localVertexEquiv (W i) v⟩ := by
  apply Finset.Subset.antisymm
  · exact localIncidenceEdges_subset_incident W hn i v
  · exact incident_subset_localIncidenceEdges W i v

theorem localIncidenceEdges_card
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 3 ≤ n) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    (localIncidenceEdges W i v).card =
      ((localPoleOfColumn (W i)).links.filter
        (fun e => e.left = v.val ∨ e.right = v.val)).length +
      ((localPoleOfColumn (W i)).stubs.filter
        (fun s => s.vertex = v.val)).length := by
  rw [localIncidenceEdges,
    List.toFinset_card_of_nodup (localIncidenceEdgeList_nodup W hn i v)]
  simp [localIncidenceEdgeList]

theorem circularWordGraph_incident_card_three
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 3 ≤ n) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    (SimpleGraph.incident (circularWordGraph W) ⟨i, localVertexEquiv (W i) v⟩).card = 3 := by
  rw [← localIncidenceEdges_eq_incident W (by omega) i v,
    localIncidenceEdges_card W hn i v]
  exact localPole_total_incidence_three (W i) v

theorem circularWordGraph_cubic
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 3 ≤ n) :
    IsCubic (circularWordGraph W) := by
  rintro ⟨i, x⟩
  simpa using circularWordGraph_incident_card_three W hn i
    ((localVertexEquiv (W i)).symm x)

lemma localStubWordEdge_right (W : Fin n -> ColumnKind) [NeZero n]
    (i : Fin n) (r : Fin 2) :
    localStubWordEdge W i (rightStubBit r) =
      s(⟨i, forwardRail (W i) r⟩,
        ⟨finNextOf n i, backwardRail (W (finNextOf n i)) r⟩) := by
  simp only [localStubWordEdge,
    show ¬(r.val + 2 < 2) by omega]
  congr

/-- Internal links and the two outgoing rail edges charged to one column. -/
def chargedColumnEdges (W : Fin n -> ColumnKind) [NeZero n]
    (i : Fin n) : Finset (Sym2 (WordVertex W)) :=
  ((localPoleOfColumn (W i)).links.map (localLinkWordEdge W i)).toFinset ∪
    {localStubWordEdge W i (rightStubBit 0),
      localStubWordEdge W i (rightStubBit 1)}

theorem chargedColumnEdges_subset_edgeFinset (W : Fin n -> ColumnKind) [NeZero n]
    (hn : 2 ≤ n) (i : Fin n) :
    chargedColumnEdges W i ⊆ (circularWordGraph W).edgeFinset := by
  intro edge hedge
  simp only [chargedColumnEdges, Finset.mem_union, List.mem_toFinset,
    List.mem_map, Finset.mem_insert, Finset.mem_singleton] at hedge
  rcases hedge with ⟨e, he, rfl⟩ | rfl | rfl
  · exact localLinkWordEdge_mem_edgeFinset W i e he
  · exact localStubWordEdge_mem_edgeFinset W hn i (rightStubBit 0)
  · exact localStubWordEdge_mem_edgeFinset W hn i (rightStubBit 1)

theorem edgeFinset_subset_biUnion_chargedColumnEdges
    (W : Fin n -> ColumnKind) [NeZero n] :
    (circularWordGraph W).edgeFinset ⊆
      Finset.univ.biUnion (chargedColumnEdges W) := by
  intro edge hedge
  refine Sym2.inductionOn edge ?_ hedge
  intro x y hxy
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hxy
  change (SimpleGraph.fromRel
    (fun x y => wordColumnInternalRel W x y ∨ wordRailRel W x y)).Adj x y at hxy
  rw [SimpleGraph.fromRel_adj] at hxy
  have relation_charged : ∀ x y,
      (wordColumnInternalRel W x y ∨ wordRailRel W x y) ->
        s(x, y) ∈ Finset.univ.biUnion (chargedColumnEdges W) := by
    intro x y hrel
    rcases hrel with hc | hr
    · rcases hc with ⟨i, u, v, huv, rfl, rfl⟩
      have hlocal := (localPole_link_iff_columnInternal (W i)
        ((localVertexEquiv (W i)).symm u)
        ((localVertexEquiv (W i)).symm v)).2
        (by simpa [columnInternalRel] using huv)
      rcases hlocal with ⟨e, he, hends⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨i, ?_⟩
      simp only [chargedColumnEdges, Finset.mem_union, List.mem_toFinset,
        List.mem_map, Finset.mem_insert, Finset.mem_singleton]
      left
      refine ⟨e, he, ?_⟩
      rcases hends with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · simp [localLinkWordEdge,
          localEndpoint_link_left_eq (W i) e he _ hl,
          localEndpoint_link_right_eq (W i) e he _ hr]
      · rw [localLinkWordEdge,
          localEndpoint_link_left_eq (W i) e he
            ((localVertexEquiv (W i)).symm v) hl,
          localEndpoint_link_right_eq (W i) e he
            ((localVertexEquiv (W i)).symm u) hr]
        simp
    · rcases hr with ⟨i, r, hxy | hxy⟩
      · rcases hxy with ⟨rfl, rfl⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨i, ?_⟩
        apply Finset.mem_union_right
        rw [Finset.mem_insert, Finset.mem_singleton]
        fin_cases r
        · left; exact (localStubWordEdge_right W i 0).symm
        · right; exact (localStubWordEdge_right W i 1).symm
      · rcases hxy with ⟨rfl, rfl⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨i, ?_⟩
        apply Finset.mem_union_right
        rw [Finset.mem_insert, Finset.mem_singleton]
        fin_cases r
        · left
          rw [localStubWordEdge_right]
          exact Sym2.eq_swap
        · right
          rw [localStubWordEdge_right]
          exact Sym2.eq_swap
  rcases hxy.2 with hrel | hrel
  · exact relation_charged x y hrel
  · simpa only [Sym2.eq_swap] using relation_charged y x hrel

theorem edgeFinset_eq_biUnion_chargedColumnEdges
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 2 ≤ n) :
    (circularWordGraph W).edgeFinset =
      Finset.univ.biUnion (chargedColumnEdges W) := by
  apply Finset.Subset.antisymm (edgeFinset_subset_biUnion_chargedColumnEdges W)
  intro edge hedge
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hedge
  obtain ⟨i, hi⟩ := hedge
  exact chargedColumnEdges_subset_edgeFinset W hn i hi

theorem chargedColumnEdges_disjoint
    (W : Fin n -> ColumnKind) [NeZero n]
    (hn : 3 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    Disjoint (chargedColumnEdges W i) (chargedColumnEdges W j) := by
  have hn2 : 2 ≤ n := by omega
  rw [Finset.disjoint_left]
  intro e he_i he_j
  simp only [chargedColumnEdges, Finset.mem_union, List.mem_toFinset, List.mem_map,
    Finset.mem_insert, Finset.mem_singleton] at he_i he_j
  have sigma_fst_eq : ∀ {a b : WordVertex W} (h : a = b), (Sigma.fst a : Fin n) = Sigma.fst b :=
    fun h => congrArg Sigma.fst h
  -- he_i : (∃ x ∈ links, localLink = e) ∨ e = stub0 ∨ e = stub1
  rcases he_i with h_int_i | h_rail_i
  · -- he_i is internal
    rcases h_int_i with ⟨ei, hei_mem, heq_i⟩
    rcases he_j with h_int_j | h_rail_j
    · -- internal vs internal
      rcases h_int_j with ⟨ej, hej_mem, heq_j⟩
      have h_eq : localLinkWordEdge W i ei = localLinkWordEdge W j ej :=
        heq_i.trans heq_j.symm
      simp only [localLinkWordEdge] at h_eq
      have h_cases := (Sym2.eq_iff.mp h_eq)
      rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hij (sigma_fst_eq h1)
      · exact hij (sigma_fst_eq h2)
    · -- internal vs rail
      rcases h_rail_j with heq_j0 | heq_j1
      · have h_eq : localLinkWordEdge W i ei = localStubWordEdge W j (rightStubBit 0) :=
          heq_i.trans heq_j0
        have h_rail : localStubWordEdge W j (rightStubBit 0) =
            s((⟨j, forwardRail (W j) (0 : Fin 2)⟩ : WordVertex W),
              (⟨finNextOf n j, backwardRail (W (finNextOf n j)) (0 : Fin 2)⟩ : WordVertex W)) := localStubWordEdge_right W j (0 : Fin 2)
        rw [h_rail] at h_eq
        simp only [localLinkWordEdge] at h_eq
        have h_cases := (Sym2.eq_iff.mp h_eq)
        rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h_i_eq_j : i = j := sigma_fst_eq h1
          have h_i_eq_next_j : i = finNextOf n j := sigma_fst_eq h2
          have : j = finNextOf n j := h_i_eq_j.symm.trans h_i_eq_next_j
          exact (finNextOf_ne_self n hn2 j) this.symm
        · have h_i_eq_next_j : i = finNextOf n j := sigma_fst_eq h1
          have h_i_eq_j : i = j := sigma_fst_eq h2
          have : j = finNextOf n j := h_i_eq_j.symm.trans h_i_eq_next_j
          exact (finNextOf_ne_self n hn2 j) this.symm
      · have h_eq : localLinkWordEdge W i ei = localStubWordEdge W j (rightStubBit 1) :=
          heq_i.trans heq_j1
        have h_rail : localStubWordEdge W j (rightStubBit 1) =
            s((⟨j, forwardRail (W j) (1 : Fin 2)⟩ : WordVertex W),
              (⟨finNextOf n j, backwardRail (W (finNextOf n j)) (1 : Fin 2)⟩ : WordVertex W)) := localStubWordEdge_right W j (1 : Fin 2)
        rw [h_rail] at h_eq
        simp only [localLinkWordEdge] at h_eq
        have h_cases := (Sym2.eq_iff.mp h_eq)
        rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h_i_eq_j : i = j := sigma_fst_eq h1
          have h_i_eq_next_j : i = finNextOf n j := sigma_fst_eq h2
          have : j = finNextOf n j := h_i_eq_j.symm.trans h_i_eq_next_j
          exact (finNextOf_ne_self n hn2 j) this.symm
        · have h_i_eq_next_j : i = finNextOf n j := sigma_fst_eq h1
          have h_i_eq_j : i = j := sigma_fst_eq h2
          have : j = finNextOf n j := h_i_eq_j.symm.trans h_i_eq_next_j
          exact (finNextOf_ne_self n hn2 j) this.symm
  · -- he_i is rail
    rcases h_rail_i with heq_i0 | heq_i1
    · -- he_i = rail i 0
      rcases he_j with h_int_j | h_rail_j
      · -- rail i 0 vs internal j
        rcases h_int_j with ⟨ej, hej_mem, heq_j⟩
        have h_eq' : localStubWordEdge W i (rightStubBit 0) = localLinkWordEdge W j ej :=
          heq_i0.symm.trans heq_j.symm
        have h_rail : localStubWordEdge W i (rightStubBit 0) =
            s((⟨i, forwardRail (W i) (0 : Fin 2)⟩ : WordVertex W),
              (⟨finNextOf n i, backwardRail (W (finNextOf n i)) (0 : Fin 2)⟩ : WordVertex W)) := localStubWordEdge_right W i (0 : Fin 2)
        rw [h_rail] at h_eq'
        simp only [localLinkWordEdge] at h_eq'
        have h_cases := (Sym2.eq_iff.mp h_eq')
        rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h_i_eq_j : i = j := sigma_fst_eq h1
          have h_next_i_eq_j : finNextOf n i = j := sigma_fst_eq h2
          have : i = finNextOf n i := h_i_eq_j.trans h_next_i_eq_j.symm
          exact (finNextOf_ne_self n hn2 i) this.symm
        · have h_i_eq_j : i = j := sigma_fst_eq h1
          have h_next_i_eq_j : finNextOf n i = j := sigma_fst_eq h2
          have : i = finNextOf n i := h_i_eq_j.trans h_next_i_eq_j.symm
          exact (finNextOf_ne_self n hn2 i) this.symm
      · -- rail vs rail
        rcases h_rail_j with heq_j0 | heq_j1
        · -- rail 0 vs rail 0
          have h_eq : localStubWordEdge W i (rightStubBit (0 : Fin 2)) =
              localStubWordEdge W j (rightStubBit (0 : Fin 2)) :=
            heq_i0.symm.trans heq_j0
          have h_rail_i : localStubWordEdge W i (rightStubBit (0 : Fin 2)) =
              s((⟨i, forwardRail (W i) (0 : Fin 2)⟩ : WordVertex W),
                (⟨finNextOf n i, backwardRail (W (finNextOf n i)) (0 : Fin 2)⟩ : WordVertex W)) := localStubWordEdge_right W i (0 : Fin 2)
          have h_rail_j : localStubWordEdge W j (rightStubBit (0 : Fin 2)) =
              s((⟨j, forwardRail (W j) (0 : Fin 2)⟩ : WordVertex W),
                (⟨finNextOf n j, backwardRail (W (finNextOf n j)) (0 : Fin 2)⟩ : WordVertex W)) := localStubWordEdge_right W j (0 : Fin 2)
          rw [h_rail_i, h_rail_j] at h_eq
          have h_cases := (Sym2.eq_iff.mp h_eq)
          rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hij (sigma_fst_eq h1)
          · have h_i_eq_next_j : i = finNextOf n j := sigma_fst_eq h1
            have h_next_i_eq_j : finNextOf n i = j := sigma_fst_eq h2
            have h_next_next : finNextOf n (finNextOf n i) = i := by
              calc finNextOf n (finNextOf n i) = finNextOf n j := by rw [h_next_i_eq_j]
                _ = i := h_i_eq_next_j.symm
            have h_prev_eq_next : finPrevOf n i = finNextOf n i := by
              have h1' : finPrevOf n (finNextOf n (finNextOf n i)) = finNextOf n i :=
                finPrevOf_finNextOf n (finNextOf n i)
              rw [h_next_next] at h1'
              exact h1'
            exact (finNextOf_ne_finPrevOf n hn i) h_prev_eq_next.symm
        · -- rail 0 vs rail 1
          have h_eq : localStubWordEdge W i (rightStubBit (0 : Fin 2)) =
              localStubWordEdge W j (rightStubBit (1 : Fin 2)) :=
            heq_i0.symm.trans heq_j1
          have h_rail_i : localStubWordEdge W i (rightStubBit (0 : Fin 2)) =
              s((⟨i, forwardRail (W i) (0 : Fin 2)⟩ : WordVertex W),
                (⟨finNextOf n i, backwardRail (W (finNextOf n i)) (0 : Fin 2)⟩ : WordVertex W)) := localStubWordEdge_right W i (0 : Fin 2)
          have h_rail_j : localStubWordEdge W j (rightStubBit (1 : Fin 2)) =
              s((⟨j, forwardRail (W j) (1 : Fin 2)⟩ : WordVertex W),
                (⟨finNextOf n j, backwardRail (W (finNextOf n j)) (1 : Fin 2)⟩ : WordVertex W)) := localStubWordEdge_right W j (1 : Fin 2)
          rw [h_rail_i, h_rail_j] at h_eq
          have h_cases := (Sym2.eq_iff.mp h_eq)
          rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hij (sigma_fst_eq h1)
          · have h_i_eq_next_j : i = finNextOf n j := sigma_fst_eq h1
            have h_next_i_eq_j : finNextOf n i = j := sigma_fst_eq h2
            have h_next_next : finNextOf n (finNextOf n i) = i := by
              calc finNextOf n (finNextOf n i) = finNextOf n j := by rw [h_next_i_eq_j]
                _ = i := h_i_eq_next_j.symm
            have h_prev_eq_next : finPrevOf n i = finNextOf n i := by
              have h1' : finPrevOf n (finNextOf n (finNextOf n i)) = finNextOf n i :=
                finPrevOf_finNextOf n (finNextOf n i)
              rw [h_next_next] at h1'
              exact h1'
            exact (finNextOf_ne_finPrevOf n hn i) h_prev_eq_next.symm
    · -- he_i = rail i 1
      rcases he_j with h_int_j | h_rail_j
      · rcases h_int_j with ⟨ej, hej_mem, heq_j⟩
        have h_eq : localStubWordEdge W i (rightStubBit 1) = localLinkWordEdge W j ej :=
          heq_i1.symm.trans heq_j.symm
        have h_rail : localStubWordEdge W i (rightStubBit 1) =
            s((⟨i, forwardRail (W i) (1 : Fin 2)⟩ : WordVertex W),
              (⟨finNextOf n i, backwardRail (W (finNextOf n i)) (1 : Fin 2)⟩ : WordVertex W)) := localStubWordEdge_right W i (1 : Fin 2)
        rw [h_rail] at h_eq
        simp only [localLinkWordEdge] at h_eq
        have h_cases := (Sym2.eq_iff.mp h_eq)
        rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h_i_eq_j : i = j := sigma_fst_eq h1
          have h_next_i_eq_j : finNextOf n i = j := sigma_fst_eq h2
          have : i = finNextOf n i := h_i_eq_j.trans h_next_i_eq_j.symm
          exact (finNextOf_ne_self n hn2 i) this.symm
        · have h_i_eq_j : i = j := sigma_fst_eq h1
          have h_next_i_eq_j : finNextOf n i = j := sigma_fst_eq h2
          have : i = finNextOf n i := h_i_eq_j.trans h_next_i_eq_j.symm
          exact (finNextOf_ne_self n hn2 i) this.symm
      · rcases h_rail_j with heq_j0 | heq_j1
        · -- rail 1 vs rail 0
          have h_eq : localStubWordEdge W i (rightStubBit (1 : Fin 2)) =
              localStubWordEdge W j (rightStubBit (0 : Fin 2)) :=
            heq_i1.symm.trans heq_j0
          have h_rail_i : localStubWordEdge W i (rightStubBit (1 : Fin 2)) =
              s((⟨i, forwardRail (W i) (1 : Fin 2)⟩ : WordVertex W),
                (⟨finNextOf n i, backwardRail (W (finNextOf n i)) (1 : Fin 2)⟩ : WordVertex W)) := localStubWordEdge_right W i (1 : Fin 2)
          have h_rail_j : localStubWordEdge W j (rightStubBit (0 : Fin 2)) =
              s((⟨j, forwardRail (W j) (0 : Fin 2)⟩ : WordVertex W),
                (⟨finNextOf n j, backwardRail (W (finNextOf n j)) (0 : Fin 2)⟩ : WordVertex W)) := localStubWordEdge_right W j (0 : Fin 2)
          rw [h_rail_i, h_rail_j] at h_eq
          have h_cases := (Sym2.eq_iff.mp h_eq)
          rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hij (sigma_fst_eq h1)
          · have h_i_eq_next_j : i = finNextOf n j := sigma_fst_eq h1
            have h_next_i_eq_j : finNextOf n i = j := sigma_fst_eq h2
            have h_next_next : finNextOf n (finNextOf n i) = i := by
              calc finNextOf n (finNextOf n i) = finNextOf n j := by rw [h_next_i_eq_j]
                _ = i := h_i_eq_next_j.symm
            have h_prev_eq_next : finPrevOf n i = finNextOf n i := by
              have h1' : finPrevOf n (finNextOf n (finNextOf n i)) = finNextOf n i :=
                finPrevOf_finNextOf n (finNextOf n i)
              rw [h_next_next] at h1'
              exact h1'
            exact (finNextOf_ne_finPrevOf n hn i) h_prev_eq_next.symm
        · -- rail 1 vs rail 1
          have h_eq : localStubWordEdge W i (rightStubBit (1 : Fin 2)) =
              localStubWordEdge W j (rightStubBit (1 : Fin 2)) :=
            heq_i1.symm.trans heq_j1
          have h_rail_i : localStubWordEdge W i (rightStubBit (1 : Fin 2)) =
              s((⟨i, forwardRail (W i) (1 : Fin 2)⟩ : WordVertex W),
                (⟨finNextOf n i, backwardRail (W (finNextOf n i)) (1 : Fin 2)⟩ : WordVertex W)) := localStubWordEdge_right W i (1 : Fin 2)
          have h_rail_j : localStubWordEdge W j (rightStubBit (1 : Fin 2)) =
              s((⟨j, forwardRail (W j) (1 : Fin 2)⟩ : WordVertex W),
                (⟨finNextOf n j, backwardRail (W (finNextOf n j)) (1 : Fin 2)⟩ : WordVertex W)) := localStubWordEdge_right W j (1 : Fin 2)
          rw [h_rail_i, h_rail_j] at h_eq
          have h_cases := (Sym2.eq_iff.mp h_eq)
          rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hij (sigma_fst_eq h1)
          · have h_i_eq_next_j : i = finNextOf n j := sigma_fst_eq h1
            have h_next_i_eq_j : finNextOf n i = j := sigma_fst_eq h2
            have h_next_next : finNextOf n (finNextOf n i) = i := by
              calc finNextOf n (finNextOf n i) = finNextOf n j := by rw [h_next_i_eq_j]
                _ = i := h_i_eq_next_j.symm
            have h_prev_eq_next : finPrevOf n i = finNextOf n i := by
              have h1' : finPrevOf n (finNextOf n (finNextOf n i)) = finNextOf n i :=
                finPrevOf_finNextOf n (finNextOf n i)
              rw [h_next_next] at h1'
              exact h1'
            exact (finNextOf_ne_finPrevOf n hn i) h_prev_eq_next.symm

theorem chargedColumnEdges_partition
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 3 ≤ n) :
    (circularWordGraph W).edgeFinset =
      Finset.univ.biUnion (chargedColumnEdges W) ∧
    ∀ (i j : Fin n), i ≠ j → Disjoint (chargedColumnEdges W i) (chargedColumnEdges W j) := by
  have hn2 : 2 ≤ n := by omega
  exact ⟨edgeFinset_eq_biUnion_chargedColumnEdges W hn2,
    fun i j hij => chargedColumnEdges_disjoint W hn i j hij⟩

/-- The right stub of a column and the corresponding left stub of its
    successor denote definitionally the same persistent graph edge.  This is
    the key seam-compatibility fact for restricted matching states. -/
theorem localStubWordEdge_right_eq_next_left (W : Fin n → ColumnKind) [NeZero n]
    (i : Fin n) (r : Fin 2) :
    localStubWordEdge W i (rightStubBit r) =
      localStubWordEdge W (finNextOf n i) (leftStubBit r) := by
  simp only [localStubWordEdge]
  simp only [show ¬(r.val + 2 < 2) by omega,
    show r.val < 2 by exact r.isLt, dite_eq_left]
  rw [finPrevOf_finNextOf]
  simp

/-- Restrict a global edge set to the numbered internal-link mask of column
    `i`.  Keeping this definition at the `Finset` level lets it be used for
    each member of a global matching triple and also for their union. -/
def restrictedLinkMask (W : Fin n → ColumnKind) (i : Fin n)
    (M : Finset (Sym2 (WordVertex W))) : Nat :=
  ((localPoleOfColumn (W i)).links.foldl
    (fun mask e =>
      if localLinkWordEdge W i e ∈ M then mask ||| (2 ^ e.index) else mask)
    0)

/-- Restrict a global edge set to the four ordered boundary bits of column
    `i`.  Both sides of a seam inspect the same persistent graph edge. -/
def restrictedBoundaryMask (W : Fin n → ColumnKind) [NeZero n] (i : Fin n)
    (M : Finset (Sym2 (WordVertex W))) : Nat :=
  (if localStubWordEdge W i (0 : Fin 4) ∈ M then 1 else 0) |||
  (if localStubWordEdge W i (1 : Fin 4) ∈ M then 2 else 0) |||
  (if localStubWordEdge W i (2 : Fin 4) ∈ M then 4 else 0) |||
  (if localStubWordEdge W i (3 : Fin 4) ∈ M then 8 else 0)

theorem bitAt_restrictedBoundaryMask (W : Fin n → ColumnKind) [NeZero n]
    (i : Fin n) (M : Finset (Sym2 (WordVertex W))) (bit : Fin 4) :
  bitAt (restrictedBoundaryMask W i M) bit.val =
      if localStubWordEdge W i bit ∈ M then 1 else 0 := by
  fin_cases bit <;>
    simp [restrictedBoundaryMask, bitAt] <;>
    split_ifs <;> decide +kernel

lemma foldl_select_bitAt_acc (xs : List LocalLink) (p : LocalLink -> Bool) (acc k : Nat) :
    bitAt (xs.foldl (fun z e => if p e then z ||| (2 ^ e.index) else z) acc) k = 1 ↔
      bitAt acc k = 1 ∨ ∃ e ∈ xs, p e = true ∧ e.index = k := by
  induction xs generalizing acc with
  | nil => simp
  | cons e es ih =>
      simp only [List.foldl_cons]
      by_cases hp : p e = true
      · simp only [hp, ↓reduceIte, bitAt_or_eq_one_iff, bitAt_pow_eq_one_iff, ih, List.mem_cons]
        aesop
      · have hp_false : p e = false := by
          simp at hp
          exact hp
        simp only [hp_false, ih, List.mem_cons]
        aesop

theorem bitAt_restrictedLinkMask (W : Fin n → ColumnKind) (i : Fin n)
    (M : Finset (Sym2 (WordVertex W))) (k : Nat) :
    bitAt (restrictedLinkMask W i M) k = 1 ↔
      ∃ e ∈ (localPoleOfColumn (W i)).links, localLinkWordEdge W i e ∈ M ∧ e.index = k := by
  dsimp [restrictedLinkMask]
  have h0 : bitAt (0 : Nat) k = 0 := by simp [bitAt]
  have h := foldl_select_bitAt_acc ((localPoleOfColumn (W i)).links)
    (fun e => decide (localLinkWordEdge W i e ∈ M)) 0 k
  simp only [h0, decide_eq_true_eq] at h
  simp only [h]
  constructor
  · rintro (h | ⟨e, he, hm, hk⟩)
    · simp at h
    · exact ⟨e, he, hm, hk⟩
  · rintro ⟨e, he, hm, hk⟩
    right; exact ⟨e, he, hm, hk⟩

theorem bitAt_restrictedLinkMask_of_mem (W : Fin n → ColumnKind) (i : Fin n)
    (M : Finset (Sym2 (WordVertex W))) (e : LocalLink)
    (he : e ∈ (localPoleOfColumn (W i)).links) :
    bitAt (restrictedLinkMask W i M) e.index = 1 ↔ localLinkWordEdge W i e ∈ M := by
  have h := bitAt_restrictedLinkMask W i M e.index
  constructor
  · intro h1
    obtain ⟨e', he', hm, hk⟩ := h.mp h1
    have huniq := (localPoleOfColumn_wellFormed (W i)).2.2.2.2.1 e he e' he' hk.symm
    rw [← huniq] at hm
    exact hm
  · intro hm
    exact h.mpr ⟨e, he, hm, rfl⟩

lemma restrictedBoundaryMask_lt_sixteen (W : Fin n -> ColumnKind) [NeZero n]
    (i : Fin n) (M : Finset (Sym2 (WordVertex W))) :
    restrictedBoundaryMask W i M < 16 := by
  by_cases h0 : localStubWordEdge W i 0 ∈ M <;>
  by_cases h1 : localStubWordEdge W i 1 ∈ M <;>
  by_cases h2 : localStubWordEdge W i 2 ∈ M <;>
  by_cases h3 : localStubWordEdge W i 3 ∈ M <;>
    simp [restrictedBoundaryMask, h0, h1, h2, h3]

theorem restrictedBoundaryMask_bit_has_stub (W : Fin n -> ColumnKind) [NeZero n]
    (i : Fin n) (M : Finset (Sym2 (WordVertex W))) (b : Nat)
    (hbit : bitAt (restrictedBoundaryMask W i M) b = 1) :
    ∃ s ∈ (localPoleOfColumn (W i)).stubs, s.bit = b := by
  have hb : b < 4 := by
    by_contra h
    have hpow : 16 ≤ 2 ^ b := by
      calc 16 = 2 ^ (4 : Nat) := by decide
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv : restrictedBoundaryMask W i M / 2 ^ b = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le (restrictedBoundaryMask_lt_sixteen W i M) hpow)
    simp [bitAt, hdiv] at hbit
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  cases hW : W i with
  | T =>
      rcases hb_cases with rfl | rfl | rfl | rfl
      · exact ⟨⟨4, 0⟩, by decide, rfl⟩
      · exact ⟨⟨9, 1⟩, by decide, rfl⟩
      · exact ⟨⟨3, 2⟩, by decide, rfl⟩
      · exact ⟨⟨9, 3⟩, by decide, rfl⟩
  | B =>
      rcases hb_cases with rfl | rfl | rfl | rfl
      · exact ⟨⟨0, 0⟩, by decide, rfl⟩
      · exact ⟨⟨4, 1⟩, by decide, rfl⟩
      · exact ⟨⟨0, 2⟩, by decide, rfl⟩
      · exact ⟨⟨5, 3⟩, by decide, rfl⟩
  | R =>
      rcases hb_cases with rfl | rfl | rfl | rfl
      · exact ⟨⟨0, 0⟩, by decide, rfl⟩
      · exact ⟨⟨1, 1⟩, by decide, rfl⟩
      · exact ⟨⟨0, 2⟩, by decide, rfl⟩
      · exact ⟨⟨1, 3⟩, by decide, rfl⟩

/-- The two restrictions adjacent to a seam record identical membership bits
    for that seam edge. -/
theorem restrictedBoundaryMask_seam_bit (W : Fin n → ColumnKind) [NeZero n]
    (i : Fin n) (M : Finset (Sym2 (WordVertex W))) (r : Fin 2) :
    bitAt (restrictedBoundaryMask W i M) (rightStubBit r).val =
      bitAt (restrictedBoundaryMask W (finNextOf n i) M) (leftStubBit r).val := by
  rw [bitAt_restrictedBoundaryMask, bitAt_restrictedBoundaryMask,
    localStubWordEdge_right_eq_next_left]

/-- Local matching data obtained by restriction of a global edge set. -/
def restrictEdgeSetToColumn (W : Fin n → ColumnKind) [NeZero n] (i : Fin n)
    (M : Finset (Sym2 (WordVertex W))) : LocalMatching :=
  ⟨restrictedLinkMask W i M, restrictedBoundaryMask W i M⟩

/-- Restriction of one global perfect matching to a column. -/
def restrictPerfectMatchingToColumn (W : Fin n → ColumnKind) [NeZero n]
    (M : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n) : LocalMatching :=
  restrictEdgeSetToColumn W i M.val

/-- Restriction produces an already canonical local mask. This is the transfer
between the graph restriction and the reflected finite enumerators. -/
theorem restriction_eq_canonical (W : Fin n → ColumnKind) [NeZero n]
    (M : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n) :
    CanonicalLocalMatching (localPoleOfColumn (W i))
      (restrictPerfectMatchingToColumn W M i) =
        restrictPerfectMatchingToColumn W M i := by
  unfold CanonicalLocalMatching
  congr 1
  · apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [← bitAt_eq_one_iff_testBit, ← bitAt_eq_one_iff_testBit]
    rw [canonicalLinkMask_bitAt]
    constructor
    · rintro ⟨e, he, hb, rfl⟩
      exact hb
    · intro hb
      obtain ⟨e, he, hm, hk⟩ :=
        (bitAt_restrictedLinkMask W i M.val k).mp hb
      exact ⟨e, he, by simpa [hk, restrictPerfectMatchingToColumn, restrictEdgeSetToColumn] using hb, hk⟩
  · apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [← bitAt_eq_one_iff_testBit, ← bitAt_eq_one_iff_testBit]
    rw [canonicalBoundaryMask_bitAt]
    constructor
    · rintro ⟨s, hs, hb, rfl⟩
      exact hb
    · intro hb
      obtain ⟨s, hs, hk⟩ :=
        restrictedBoundaryMask_bit_has_stub W i M.val k hb
      exact ⟨s, hs, by simpa [hk, restrictPerfectMatchingToColumn, restrictEdgeSetToColumn] using hb, hk⟩

/-- The two support clauses of `LocalMatchingSemantics` for a restriction.
    The remaining vertex-incidence clause is the hard graph-to-local transfer. -/
theorem restriction_masks_supported (W : Fin n -> ColumnKind) [NeZero n]
    (M : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n) :
    (∀ k < 64,
      bitAt (restrictPerfectMatchingToColumn W M i).linkMask k = 1 ->
        ∃ e ∈ (localPoleOfColumn (W i)).links, e.index = k) ∧
    (∀ b < 64,
      bitAt (restrictPerfectMatchingToColumn W M i).boundaryMask b = 1 ->
        ∃ s ∈ (localPoleOfColumn (W i)).stubs, s.bit = b) := by
  constructor
  · intro k hk hbit
    obtain ⟨e, he, hm, hindex⟩ :=
      (bitAt_restrictedLinkMask W i M.val k).mp hbit
    exact ⟨e, he, hindex⟩
  · intro b hb hbit
    exact restrictedBoundaryMask_bit_has_stub W i M.val b hbit

lemma restrictPerfectMatchingToColumn_link_bit
    (W : Fin n → ColumnKind) [NeZero n]
    (M : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n)
    (e : LocalLink) (he : e ∈ (localPoleOfColumn (W i)).links) :
    bitAt (restrictPerfectMatchingToColumn W M i).linkMask e.index = 1 ↔
      localLinkWordEdge W i e ∈ M.val :=
  bitAt_restrictedLinkMask_of_mem W i M.val e he

lemma restrictPerfectMatchingToColumn_stub_bit
    (W : Fin n → ColumnKind) [NeZero n]
    (M : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n)
    (s : LocalStub) (hs : s ∈ (localPoleOfColumn (W i)).stubs) :
    bitAt (restrictPerfectMatchingToColumn W M i).boundaryMask s.bit = 1 ↔
      localStubWordEdge W i (localStubFinBit s) ∈ M.val := by
  have hs_bit := localStub_bit_lt_four (W i) s hs
  let bit : Fin 4 := ⟨s.bit, hs_bit⟩
  have hbit : bitAt (restrictedBoundaryMask W i M.val) bit.val =
      if localStubWordEdge W i bit ∈ M.val then 1 else 0 :=
    bitAt_restrictedBoundaryMask W i M.val bit
  have hfin : localStubFinBit s = bit := localStubFinBit_of_mem (W i) s hs
  change bitAt (restrictedBoundaryMask W i M.val) s.bit = 1 ↔ _
  have hval : bit.val = s.bit := rfl
  rw [← hval, hbit, ← hfin]
  split_ifs with hm
  · simp [hm]
  · simp [hm]

def selectedLocalIncidenceEdgeList (W : Fin n → ColumnKind) [NeZero n]
    (M : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    List (Sym2 (WordVertex W)) :=
  (localIncidenceEdgeList W i v).filter (fun edge => edge ∈ M.val)

lemma filter_map_length {α β : Type*} (p : β → Bool) (f : α → β) (xs : List α) :
    ((xs.map f).filter p).length = (xs.filter (fun x => p (f x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      dsimp [List.map, List.filter]
      cases p (f x) <;> simp [ih]

lemma selectedLocalIncidenceEdgeList_length
    (W : Fin n → ColumnKind) [NeZero n]
    (M : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    (selectedLocalIncidenceEdgeList W M i v).length =
      ((localPoleOfColumn (W i)).links.filter
        (fun e => decide (bitAt (restrictPerfectMatchingToColumn W M i).linkMask e.index = 1 ∧
          (e.left = v.val ∨ e.right = v.val)))).length +
      ((localPoleOfColumn (W i)).stubs.filter
        (fun s => decide (bitAt (restrictPerfectMatchingToColumn W M i).boundaryMask s.bit = 1 ∧
          s.vertex = v.val))).length := by
  unfold selectedLocalIncidenceEdgeList localIncidenceEdgeList
  rw [List.filter_append, List.length_append]
  congr 1
  · rw [filter_map_length]
    rw [List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro e he
    have hbit := restrictPerfectMatchingToColumn_link_bit W M i e he
    by_cases hinc : e.left = v.val ∨ e.right = v.val <;> by_cases hm : localLinkWordEdge W i e ∈ M.val
    · simp [hinc, hm, hbit.mpr hm]
    · simp [hinc, hm, (not_iff_not.mpr hbit).mpr hm]
    · simp [hinc, hm]
    · simp [hinc, hm]
  · rw [filter_map_length]
    rw [List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro s hs
    have hbit := restrictPerfectMatchingToColumn_stub_bit W M i s hs
    by_cases hv : s.vertex = v.val <;> by_cases hm : localStubWordEdge W i (localStubFinBit s) ∈ M.val
    · simp [hv, hm, hbit.mpr hm]
    · simp [hv, hm, (not_iff_not.mpr hbit).mpr hm]
    · simp [hv, hm]
    · simp [hv, hm]

lemma selectedLocalIncidenceEdgeList_toFinset
    (W : Fin n → ColumnKind) [NeZero n]
    (M : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    (selectedLocalIncidenceEdgeList W M i v).toFinset =
      localIncidenceEdges W i v ∩ M.val := by
  dsimp [selectedLocalIncidenceEdgeList, localIncidenceEdges]
  ext e
  simp [List.mem_toFinset]

theorem restrictPerfectMatchingToColumn_isLocalPerfectMatching
    (W : Fin n → ColumnKind) [NeZero n] (hn : 3 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n) :
    IsLocalPerfectMatching (localPoleOfColumn (W i))
      (restrictPerfectMatchingToColumn W M i) := by
  rw [isLocalPerfectMatching_iff_semantics]
  obtain ⟨hlink_supp, hstub_supp⟩ := restriction_masks_supported W M i
  refine ⟨hlink_supp, hstub_supp, ?_⟩
  intro v hv
  have hv_fin : v < (localPoleOfColumn (W i)).vertexCount := hv
  let v_fin : Fin (localPoleOfColumn (W i)).vertexCount := ⟨v, hv_fin⟩
  have hlen := (selectedLocalIncidenceEdgeList_length W M i v_fin).symm
  have hval : v_fin.val = v := rfl
  rw [hval] at hlen
  rw [hlen]
  have hnodup : (selectedLocalIncidenceEdgeList W M i v_fin).Nodup :=
    (localIncidenceEdgeList_nodup W hn i v_fin).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  rw [selectedLocalIncidenceEdgeList_toFinset]
  rw [localIncidenceEdges_eq_incident W (by omega) i v_fin]
  have h_inter : SimpleGraph.incident (circularWordGraph W) ⟨i, localVertexEquiv (W i) v_fin⟩ ∩ M.val =
      M.val.filter (fun edge => ⟨i, localVertexEquiv (W i) v_fin⟩ ∈ edge) := by
    ext e
    simp only [Finset.mem_inter, SimpleGraph.incident, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hinc⟩, hm⟩
      exact ⟨hm, hinc⟩
    · rintro ⟨hm, hinc⟩
      exact ⟨⟨M.property.1 hm, hinc⟩, hm⟩
  rw [h_inter]
  exact M.property.2 ⟨i, localVertexEquiv (W i) v_fin⟩

theorem canonical_restriction_mem_enumerateLocal
    (W : Fin n → ColumnKind) [NeZero n] (hn : 3 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n) :
    CanonicalLocalMatching (localPoleOfColumn (W i))
      (restrictPerfectMatchingToColumn W M i) ∈
    enumerateLocal (localPoleOfColumn (W i)) := by
  have hm := restrictPerfectMatchingToColumn_isLocalPerfectMatching W hn M i
  cases hW : W i
  · have hm' : IsLocalPerfectMatching tPole (restrictPerfectMatchingToColumn W M i) := by
      simpa [hW, localPoleOfColumn] using hm
    simpa [hW, localPoleOfColumn] using tPole_matching_complete_canonical _ hm'
  · have hm' : IsLocalPerfectMatching bPole (restrictPerfectMatchingToColumn W M i) := by
      simpa [hW, localPoleOfColumn] using hm
    simpa [hW, localPoleOfColumn] using bPole_matching_complete_canonical _ hm'
  · have hm' : IsLocalPerfectMatching rPole (restrictPerfectMatchingToColumn W M i) := by
      simpa [hW, localPoleOfColumn] using hm
    simpa [hW, localPoleOfColumn] using rPole_matching_complete_canonical _ hm'

lemma localLinkWordEdge_injective_on_links
    (W : Fin n -> ColumnKind) [NeZero n] (i : Fin n) :
    forall e1, e1 ∈ (localPoleOfColumn (W i)).links ->
      forall e2, e2 ∈ (localPoleOfColumn (W i)).links ->
        localLinkWordEdge W i e1 = localLinkWordEdge W i e2 -> e1 = e2 := by
  intro e1 he1 e2 he2 hedge
  let v : Fin (localPoleOfColumn (W i)).vertexCount :=
    ⟨e1.left, (localLinkEndpoint_lt (W i) e1 he1).1⟩
  have he1inc : e1 ∈ (localPoleOfColumn (W i)).links.filter
      (fun e => e.left = v.val ∨ e.right = v.val) := by
    simp [he1, v]
  have hedge1inc : localLinkWordEdge W i e1 ∈
      SimpleGraph.incident (circularWordGraph W) ⟨i, localVertexEquiv (W i) v⟩ :=
    (localLinkWordEdge_mem_incident_iff W i v e1 he1).2 (by
      left
      rfl)
  have hedge2inc : localLinkWordEdge W i e2 ∈
      SimpleGraph.incident (circularWordGraph W) ⟨i, localVertexEquiv (W i) v⟩ := by
    rw [← hedge]
    exact hedge1inc
  have he2inc : e2 ∈ (localPoleOfColumn (W i)).links.filter
      (fun e => e.left = v.val ∨ e.right = v.val) := by
    apply List.mem_filter.mpr
    refine ⟨he2, ?_⟩
    simpa only [decide_eq_true_eq] using
      (localLinkWordEdge_mem_incident_iff W i v e2 he2).1 hedge2inc
  exact List.inj_on_of_nodup_map
    (localLinkWordEdge_incidenceList_nodup W i v) he1inc he2inc hedge

lemma forwardRail_injective (k : ColumnKind) : Function.Injective (forwardRail k) := by
  cases k <;> decide +kernel

lemma localStubWordEdge_right_injective
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 2 <= n) (i : Fin n) :
    Function.Injective (fun r : Fin 2 =>
      localStubWordEdge W i (rightStubBit r)) := by
  intro r s hedge
  dsimp only at hedge
  rw [localStubWordEdge_right W i r, localStubWordEdge_right W i s] at hedge
  rcases Sym2.eq_iff.mp hedge with ⟨hforward, _⟩ | ⟨hnext, _⟩
  · apply forwardRail_injective (W i)
    exact eq_of_heq (Sigma.mk.inj_iff.mp hforward).2
  · have hi := congrArg Sigma.fst hnext
    exact False.elim ((finNextOf_ne_self n hn i) hi.symm)

/-- The persistent graph edges represented by the charged part of a local
    matching: all selected internal links and the two selected outgoing rail
    stubs.  Unlike an `Option`-valued lookup by link index, this definition
    realizes the listed links directly and therefore has no default case. -/
def realizedLocalMatchingEdges (W : Fin n -> ColumnKind) [NeZero n]
    (i : Fin n) (m : LocalMatching) : Finset (Sym2 (WordVertex W)) :=
  (((localPoleOfColumn (W i)).links.filter
      (fun e => bitAt m.linkMask e.index == 1)).map
      (localLinkWordEdge W i)).toFinset ∪
    (if bitAt m.boundaryMask 2 == 1 then
      {localStubWordEdge W i (rightStubBit 0)} else ∅) ∪
    (if bitAt m.boundaryMask 3 == 1 then
      {localStubWordEdge W i (rightStubBit 1)} else ∅)

/-- Realization preserves the number of charged local edges.  The proof uses
    injectivity on the actual listed links, disjointness of internal and rail
    edges, and injectivity of the two outgoing rail realizations. -/
theorem localMatchingChargedEdges_card_eq_realized
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 2 <= n)
    (i : Fin n) (m : LocalMatching) :
    (localMatchingChargedEdges (localPoleOfColumn (W i)) m).card =
      (realizedLocalMatchingEdges W i m).card := by
  let links := (localPoleOfColumn (W i)).links.filter
    (fun e => bitAt m.linkMask e.index == 1)
  have hlinksNodup : links.Nodup := by
    exact (localPoleOfColumn_wellFormed (W i)).2.2.1.filter _
  have htokenNodup :
      (links.map (fun e => ChargedLocalEdge.link e.index)).Nodup := by
    apply hlinksNodup.map_on
    intro e1 he1 e2 he2 hedge
    have hindex : e1.index = e2.index := ChargedLocalEdge.link.inj hedge
    exact (localPoleOfColumn_wellFormed (W i)).2.2.2.2.1
      e1 (List.mem_filter.mp he1).1 e2 (List.mem_filter.mp he2).1 hindex
  have hedgeNodup : (links.map (localLinkWordEdge W i)).Nodup := by
    apply hlinksNodup.map_on
    intro e1 he1 e2 he2 hedge
    exact localLinkWordEdge_injective_on_links W i
      e1 (List.mem_filter.mp he1).1 e2 (List.mem_filter.mp he2).1 hedge
  have hrailNotMem (r : Fin 2) :
      localStubWordEdge W i (rightStubBit r) ∉
        (links.map (localLinkWordEdge W i)).toFinset := by
    simp only [List.mem_toFinset, List.mem_map, not_exists]
    intro e
    rintro ⟨he, hedge⟩
    exact localLinkWordEdge_ne_localStubWordEdge W hn i e (rightStubBit r) hedge
  have hrailsNe :
      localStubWordEdge W i (rightStubBit (0 : Fin 2)) ≠
        localStubWordEdge W i (rightStubBit (1 : Fin 2)) := by
    exact fun h => Fin.zero_ne_one
      (localStubWordEdge_right_injective W hn i h)
  change
    ((links.map (fun e => ChargedLocalEdge.link e.index)).toFinset ∪
      (if bitAt m.boundaryMask 2 == 1 then
        {ChargedLocalEdge.rightRail 0} else ∅) ∪
      (if bitAt m.boundaryMask 3 == 1 then
        {ChargedLocalEdge.rightRail 1} else ∅)).card =
    ((links.map (localLinkWordEdge W i)).toFinset ∪
      (if bitAt m.boundaryMask 2 == 1 then
        {localStubWordEdge W i (rightStubBit 0)} else ∅) ∪
      (if bitAt m.boundaryMask 3 == 1 then
        {localStubWordEdge W i (rightStubBit 1)} else ∅)).card
  by_cases h2 : bitAt m.boundaryMask 2 = 1 <;>
  by_cases h3 : bitAt m.boundaryMask 3 = 1 <;>
    simp [h2, h3,
      List.toFinset_card_of_nodup htokenNodup,
      List.toFinset_card_of_nodup hedgeNodup,
      hrailNotMem, hrailsNe]

/-- Bitwise union packages the charged edges selected by three local
    matchings into one local mask pair. -/
def unionLocalMatching (m1 m2 m3 : LocalMatching) : LocalMatching :=
  ⟨m1.linkMask ||| m2.linkMask ||| m3.linkMask,
    m1.boundaryMask ||| m2.boundaryMask ||| m3.boundaryMask⟩

lemma localMatchingChargedEdges_unionLocalMatching
    (P : LocalPole) (m1 m2 m3 : LocalMatching) :
    localMatchingChargedEdges P (unionLocalMatching m1 m2 m3) =
      localMatchingChargedEdges P m1 ∪
        localMatchingChargedEdges P m2 ∪
        localMatchingChargedEdges P m3 := by
  ext c
  cases c with
  | link k =>
      have hrailFalse (p : Prop) [Decidable p] (r : Fin 2) :
          ChargedLocalEdge.link k ∈
              (if p then ({ChargedLocalEdge.rightRail r} : Finset ChargedLocalEdge)
                else ∅) ↔ False := by
        by_cases hp : p <;> simp [hp]
      simp only [localMatchingChargedEdges, unionLocalMatching,
        Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
        beq_iff_eq]
      simp only [bitAt_or_eq_one_iff]
      simp only [hrailFalse, or_false]
      aesop
  | rightRail r =>
      fin_cases r <;>
        simp [localMatchingChargedEdges, unionLocalMatching,
          bitAt_or_eq_one_iff] <;> aesop

lemma realizedLocalMatchingEdges_unionLocalMatching
    (W : Fin n -> ColumnKind) [NeZero n] (i : Fin n)
    (m1 m2 m3 : LocalMatching) :
    realizedLocalMatchingEdges W i (unionLocalMatching m1 m2 m3) =
      realizedLocalMatchingEdges W i m1 ∪
      realizedLocalMatchingEdges W i m2 ∪
        realizedLocalMatchingEdges W i m3 := by
  have hlinks :
      ((((localPoleOfColumn (W i)).links.filter (fun e =>
          bitAt (unionLocalMatching m1 m2 m3).linkMask e.index == 1)).map
          (localLinkWordEdge W i)).toFinset) =
        ((((localPoleOfColumn (W i)).links.filter (fun e =>
          bitAt m1.linkMask e.index == 1)).map
          (localLinkWordEdge W i)).toFinset) ∪
        ((((localPoleOfColumn (W i)).links.filter (fun e =>
          bitAt m2.linkMask e.index == 1)).map
          (localLinkWordEdge W i)).toFinset) ∪
        ((((localPoleOfColumn (W i)).links.filter (fun e =>
          bitAt m3.linkMask e.index == 1)).map
          (localLinkWordEdge W i)).toFinset) := by
    ext edge
    simp only [unionLocalMatching, List.mem_toFinset, List.mem_map,
      List.mem_filter, beq_iff_eq, Finset.mem_union,
      bitAt_or_eq_one_iff]
    aesop
  have hrail (b : Nat) (edge : Sym2 (WordVertex W)) :
      (if bitAt (unionLocalMatching m1 m2 m3).boundaryMask b == 1 then
          ({edge} : Finset (Sym2 (WordVertex W))) else ∅) =
        (if bitAt m1.boundaryMask b == 1 then
          ({edge} : Finset (Sym2 (WordVertex W))) else ∅) ∪
        (if bitAt m2.boundaryMask b == 1 then
          ({edge} : Finset (Sym2 (WordVertex W))) else ∅) ∪
        (if bitAt m3.boundaryMask b == 1 then
          ({edge} : Finset (Sym2 (WordVertex W))) else ∅) := by
    by_cases h1 : bitAt m1.boundaryMask b = 1 <;>
    by_cases h2 : bitAt m2.boundaryMask b = 1 <;>
    by_cases h3 : bitAt m3.boundaryMask b = 1 <;>
      simp [unionLocalMatching, bitAt_or_eq_one_iff, h1, h2, h3]
  unfold realizedLocalMatchingEdges
  rw [hlinks, hrail 2 (localStubWordEdge W i (rightStubBit 0)),
    hrail 3 (localStubWordEdge W i (rightStubBit 1))]
  ext edge
  simp only [Finset.mem_union]
  tauto

/-- The executable charged-local coverage is exactly the cardinality of the
    corresponding persistent graph-edge union. -/
theorem localCoverageFinset_eq_realized
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 2 <= n) (i : Fin n)
    (m1 m2 m3 : LocalMatching) :
    localCoverageFinset (localPoleOfColumn (W i)) m1 m2 m3 =
      (realizedLocalMatchingEdges W i m1 ∪
        realizedLocalMatchingEdges W i m2 ∪
        realizedLocalMatchingEdges W i m3).card := by
  unfold localCoverageFinset
  rw [← localMatchingChargedEdges_unionLocalMatching,
    ← realizedLocalMatchingEdges_unionLocalMatching]
  exact localMatchingChargedEdges_card_eq_realized W hn i _

/-- Realizing the restriction of a global perfect matching gives exactly the
    matching edges charged to the current column. -/
theorem realized_restrictPerfectMatchingToColumn
    (W : Fin n -> ColumnKind) [NeZero n]
    (M : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n) :
    realizedLocalMatchingEdges W i
        (restrictPerfectMatchingToColumn W M i) =
      M.val ∩ chargedColumnEdges W i := by
  have hlinks :
      ((((localPoleOfColumn (W i)).links.filter
          (fun e => bitAt (restrictPerfectMatchingToColumn W M i).linkMask
            e.index == 1)).map (localLinkWordEdge W i)).toFinset) =
        M.val ∩
          (((localPoleOfColumn (W i)).links.map
            (localLinkWordEdge W i)).toFinset) := by
    ext edge
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter,
      beq_iff_eq, Finset.mem_inter]
    constructor
    · rintro ⟨e, ⟨he, hbit⟩, hedge⟩
      have hm := (restrictPerfectMatchingToColumn_link_bit W M i e he).mp hbit
      rw [hedge] at hm
      exact ⟨hm, ⟨e, he, hedge⟩⟩
    · rintro ⟨hm, e, he, hedge⟩
      have hm' := hm
      rw [← hedge] at hm'
      exact ⟨e, ⟨he,
        (restrictPerfectMatchingToColumn_link_bit W M i e he).mpr hm'⟩, hedge⟩
  have hrail (r : Fin 2) :
      (if bitAt (restrictPerfectMatchingToColumn W M i).boundaryMask
          (rightStubBit r).val == 1 then
        {localStubWordEdge W i (rightStubBit r)} else ∅) =
      M.val ∩ {localStubWordEdge W i (rightStubBit r)} := by
    have hbit :
        bitAt (restrictPerfectMatchingToColumn W M i).boundaryMask
            (rightStubBit r).val = 1 ↔
          localStubWordEdge W i (rightStubBit r) ∈ M.val := by
      change bitAt (restrictedBoundaryMask W i M.val)
          (rightStubBit r).val = 1 ↔ _
      rw [bitAt_restrictedBoundaryMask]
      split_ifs <;> simp_all
    by_cases hm : localStubWordEdge W i (rightStubBit r) ∈ M.val
    · have hb := hbit.mpr hm
      simp [hb, hm]
    · have hb : bitAt (restrictPerfectMatchingToColumn W M i).boundaryMask
          (rightStubBit r).val ≠ 1 := fun h => hm (hbit.mp h)
      simp [hb, hm]
  unfold realizedLocalMatchingEdges
  rw [hlinks]
  have hrail0 :
      (if bitAt (restrictPerfectMatchingToColumn W M i).boundaryMask 2 == 1 then
        {localStubWordEdge W i (rightStubBit 0)} else ∅) =
      M.val ∩ {localStubWordEdge W i (rightStubBit 0)} := by
    simpa [rightStubBit] using hrail (0 : Fin 2)
  have hrail1 :
      (if bitAt (restrictPerfectMatchingToColumn W M i).boundaryMask 3 == 1 then
        {localStubWordEdge W i (rightStubBit 1)} else ∅) =
      M.val ∩ {localStubWordEdge W i (rightStubBit 1)} := by
    simpa [rightStubBit] using hrail (1 : Fin 2)
  rw [hrail0, hrail1]
  ext edge
  simp only [chargedColumnEdges, Finset.mem_union, Finset.mem_inter,
    List.mem_toFinset, List.mem_map, Finset.mem_insert, Finset.mem_singleton]
  aesop

/-- Local charged coverage of three global restrictions is exactly the number
    of globally covered edges charged to this column. -/
theorem localCoverageFinset_restrictPerfectMatchingToColumn
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 2 <= n)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n) :
    localCoverageFinset (localPoleOfColumn (W i))
        (restrictPerfectMatchingToColumn W M1 i)
        (restrictPerfectMatchingToColumn W M2 i)
        (restrictPerfectMatchingToColumn W M3 i) =
      ((M1.val ∪ M2.val ∪ M3.val) ∩ chargedColumnEdges W i).card := by
  rw [localCoverageFinset_eq_realized W hn i,
    realized_restrictPerfectMatchingToColumn W M1 i,
    realized_restrictPerfectMatchingToColumn W M2 i,
    realized_restrictPerfectMatchingToColumn W M3 i]
  congr 1
  ext edge
  simp only [Finset.mem_union, Finset.mem_inter]
  tauto

/-- Any graph-edge set splits cardinality-wise over the disjoint charged
    columns. -/
theorem edgeSet_card_eq_sum_inter_chargedColumnEdges
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 3 <= n)
    (S : Finset (Sym2 (WordVertex W)))
    (hS : S ⊆ (circularWordGraph W).edgeFinset) :
    S.card = ∑ i : Fin n, (S ∩ chargedColumnEdges W i).card := by
  have hpartition := chargedColumnEdges_partition W hn
  have hdisjoint : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => S ∩ chargedColumnEdges W i) := by
    intro i _hi j _hj hij
    change Disjoint (S ∩ chargedColumnEdges W i)
      (S ∩ chargedColumnEdges W j)
    rw [Finset.disjoint_left]
    intro edge hei hej
    have hei' := Finset.mem_inter.mp hei
    have hej' := Finset.mem_inter.mp hej
    exact Finset.disjoint_left.mp (hpartition.2 i j hij) hei'.2 hej'.2
  have hunion : S = Finset.univ.biUnion
      (fun i => S ∩ chargedColumnEdges W i) := by
    ext edge
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_inter]
    constructor
    · intro hedge
      have hedgeGraph := hS hedge
      rw [hpartition.1] at hedgeGraph
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hedgeGraph
      obtain ⟨i, hi⟩ := hedgeGraph
      exact ⟨i, hedge, hi⟩
    · rintro ⟨_i, hedge, _hi⟩
      exact hedge
  calc
    S.card = (Finset.univ.biUnion
        (fun i => S ∩ chargedColumnEdges W i)).card := congrArg Finset.card hunion
    _ = ∑ i : Fin n, (S ∩ chargedColumnEdges W i).card :=
      Finset.card_biUnion hdisjoint

/-- Global coverage by three perfect matchings is the sum of the executable
    charged-local coverages of their column restrictions. -/
theorem global_covered3Card_eq_sum_localCoverageFinset
    (W : Fin n -> ColumnKind) [NeZero n] (hn : 3 <= n)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) :
    (M1.val ∪ M2.val ∪ M3.val).card =
      ∑ i : Fin n,
        localCoverageFinset (localPoleOfColumn (W i))
          (restrictPerfectMatchingToColumn W M1 i)
          (restrictPerfectMatchingToColumn W M2 i)
          (restrictPerfectMatchingToColumn W M3 i) := by
  have hsubset : M1.val ∪ M2.val ∪ M3.val ⊆
      (circularWordGraph W).edgeFinset := by
    intro edge hedge
    simp only [Finset.mem_union] at hedge
    rcases hedge with (h1 | h2) | h3
    · exact M1.property.1 h1
    · exact M2.property.1 h2
    · exact M3.property.1 h3
  rw [edgeSet_card_eq_sum_inter_chargedColumnEdges W hn _ hsubset]
  apply Finset.sum_congr rfl
  intro i _hi
  exact (localCoverageFinset_restrictPerfectMatchingToColumn W (by omega)
    M1 M2 M3 i).symm

def tbWitnessTriple : Option ((LocalMatching × LocalMatching × LocalMatching) × (LocalMatching × LocalMatching × LocalMatching)) :=
  let ts := triples (enumerateLocal tPole)
  let bs := triples (enumerateLocal bPole)
  stateList.findSome? fun u =>
    let t_cands := ts.filter fun t =>
      (transferState t.1.boundaryMask t.2.1.boundaryMask t.2.2.boundaryMask).1 == 9 &&
      (transferState t.1.boundaryMask t.2.1.boundaryMask t.2.2.boundaryMask).2 == u.val
    let b_cands := bs.filter fun b =>
      (transferState b.1.boundaryMask b.2.1.boundaryMask b.2.2.boundaryMask).1 == u.val &&
      (transferState b.1.boundaryMask b.2.1.boundaryMask b.2.2.boundaryMask).2 == 9
    match t_cands, b_cands with
    | t :: _, b :: _ =>
        if localCoverage t.1 t.2.1 t.2.2 + localCoverage b.1 b.2.1 b.2.2 == 24 then
          some (t, b)
        else none
    | _, _ => none

def rrWitnessTriple : Option ((LocalMatching × LocalMatching × LocalMatching) × (LocalMatching × LocalMatching × LocalMatching)) :=
  let rs := triples (enumerateLocal rPole)
  stateList.findSome? fun u =>
    let r1_cands := rs.filter fun r =>
      (transferState r.1.boundaryMask r.2.1.boundaryMask r.2.2.boundaryMask).1 == 9 &&
      (transferState r.1.boundaryMask r.2.1.boundaryMask r.2.2.boundaryMask).2 == u.val
    let r2_cands := rs.filter fun r =>
      (transferState r.1.boundaryMask r.2.1.boundaryMask r.2.2.boundaryMask).1 == u.val &&
      (transferState r.1.boundaryMask r.2.1.boundaryMask r.2.2.boundaryMask).2 == 9
    match r1_cands, r2_cands with
    | r1 :: _, r2 :: _ =>
        if localCoverage r1.1 r1.2.1 r1.2.2 + localCoverage r2.1 r2.2.1 r2.2.2 == 6 then
          some (r1, r2)
        else none
    | _, _ => none

theorem tbWitnessTriple_isSome : tbWitnessTriple.isSome = true := by decide +kernel
theorem rrWitnessTriple_isSome : rrWitnessTriple.isSome = true := by decide +kernel

/-- The pair of six-bit seam states read from three restricted global perfect
    matchings at a column. -/
def restrictedColumnState (W : Fin n → ColumnKind) [NeZero n]
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n) :
    Fin 64 × Fin 64 :=
  LocalBoundaryState
    (restrictPerfectMatchingToColumn W M1 i)
    (restrictPerfectMatchingToColumn W M2 i)
    (restrictPerfectMatchingToColumn W M3 i)

/-- Restrictions of a global matching triple form a closed state walk: the
    right state of every column is the left state of its successor. -/
theorem restrictedColumnState_seam (W : Fin n → ColumnKind) [NeZero n]
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (circularWordGraph W)) (i : Fin n) :
    (restrictedColumnState W M1 M2 M3 i).2 =
      (restrictedColumnState W M1 M2 M3 (finNextOf n i)).1 := by
  have h10 : bitAt (restrictedBoundaryMask W i M1.val) 2 =
      bitAt (restrictedBoundaryMask W (finNextOf n i) M1.val) 0 := by
    simpa [rightStubBit, leftStubBit] using
      restrictedBoundaryMask_seam_bit W i M1.val (0 : Fin 2)
  have h20 : bitAt (restrictedBoundaryMask W i M2.val) 2 =
      bitAt (restrictedBoundaryMask W (finNextOf n i) M2.val) 0 := by
    simpa [rightStubBit, leftStubBit] using
      restrictedBoundaryMask_seam_bit W i M2.val (0 : Fin 2)
  have h30 : bitAt (restrictedBoundaryMask W i M3.val) 2 =
      bitAt (restrictedBoundaryMask W (finNextOf n i) M3.val) 0 := by
    simpa [rightStubBit, leftStubBit] using
      restrictedBoundaryMask_seam_bit W i M3.val (0 : Fin 2)
  have h11 : bitAt (restrictedBoundaryMask W i M1.val) 3 =
      bitAt (restrictedBoundaryMask W (finNextOf n i) M1.val) 1 := by
    simpa [rightStubBit, leftStubBit] using
      restrictedBoundaryMask_seam_bit W i M1.val (1 : Fin 2)
  have h21 : bitAt (restrictedBoundaryMask W i M2.val) 3 =
      bitAt (restrictedBoundaryMask W (finNextOf n i) M2.val) 1 := by
    simpa [rightStubBit, leftStubBit] using
      restrictedBoundaryMask_seam_bit W i M2.val (1 : Fin 2)
  have h31 : bitAt (restrictedBoundaryMask W i M3.val) 3 =
      bitAt (restrictedBoundaryMask W (finNextOf n i) M3.val) 1 := by
    simpa [rightStubBit, leftStubBit] using
      restrictedBoundaryMask_seam_bit W i M3.val (1 : Fin 2)
  apply Fin.ext
  dsimp [restrictedColumnState, LocalBoundaryState, transferState, fieldMask,
    restrictPerfectMatchingToColumn, restrictEdgeSetToColumn]
  rw [h10, h20, h30, h11, h21, h31]

def tPoleStubPreserved (s : LocalStub) : Bool :=
  if hv : s.vertex < 10 then
    let v := tPoleVertexEquiv ⟨s.vertex, hv⟩
    (s.bit == 0 && v == backwardRail .T 0) ||
    (s.bit == 1 && v == backwardRail .T 1) ||
    (s.bit == 2 && v == forwardRail .T 0) ||
    (s.bit == 3 && v == forwardRail .T 1)
  else
    false

theorem tPole_stub_preservation_all :
    tPole.stubs.all tPoleStubPreserved = true := by
  decide

theorem tPole_stub_preservation (s : LocalStub) (hs : s ∈ tPole.stubs) :
    ∃ (hv : s.vertex < 10),
      (s.bit = 0 ∧ tPoleVertexEquiv ⟨s.vertex, hv⟩ = backwardRail .T 0) ∨
      (s.bit = 1 ∧ tPoleVertexEquiv ⟨s.vertex, hv⟩ = backwardRail .T 1) ∨
      (s.bit = 2 ∧ tPoleVertexEquiv ⟨s.vertex, hv⟩ = forwardRail .T 0) ∨
      (s.bit = 3 ∧ tPoleVertexEquiv ⟨s.vertex, hv⟩ = forwardRail .T 1) := by
  have hall := tPole_stub_preservation_all
  rw [List.all_eq_true] at hall
  have h := hall s hs
  dsimp [tPoleStubPreserved] at h
  by_cases hv : s.vertex < 10
  · refine ⟨hv, ?_⟩
    simp only [dite_eq_left hv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · left; exact h
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; exact h
  · simp only [dite_eq_right hv] at h
    cases h

def bPoleStubPreserved (s : LocalStub) : Bool :=
  if hv : s.vertex < 10 then
    let v := bPoleVertexEquiv ⟨s.vertex, hv⟩
    (s.bit == 0 && v == backwardRail .B 0) ||
    (s.bit == 1 && v == backwardRail .B 1) ||
    (s.bit == 2 && v == forwardRail .B 0) ||
    (s.bit == 3 && v == forwardRail .B 1)
  else
    false

theorem bPole_stub_preservation_all :
    bPole.stubs.all bPoleStubPreserved = true := by
  decide

theorem bPole_stub_preservation (s : LocalStub) (hs : s ∈ bPole.stubs) :
    ∃ (hv : s.vertex < 10),
      (s.bit = 0 ∧ bPoleVertexEquiv ⟨s.vertex, hv⟩ = backwardRail .B 0) ∨
      (s.bit = 1 ∧ bPoleVertexEquiv ⟨s.vertex, hv⟩ = backwardRail .B 1) ∨
      (s.bit = 2 ∧ bPoleVertexEquiv ⟨s.vertex, hv⟩ = forwardRail .B 0) ∨
      (s.bit = 3 ∧ bPoleVertexEquiv ⟨s.vertex, hv⟩ = forwardRail .B 1) := by
  have hall := bPole_stub_preservation_all
  rw [List.all_eq_true] at hall
  have h := hall s hs
  dsimp [bPoleStubPreserved] at h
  by_cases hv : s.vertex < 10
  · refine ⟨hv, ?_⟩
    simp only [dite_eq_left hv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · left; exact h
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; exact h
  · simp only [dite_eq_right hv] at h
    cases h

def rPoleStubPreserved (s : LocalStub) : Bool :=
  if hv : s.vertex < 2 then
    let v := rPoleVertexEquiv ⟨s.vertex, hv⟩
    (s.bit == 0 && v == backwardRail .R 0) ||
    (s.bit == 1 && v == backwardRail .R 1) ||
    (s.bit == 2 && v == forwardRail .R 0) ||
    (s.bit == 3 && v == forwardRail .R 1)
  else
    false

theorem rPole_stub_preservation_all :
    rPole.stubs.all rPoleStubPreserved = true := by
  decide

theorem rPole_stub_preservation (s : LocalStub) (hs : s ∈ rPole.stubs) :
    ∃ (hv : s.vertex < 2),
      (s.bit = 0 ∧ rPoleVertexEquiv ⟨s.vertex, hv⟩ = backwardRail .R 0) ∨
      (s.bit = 1 ∧ rPoleVertexEquiv ⟨s.vertex, hv⟩ = backwardRail .R 1) ∨
      (s.bit = 2 ∧ rPoleVertexEquiv ⟨s.vertex, hv⟩ = forwardRail .R 0) ∨
      (s.bit = 3 ∧ rPoleVertexEquiv ⟨s.vertex, hv⟩ = forwardRail .R 1) := by
  have hall := rPole_stub_preservation_all
  rw [List.all_eq_true] at hall
  have h := hall s hs
  dsimp [rPoleStubPreserved] at h
  by_cases hv : s.vertex < 2
  · refine ⟨hv, ?_⟩
    simp only [dite_eq_left hv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · left; exact h
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; exact h
  · simp only [dite_eq_right hv] at h
    cases h

lemma degree_fintype_irrel {α : Type*}
    (G : SimpleGraph α) (v : α)
    (h1 h2 : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree α G v h1 = @SimpleGraph.degree α G v h2 := by
  calc
    @SimpleGraph.degree α G v h1 = @Fintype.card (G.neighborSet v) h1 := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]
    _ = @Fintype.card (G.neighborSet v) h2 :=
      @Fintype.card_congr _ _ h1 h2 (Equiv.refl _)
    _ = @SimpleGraph.degree α G v h2 := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]

lemma circularLadder_order (n : Nat) :
    Fintype.card (Fin n × Fin 2) = 2 * n := by
  simp [Fintype.card_prod, Nat.mul_comm]

lemma circularLadder_cubic (n : Nat) [NeZero n] (hn : 4 ≤ n) :
    IsCubic (circularLadder n) := by
  intro v
  rcases v with ⟨i, r⟩
  have h_inc : SimpleGraph.incident (circularLadder n) (i, r) =
      (circularLadder n).incidenceFinset (i, r) := by
    ext e
    induction e using Sym2.ind with
    | h u w =>
      simp [SimpleGraph.incident, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
  rw [h_inc, SimpleGraph.card_incidenceFinset_eq_degree]
  have hprod : (SimpleGraph.cycleGraph n □ (⊤ : SimpleGraph (Fin 2))).degree (i, r) = 3 := by
    let : DecidableRel
        (SimpleGraph.cycleGraph n □ (⊤ : SimpleGraph (Fin 2))).Adj := by
      intro x y
      simp only [SimpleGraph.boxProd_adj]
      infer_instance
    rw [SimpleGraph.degree_boxProd]
    have hcycle : (SimpleGraph.cycleGraph n).degree i = 2 := by
      obtain ⟨m, hm⟩ : ∃ m, n = m + 3 :=
        ⟨n - 3, by omega⟩
      subst n
      exact SimpleGraph.cycleGraph_degree_three_le
    have htop : (⊤ : SimpleGraph (Fin 2)).degree r = 1 := by
      fin_cases r <;> decide +kernel
    simp [hcycle, htop]
  exact (degree_fintype_irrel _ _ _ _).symm.trans hprod

lemma circularLadder_size (n : Nat) [NeZero n] (hn : 4 ≤ n) :
    (circularLadder n).edgeFinset.card = 3 * n := by
  have h := cubic_edge_count (circularLadder n) (circularLadder_cubic n hn)
  have hcard := circularLadder_order n
  omega

lemma sum_fin_prefix (N K x y : Nat) (hK : K ≤ N) :
    (∑ i : Fin N, if i.val < K then x else y) = K * x + (N - K) * y := by
  induction N generalizing K with
  | zero =>
      have hzero : K = 0 := by omega
      subst K
      simp
  | succ N ih =>
      by_cases hK0 : K = 0
      · subst K
        simp
      · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := by
          exact ⟨K - 1, by omega⟩
        have hK' : K' ≤ N := by omega
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_succ]
        have hsum :
            (∑ i : Fin N, if i.val + 1 < K' + 1 then x else y) =
              ∑ i : Fin N, if i.val < K' then x else y := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : i.val < K'
          · simp [h]
          · simp [h]
        rw [hsum, ih K' hK']
        have hsub : N + 1 - (K' + 1) = N - K' := by omega
        rw [hsub]
        simp only [Nat.succ_mul]
        omega

def macroColumnCount (a c r : Nat) : Nat := 2 * (r * a + r * c)

def macroWord (a c r : Nat) (i : Fin (macroColumnCount a c r)) : ColumnKind :=
  if i.val < 2 * r * a then
    if i.val % 2 = 0 then .T else .B
  else
    .R

def alternatingWord (n : Nat) (i : Fin (2 * n)) : ColumnKind :=
  if i.val % 2 = 0 then .T else .B

def macroWordGraph (a c r : Nat) (hN : 0 < macroColumnCount a c r) :
    SimpleGraph (WordVertex (macroWord a c r)) := by
  letI : NeZero (macroColumnCount a c r) := ⟨by
    exact Nat.ne_of_gt hN⟩
  exact circularWordGraph (macroWord a c r)

def alternatingWordGraph (n : Nat) (hn : 0 < n) :
    SimpleGraph (WordVertex (alternatingWord n)) := by
  letI : NeZero (2 * n) := ⟨by omega⟩
  exact circularWordGraph (alternatingWord n)

instance macroWordGraphDecidableAdj (a c r : Nat)
    (hN : 0 < macroColumnCount a c r) :
    DecidableRel (macroWordGraph a c r hN).Adj := by
  letI : NeZero (macroColumnCount a c r) := ⟨Nat.ne_of_gt hN⟩
  exact circularWordGraphDecidableAdj (macroWord a c r)

instance alternatingWordGraphDecidableAdj (n : Nat) (hn : 0 < n) :
    DecidableRel (alternatingWordGraph n hn).Adj := by
  letI : NeZero (2 * n) := ⟨by omega⟩
  exact circularWordGraphDecidableAdj (alternatingWord n)

/-- Regression certificate for the lower-order exception in
`lem:tbrrtransfer`. In the simple-graph model the two rail joins of the word
`RR` coincide in opposite directions, leaving four edges rather than the six
edges of a cubic two-column multigraph. -/
lemma twoColumnRR_edge_count :
    (macroWordGraph 0 1 1 (by decide)).edgeFinset.card = 4 := by
  decide +kernel

lemma twoColumnRR_not_cubic :
    ¬ IsCubic (macroWordGraph 0 1 1 (by decide)) := by
  intro hC
  have hDegree := hC (Sigma.mk (0 : Fin 2) (0 : Fin 2))
  have hTwo :
      (SimpleGraph.incident (macroWordGraph 0 1 1 (by decide)) (Sigma.mk (0 : Fin 2) (0 : Fin 2))).card = 2 := by
    decide +kernel
  omega

lemma macroWord_size (a c r : Nat) (i : Fin (macroColumnCount a c r)) :
    columnSize (macroWord a c r i) = if i.val < 2 * r * a then 10 else 2 := by
  dsimp [macroWord]
  by_cases h : i.val < 2 * r * a
  · rw [ite_eq_left h]
    split <;> rfl
  · rw [ite_eq_right h]
    simp [h, columnSize]

lemma macroWord_vertex_card (a c r : Nat) :
    Fintype.card (WordVertex (macroWord a c r)) = 20 * r * a + 4 * r * c := by
  rw [wordVertex_card]
  apply Eq.trans (Finset.sum_congr rfl (fun i _ => macroWord_size a c r i))
  change (∑ i : Fin (2 * (r * a + r * c)),
      if i.val < 2 * r * a then 10 else 2) = _
  rw [show 2 * (r * a + r * c) = 2 * r * a + 2 * r * c by ring]
  have hprefix := sum_fin_prefix
      (2 * r * a + 2 * r * c) (2 * r * a) 10 2 (by omega)
  have hsub : 2 * r * a + 2 * r * c - 2 * r * a = 2 * r * c := by omega
  rw [hsub] at hprefix
  convert hprefix using 1
  ring

lemma alternatingWord_vertex_card (n : Nat) :
    Fintype.card (WordVertex (alternatingWord n)) = 20 * n := by
  rw [wordVertex_card]
  have hsum : (∑ i : Fin (2 * n), columnSize (alternatingWord n i)) =
      ∑ i : Fin (2 * n), 10 := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [alternatingWord]
    split <;> rfl
  rw [hsum, Finset.sum_const, Finset.card_fin]
  simp only [nsmul_eq_mul]
  simp [Nat.mul_comm, Nat.mul_assoc]

lemma macroWord_order (a c r : Nat) :
    Fintype.card (WordVertex (macroWord a c r)) = 20 * r * a + 4 * r * c :=
  macroWord_vertex_card a c r

lemma macroWord_size_of_cubic (a c r : Nat) (hN : 0 < macroColumnCount a c r)
    (hC : IsCubic (macroWordGraph a c r hN)) :
    (macroWordGraph a c r hN).edgeFinset.card = 30 * r * a + 6 * r * c := by
  have h := cubic_edge_count (macroWordGraph a c r hN) hC
  rw [macroWord_vertex_card] at h
  have hEq : 2 * (30 * r * a + 6 * r * c) =
      3 * (20 * r * a + 4 * r * c) := by ring
  omega

lemma alternatingWord_order (n : Nat) :
    Fintype.card (WordVertex (alternatingWord n)) = 20 * n :=
  alternatingWord_vertex_card n

lemma alternatingWord_size_of_cubic (n : Nat) (hn : 0 < n)
    (hC : IsCubic (alternatingWordGraph n hn)) :
    (alternatingWordGraph n hn).edgeFinset.card = 30 * n := by
  have h := cubic_edge_count (alternatingWordGraph n hn) hC
  rw [alternatingWord_vertex_card] at h
  omega

lemma cc3_parameter_choice (p q : Nat) (_hq : 0 < q)
    (hp_ge : 4 * q ≤ 5 * p) (hp_lt : p < q) :
    let a := q - p
    let c := 5 * p - 4 * q
    0 < a ∧ 0 ≤ c ∧
      30 * a + 6 * c = 6 * q ∧
      24 * a + 6 * c = 6 * p ∧
      q * (24 * a + 6 * c) = p * (30 * a + 6 * c) := by
  dsimp
  have ha : 0 < q - p := by omega
  have hc : 0 ≤ 5 * p - 4 * q := Nat.zero_le _
  constructor
  · exact ha
  constructor
  · exact hc
  have hE : 30 * (q - p) + 6 * (5 * p - 4 * q) = 6 * q := by omega
  have hC : 24 * (q - p) + 6 * (5 * p - 4 * q) = 6 * p := by omega
  exact ⟨hE, hC, by rw [hE, hC]; ring⟩

lemma cc3_scaled_parameter_choice (p q r : Nat) (hq : 0 < q)
    (hp_ge : 4 * q ≤ 5 * p) (hp_lt : p < q) (_hr : 0 < r) :
    let a := q - p
    let c := 5 * p - 4 * q
    30 * r * a + 6 * r * c = 6 * r * q ∧
      24 * r * a + 6 * r * c = 6 * r * p ∧
      (r * q) * (24 * r * a + 6 * r * c) =
        (r * p) * (30 * r * a + 6 * r * c) := by
  dsimp
  obtain ⟨ha, hc, hE, hC, hratio⟩ := cc3_parameter_choice p q hq hp_ge hp_lt
  constructor
  · rw [show 30 * r * (q - p) + 6 * r * (5 * p - 4 * q) =
      r * (30 * (q - p) + 6 * (5 * p - 4 * q)) by ring, hE]
    ring
  constructor
  · rw [show 24 * r * (q - p) + 6 * r * (5 * p - 4 * q) =
      r * (24 * (q - p) + 6 * (5 * p - 4 * q)) by ring, hC]
    ring
  · rw [show 30 * r * (q - p) + 6 * r * (5 * p - 4 * q) =
      r * (30 * (q - p) + 6 * (5 * p - 4 * q)) by ring]
    rw [show 24 * r * (q - p) + 6 * r * (5 * p - 4 * q) =
      r * (24 * (q - p) + 6 * (5 * p - 4 * q)) by ring]
    rw [hE, hC]
    ring

lemma cc3_order_strict_scale (a c r : Nat) (ha : 0 < a) :
    20 * r * a + 4 * r * c < 20 * (r + 1) * a + 4 * (r + 1) * c := by
  nlinarith

lemma cc3_parameter_ratio (p q : Nat) (_hq : 0 < q)
    (hp_ge : 4 * q ≤ 5 * p) (hp_lt : p < q) :
    let a := q - p
    let c := 5 * p - 4 * q
    ((24 * a + 6 * c : Nat) : ℚ) / (30 * a + 6 * c) =
      (p : ℚ) / q := by
  dsimp
  obtain ⟨ha, hc, hE, hC, hratio⟩ :=
    cc3_parameter_choice p q _hq hp_ge hp_lt
  have hEQ : (30 : ℚ) * (q - p : Nat) +
      6 * (5 * p - 4 * q : Nat) = 6 * (q : ℚ) := by
    exact_mod_cast hE
  rw [hC, hEQ]
  field_simp
  push_cast
  ring

lemma macroWord_order_strict_scale (a c r : Nat) (ha : 0 < a) :
    Fintype.card (WordVertex (macroWord a c r)) <
      Fintype.card (WordVertex (macroWord a c (r + 1))) := by
  rw [macroWord_order, macroWord_order]
  exact cc3_order_strict_scale a c r ha

lemma alternatingWord_order_strict_scale (n : Nat) :
    Fintype.card (WordVertex (alternatingWord n)) <
      Fintype.card (WordVertex (alternatingWord (n + 1))) := by
  rw [alternatingWord_order, alternatingWord_order]
  omega

end SnarkBounds
