module

public import SnarkBounds.DefectRatio.CC5Word
public import SnarkBounds.MatchingFamilies
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Colouring defect of `D(W)` and the `w^12` attaining construction (`lem:cc5defect`)

Formalizes Lemma 20 (`lem:cc5defect`) of `defect_ratio.tex`:
For every even-length word `W : Fin (2 * n) -> CC5Letter` with `1 <= n` (`[NeZero n]`):
1. Every 3-matching `(M0, M1, M2)` of `D(W)` pulls back to 3-matchings on each `P`- and `C`-block
   satisfying `2 * (|E(D(W))| - covered3Card D(W) M0 M1 M2) = sum_i dCost(i)`.
2. Telescoping `sum_i (longCount i - shortCount i) = 0` at every circular junction yields
   `maxCovered D(W) 3 <= |E(D(W))| - 3 * cc5CountP W`.
3. For any non-empty even word `w : Fin (2 * k) -> CC5Letter` (`1 <= k`), its 12-fold repetition
   `cc5Rep12 w` has exact colouring defect `3 * cc5CountP (cc5Rep12 w) = 36 * cc5CountP w`.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

/-! ## 1. Block vertex casts and edge maps -/

/-- Embed vertex `v : Fin 27` into a `P`-block `i` of `D(W)`. -/
def cc5VertP {n : Nat} {W : Fin (2 * n) → CC5Letter}
    (i : Fin (2 * n)) (hW : W i = .P) (v : Fin 27) : CC5WordVertex W :=
  ⟨i, Fin.cast (by rw [hW]; rfl) v⟩

/-- Embed vertex `v : Fin 5` into a `C`-block `i` of `D(W)`. -/
def cc5VertC {n : Nat} {W : Fin (2 * n) → CC5Letter}
    (i : Fin (2 * n)) (hW : W i = .C) (v : Fin 5) : CC5WordVertex W :=
  ⟨i, Fin.cast (by rw [hW]; rfl) v⟩

theorem cc5VertP_injective {n : Nat} {W : Fin (2 * n) → CC5Letter}
    (i : Fin (2 * n)) (hW : W i = .P) : Function.Injective (cc5VertP i hW) := by
  intro a b h
  exact Fin.ext (by have hv := congrArg (fun z : CC5WordVertex W => z.2.val) h; simpa [cc5VertP] using hv)

theorem cc5VertC_injective {n : Nat} {W : Fin (2 * n) → CC5Letter}
    (i : Fin (2 * n)) (hW : W i = .C) : Function.Injective (cc5VertC i hW) := by
  intro a b h
  exact Fin.ext (by have hv := congrArg (fun z : CC5WordVertex W => z.2.val) h; simpa [cc5VertC] using hv)

/-- Ambient circular junction edge `(i, right lane) -- (i + 1, left lane)`. -/
def cc5JunctionEdge {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) (lane : Fin 2) : Sym2 (CC5WordVertex W) :=
  s(⟨i, cc5Right (W i) lane⟩, ⟨i + 1, cc5Left (W (i + 1)) lane⟩)

/-- Ambient antipodal diagonal edge `(i, diag) -- (cc5Opp i, diag)`. -/
def cc5DiagEdge {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) : Sym2 (CC5WordVertex W) :=
  s(⟨i, cc5Diag (W i)⟩, ⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩)

/-- Ambient edge of `D(W)` corresponding to edge index `idx : EdgeIndexP` of `P`-block `i`. -/
def cc5EdgeP {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) (hW : W i = .P) (idx : EdgeIndexP) : Sym2 (CC5WordVertex W) :=
  if h : idx.val < 38 then
    let ab := pLinkEnds ⟨idx.val, h⟩
    s(cc5VertP i hW ab.1, cc5VertP i hW ab.2)
  else if idx.val = 38 then
    s(⟨i - 1, cc5Right (W (i - 1)) 0⟩, cc5VertP i hW 9)
  else if idx.val = 39 then
    s(⟨i - 1, cc5Right (W (i - 1)) 1⟩, cc5VertP i hW 23)
  else if idx.val = 40 then
    s(cc5VertP i hW 18, ⟨i + 1, cc5Left (W (i + 1)) 0⟩)
  else if idx.val = 41 then
    s(cc5VertP i hW 10, ⟨i + 1, cc5Left (W (i + 1)) 1⟩)
  else
    s(cc5VertP i hW 16, ⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩)

/-- Ambient edge of `D(W)` corresponding to edge index `idx : EdgeIndexC` of `C`-block `i`. -/
def cc5EdgeC {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) (hW : W i = .C) (idx : EdgeIndexC) : Sym2 (CC5WordVertex W) :=
  if h : idx.val < 5 then
    let ab := cLinkEnds ⟨idx.val, h⟩
    s(cc5VertC i hW ab.1, cc5VertC i hW ab.2)
  else if idx.val = 5 then
    s(⟨i - 1, cc5Right (W (i - 1)) 0⟩, cc5VertC i hW 0)
  else if idx.val = 6 then
    s(⟨i - 1, cc5Right (W (i - 1)) 1⟩, cc5VertC i hW 1)
  else if idx.val = 7 then
    s(cc5VertC i hW 2, ⟨i + 1, cc5Left (W (i + 1)) 0⟩)
  else if idx.val = 8 then
    s(cc5VertC i hW 4, ⟨i + 1, cc5Left (W (i + 1)) 1⟩)
  else
    s(cc5VertC i hW 3, ⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩)

private theorem cc5Pred_ne_self {n : Nat} [NeZero n] (i : Fin (2 * n)) :
    i - 1 ≠ i := by
  intro h
  exact cc5Succ_ne_self (i - 1) (by rw [sub_add_cancel]; exact h.symm)

theorem cc5VertP_cast_left {n : Nat} {W : Fin (2 * n) → CC5Letter}
    (i : Fin (2 * n)) (hW : W i = .P) (l : Fin 2) :
    (⟨i, cc5Left (W i) l⟩ : CC5WordVertex W) =
      cc5VertP i hW (cc5Left .P l) := by
  have hL : ∀ (L : CC5Letter) (h : L = .P),
      cc5Left L l = Fin.cast (by rw [h]) (cc5Left .P l) := by
    intro L h; subst h; rfl
  exact congrArg (Sigma.mk i) (hL (W i) hW)

theorem cc5VertP_cast_right {n : Nat} {W : Fin (2 * n) → CC5Letter}
    (i : Fin (2 * n)) (hW : W i = .P) (l : Fin 2) :
    (⟨i, cc5Right (W i) l⟩ : CC5WordVertex W) =
      cc5VertP i hW (cc5Right .P l) := by
  have hL : ∀ (L : CC5Letter) (h : L = .P),
      cc5Right L l = Fin.cast (by rw [h]) (cc5Right .P l) := by
    intro L h; subst h; rfl
  exact congrArg (Sigma.mk i) (hL (W i) hW)

theorem cc5VertP_cast_diag {n : Nat} {W : Fin (2 * n) → CC5Letter}
    (i : Fin (2 * n)) (hW : W i = .P) :
    (⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) =
      cc5VertP i hW (cc5Diag .P) := by
  have hL : ∀ (L : CC5Letter) (h : L = .P),
      cc5Diag L = Fin.cast (by rw [h]) (cc5Diag .P) := by
    intro L h; subst h; rfl
  exact congrArg (Sigma.mk i) (hL (W i) hW)

theorem cc5VertC_cast_left {n : Nat} {W : Fin (2 * n) → CC5Letter}
    (i : Fin (2 * n)) (hW : W i = .C) (l : Fin 2) :
    (⟨i, cc5Left (W i) l⟩ : CC5WordVertex W) =
      cc5VertC i hW (cc5Left .C l) := by
  have hL : ∀ (L : CC5Letter) (h : L = .C),
      cc5Left L l = Fin.cast (by rw [h]) (cc5Left .C l) := by
    intro L h; subst h; rfl
  exact congrArg (Sigma.mk i) (hL (W i) hW)

theorem cc5VertC_cast_right {n : Nat} {W : Fin (2 * n) → CC5Letter}
    (i : Fin (2 * n)) (hW : W i = .C) (l : Fin 2) :
    (⟨i, cc5Right (W i) l⟩ : CC5WordVertex W) =
      cc5VertC i hW (cc5Right .C l) := by
  have hL : ∀ (L : CC5Letter) (h : L = .C),
      cc5Right L l = Fin.cast (by rw [h]) (cc5Right .C l) := by
    intro L h; subst h; rfl
  exact congrArg (Sigma.mk i) (hL (W i) hW)

theorem cc5VertC_cast_diag {n : Nat} {W : Fin (2 * n) → CC5Letter}
    (i : Fin (2 * n)) (hW : W i = .C) :
    (⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) =
      cc5VertC i hW (cc5Diag .C) := by
  have hL : ∀ (L : CC5Letter) (h : L = .C),
      cc5Diag L = Fin.cast (by rw [h]) (cc5Diag .C) := by
    intro L h; subst h; rfl
  exact congrArg (Sigma.mk i) (hL (W i) hW)

private theorem pLinkAt_adj (k : Fin 38) : pGraph.Adj (pLinkEnds k).1 (pLinkEnds k).2 := by
  have he : (pLinkAt k).val ∈ pGraph.edgeFinset := (pLinkAt k).property
  exact SimpleGraph.mem_edgeFinset.mp he

private theorem cLinkAt_adj (k : Fin 5) : cGraph.Adj (cLinkEnds k).1 (cLinkEnds k).2 := by
  have he : (cLinkAt k).val ∈ cGraph.edgeFinset := (cLinkAt k).property
  exact SimpleGraph.mem_edgeFinset.mp he

private theorem cc5InternalRel_P {n : Nat} {W : Fin (2 * n) → CC5Letter}
    (i : Fin (2 * n)) (hW : W i = .P) (u v : Fin 27) (hadj : pGraph.Adj u v) :
    cc5InternalRel W (cc5VertP i hW u) (cc5VertP i hW v) := by
  refine ⟨rfl, ?_⟩
  have hL : ∀ (L : CC5Letter) (h : L = .P),
      (cc5PoleGraph L).Adj (Fin.cast (by rw [h]; rfl) u) (Fin.cast (by rw [h]; rfl) v) := by
    intro L h; subst h; exact hadj
  exact hL (W i) hW

private theorem cc5InternalRel_C {n : Nat} {W : Fin (2 * n) → CC5Letter}
    (i : Fin (2 * n)) (hW : W i = .C) (u v : Fin 5) (hadj : cGraph.Adj u v) :
    cc5InternalRel W (cc5VertC i hW u) (cc5VertC i hW v) := by
  refine ⟨rfl, ?_⟩
  have hL : ∀ (L : CC5Letter) (h : L = .C),
      (cc5PoleGraph L).Adj (Fin.cast (by rw [h]; rfl) u) (Fin.cast (by rw [h]; rfl) v) := by
    intro L h; subst h; exact hadj
  exact hL (W i) hW

theorem cc5JunctionEdge_mem_edgeFinset {n : Nat} [NeZero n]
    (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) (lane : Fin 2) :
    cc5JunctionEdge W i lane ∈ (cc5WordGraph W).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  exact (cc5WordGraph_adj_iff W _ _).mpr (Or.inr (Or.inl ⟨i, lane, Or.inl ⟨rfl, rfl⟩⟩))

theorem cc5DiagEdge_mem_edgeFinset {n : Nat} [NeZero n]
    (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) :
    cc5DiagEdge W i ∈ (cc5WordGraph W).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  exact (cc5WordGraph_adj_iff W _ _).mpr (Or.inr (Or.inr ⟨i, rfl, rfl⟩))

theorem cc5EdgeP_mem_edgeFinset {n : Nat} [NeZero n]
    (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) (hW : W i = .P) (idx : EdgeIndexP) :
    cc5EdgeP W i hW idx ∈ (cc5WordGraph W).edgeFinset := by
  unfold cc5EdgeP
  split_ifs with h h38 h39 h40 h41
  · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, cc5WordGraph_adj_iff]
    left
    exact cc5InternalRel_P i hW _ _ (pLinkAt_adj ⟨idx.val, h⟩)
  · rw [show (9 : Fin 27) = cc5Left .P 0 from rfl, ← cc5VertP_cast_left i hW 0]
    have hs : i - 1 + 1 = i := sub_add_cancel i 1
    have hje : s((⟨i - 1, cc5Right (W (i - 1)) 0⟩ : CC5WordVertex W), ⟨i, cc5Left (W i) 0⟩) =
        cc5JunctionEdge W (i - 1) 0 := by
      unfold cc5JunctionEdge
      exact congrArg (Sym2.mk _) ((fun b (hb : b = i) => by subst hb; rfl :
        ∀ b, b = i → (⟨b, cc5Left (W b) 0⟩ : CC5WordVertex W) = ⟨i, cc5Left (W i) 0⟩) (i - 1 + 1) hs).symm
    rw [hje]
    exact cc5JunctionEdge_mem_edgeFinset W (i - 1) 0
  · rw [show (23 : Fin 27) = cc5Left .P 1 from rfl, ← cc5VertP_cast_left i hW 1]
    have hs : i - 1 + 1 = i := sub_add_cancel i 1
    have hje : s((⟨i - 1, cc5Right (W (i - 1)) 1⟩ : CC5WordVertex W), ⟨i, cc5Left (W i) 1⟩) =
        cc5JunctionEdge W (i - 1) 1 := by
      unfold cc5JunctionEdge
      exact congrArg (Sym2.mk _) ((fun b (hb : b = i) => by subst hb; rfl :
        ∀ b, b = i → (⟨b, cc5Left (W b) 1⟩ : CC5WordVertex W) = ⟨i, cc5Left (W i) 1⟩) (i - 1 + 1) hs).symm
    rw [hje]
    exact cc5JunctionEdge_mem_edgeFinset W (i - 1) 1
  · rw [show (18 : Fin 27) = cc5Right .P 0 from rfl, ← cc5VertP_cast_right i hW 0]
    exact cc5JunctionEdge_mem_edgeFinset W i 0
  · rw [show (10 : Fin 27) = cc5Right .P 1 from rfl, ← cc5VertP_cast_right i hW 1]
    exact cc5JunctionEdge_mem_edgeFinset W i 1
  · rw [show (16 : Fin 27) = cc5Diag .P from rfl, ← cc5VertP_cast_diag i hW]
    exact cc5DiagEdge_mem_edgeFinset W i

theorem cc5EdgeC_mem_edgeFinset {n : Nat} [NeZero n]
    (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) (hW : W i = .C) (idx : EdgeIndexC) :
    cc5EdgeC W i hW idx ∈ (cc5WordGraph W).edgeFinset := by
  unfold cc5EdgeC
  split_ifs with h h5 h6 h7 h8
  · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, cc5WordGraph_adj_iff]
    left
    exact cc5InternalRel_C i hW _ _ (cLinkAt_adj ⟨idx.val, h⟩)
  · rw [show (0 : Fin 5) = cc5Left .C 0 from rfl, ← cc5VertC_cast_left i hW 0]
    have hs : i - 1 + 1 = i := sub_add_cancel i 1
    have hje : s((⟨i - 1, cc5Right (W (i - 1)) 0⟩ : CC5WordVertex W), ⟨i, cc5Left (W i) 0⟩) =
        cc5JunctionEdge W (i - 1) 0 := by
      unfold cc5JunctionEdge
      exact congrArg (Sym2.mk _) ((fun b (hb : b = i) => by subst hb; rfl :
        ∀ b, b = i → (⟨b, cc5Left (W b) 0⟩ : CC5WordVertex W) = ⟨i, cc5Left (W i) 0⟩) (i - 1 + 1) hs).symm
    rw [hje]
    exact cc5JunctionEdge_mem_edgeFinset W (i - 1) 0
  · rw [show (1 : Fin 5) = cc5Left .C 1 from rfl, ← cc5VertC_cast_left i hW 1]
    have hs : i - 1 + 1 = i := sub_add_cancel i 1
    have hje : s((⟨i - 1, cc5Right (W (i - 1)) 1⟩ : CC5WordVertex W), ⟨i, cc5Left (W i) 1⟩) =
        cc5JunctionEdge W (i - 1) 1 := by
      unfold cc5JunctionEdge
      exact congrArg (Sym2.mk _) ((fun b (hb : b = i) => by subst hb; rfl :
        ∀ b, b = i → (⟨b, cc5Left (W b) 1⟩ : CC5WordVertex W) = ⟨i, cc5Left (W i) 1⟩) (i - 1 + 1) hs).symm
    rw [hje]
    exact cc5JunctionEdge_mem_edgeFinset W (i - 1) 1
  · rw [show (2 : Fin 5) = cc5Right .C 0 from rfl, ← cc5VertC_cast_right i hW 0]
    exact cc5JunctionEdge_mem_edgeFinset W i 0
  · rw [show (4 : Fin 5) = cc5Right .C 1 from rfl, ← cc5VertC_cast_right i hW 1]
    exact cc5JunctionEdge_mem_edgeFinset W i 1
  · rw [show (3 : Fin 5) = cc5Diag .C from rfl, ← cc5VertC_cast_diag i hW]
    exact cc5DiagEdge_mem_edgeFinset W i

private theorem cc5VertP_ne_other {n : Nat} {W : Fin (2 * n) → CC5Letter}
    {i j : Fin (2 * n)} (hij : j ≠ i) (hW : W i = .P) (v : Fin 27) (u : Fin (cc5PoleSize (W j))) :
    cc5VertP i hW v ≠ ⟨j, u⟩ := by
  intro h
  exact hij (congrArg (fun z : CC5WordVertex W => z.1) h).symm

private theorem cc5VertC_ne_other {n : Nat} {W : Fin (2 * n) → CC5Letter}
    {i j : Fin (2 * n)} (hij : j ≠ i) (hW : W i = .C) (v : Fin 5) (u : Fin (cc5PoleSize (W j))) :
    cc5VertC i hW v ≠ ⟨j, u⟩ := by
  intro h
  exact hij (congrArg (fun z : CC5WordVertex W => z.1) h).symm

theorem cc5EdgeP_mem_iff_incident {n : Nat} [NeZero n]
    (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) (hW : W i = .P)
    (v : Fin 27) (idx : EdgeIndexP) :
    cc5VertP i hW v ∈ cc5EdgeP W i hW idx ↔ pIncidentB v idx = true := by
  unfold cc5EdgeP pIncidentB
  split_ifs with h h38 h39 h40 h41
  · simp only [pLinkAt, Sym2.mem_iff, decide_eq_true_eq]
    constructor
    · rintro (he | he)
      · left; exact cc5VertP_injective i hW he
      · right; exact cc5VertP_injective i hW he
    · intro hv
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · have hpred : i - 1 ≠ i := cc5Pred_ne_self i
    simp only [Sym2.mem_iff, decide_eq_true_eq]
    have hx : idx.val - 38 = 0 := by omega
    have h5 : (⟨idx.val - 38, by omega⟩ : Fin 5) = 0 := Fin.ext hx
    constructor
    · rintro (he | he)
      · exact False.elim (cc5VertP_ne_other hpred hW v _ he)
      · rw [h5]; exact cc5VertP_injective i hW he
    · intro hv
      right
      rw [h5, pDanglingVert] at hv
      rw [hv]
  · have hpred : i - 1 ≠ i := cc5Pred_ne_self i
    simp only [Sym2.mem_iff, decide_eq_true_eq]
    have hx : idx.val - 38 = 1 := by omega
    have h5 : (⟨idx.val - 38, by omega⟩ : Fin 5) = 1 := Fin.ext hx
    constructor
    · rintro (he | he)
      · exact False.elim (cc5VertP_ne_other hpred hW v _ he)
      · rw [h5]; exact cc5VertP_injective i hW he
    · intro hv
      right
      rw [h5, pDanglingVert] at hv
      rw [hv]
  · have hsucc : i + 1 ≠ i := cc5Succ_ne_self i
    simp only [Sym2.mem_iff, decide_eq_true_eq]
    have hx : idx.val - 38 = 2 := by omega
    have h5 : (⟨idx.val - 38, by omega⟩ : Fin 5) = 2 := Fin.ext hx
    constructor
    · rintro (he | he)
      · rw [h5]; exact cc5VertP_injective i hW he
      · exact False.elim (cc5VertP_ne_other hsucc hW v _ he)
    · intro hv
      left
      rw [h5, pDanglingVert] at hv
      rw [hv]
  · have hsucc : i + 1 ≠ i := cc5Succ_ne_self i
    simp only [Sym2.mem_iff, decide_eq_true_eq]
    have hx : idx.val - 38 = 3 := by omega
    have h5 : (⟨idx.val - 38, by omega⟩ : Fin 5) = 3 := Fin.ext hx
    constructor
    · rintro (he | he)
      · rw [h5]; exact cc5VertP_injective i hW he
      · exact False.elim (cc5VertP_ne_other hsucc hW v _ he)
    · intro hv
      left
      rw [h5, pDanglingVert] at hv
      rw [hv]
  · have hopp : cc5Opp i ≠ i := cc5Opp_ne_self i
    simp only [Sym2.mem_iff, decide_eq_true_eq]
    have hx : idx.val - 38 = 4 := by omega
    have h5 : (⟨idx.val - 38, by omega⟩ : Fin 5) = 4 := Fin.ext hx
    constructor
    · rintro (he | he)
      · rw [h5]; exact cc5VertP_injective i hW he
      · exact False.elim (cc5VertP_ne_other hopp hW v _ he)
    · intro hv
      left
      rw [h5, pDanglingVert] at hv
      rw [hv]

theorem cc5EdgeC_mem_iff_incident {n : Nat} [NeZero n]
    (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) (hW : W i = .C)
    (v : Fin 5) (idx : EdgeIndexC) :
    cc5VertC i hW v ∈ cc5EdgeC W i hW idx ↔ cIncidentB v idx = true := by
  unfold cc5EdgeC cIncidentB
  split_ifs with h h5 h6 h7 h8
  · simp only [cLinkAt, Sym2.mem_iff, decide_eq_true_eq]
    constructor
    · rintro (he | he)
      · left; exact cc5VertC_injective i hW he
      · right; exact cc5VertC_injective i hW he
    · intro hv
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · have hpred : i - 1 ≠ i := cc5Pred_ne_self i
    simp only [Sym2.mem_iff, decide_eq_true_eq]
    have hx : idx.val - 5 = 0 := by omega
    have h5' : (⟨idx.val - 5, by omega⟩ : Fin 5) = 0 := Fin.ext hx
    constructor
    · rintro (he | he)
      · exact False.elim (cc5VertC_ne_other hpred hW v _ he)
      · rw [h5']; exact cc5VertC_injective i hW he
    · intro hv
      right
      rw [h5', cDanglingVert] at hv
      rw [hv]
  · have hpred : i - 1 ≠ i := cc5Pred_ne_self i
    simp only [Sym2.mem_iff, decide_eq_true_eq]
    have hx : idx.val - 5 = 1 := by omega
    have h5' : (⟨idx.val - 5, by omega⟩ : Fin 5) = 1 := Fin.ext hx
    constructor
    · rintro (he | he)
      · exact False.elim (cc5VertC_ne_other hpred hW v _ he)
      · rw [h5']; exact cc5VertC_injective i hW he
    · intro hv
      right
      rw [h5', cDanglingVert] at hv
      rw [hv]
  · have hsucc : i + 1 ≠ i := cc5Succ_ne_self i
    simp only [Sym2.mem_iff, decide_eq_true_eq]
    have hx : idx.val - 5 = 2 := by omega
    have h5' : (⟨idx.val - 5, by omega⟩ : Fin 5) = 2 := Fin.ext hx
    constructor
    · rintro (he | he)
      · rw [h5']; exact cc5VertC_injective i hW he
      · exact False.elim (cc5VertC_ne_other hsucc hW v _ he)
    · intro hv
      left
      rw [h5', cDanglingVert] at hv
      rw [hv]
  · have hsucc : i + 1 ≠ i := cc5Succ_ne_self i
    simp only [Sym2.mem_iff, decide_eq_true_eq]
    have hx : idx.val - 5 = 3 := by omega
    have h5' : (⟨idx.val - 5, by omega⟩ : Fin 5) = 3 := Fin.ext hx
    constructor
    · rintro (he | he)
      · rw [h5']; exact cc5VertC_injective i hW he
      · exact False.elim (cc5VertC_ne_other hsucc hW v _ he)
    · intro hv
      left
      rw [h5', cDanglingVert] at hv
      rw [hv]
  · have hopp : cc5Opp i ≠ i := cc5Opp_ne_self i
    simp only [Sym2.mem_iff, decide_eq_true_eq]
    have hx : idx.val - 5 = 4 := by omega
    have h5' : (⟨idx.val - 5, by omega⟩ : Fin 5) = 4 := Fin.ext hx
    constructor
    · rintro (he | he)
      · rw [h5']; exact cc5VertC_injective i hW he
      · exact False.elim (cc5VertC_ne_other hopp hW v _ he)
    · intro hv
      left
      rw [h5', cDanglingVert] at hv
      rw [hv]

theorem sum_fin5_nat (g : Fin 5 → Nat) :
    (∑ d : Fin 5, g d) = g 0 + g 1 + g 2 + g 3 + g 4 := by
  rw [show (univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

theorem sum_fin2_nat (g : Fin 2 → Nat) :
    g 0 + g 1 = ∑ d : Fin 2, g d := by
  rw [show (univ : Finset (Fin 2)) = {0, 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem pDangling_inj : ∀ ka kb : Fin 5,
    pIncidentB (pDanglingVert kb) ⟨38 + ka.val, by have := ka.isLt; omega⟩ = true → ka = kb := by
  decide

private theorem cDangling_inj : ∀ ka kb : Fin 5,
    cIncidentB (cDanglingVert kb) ⟨5 + ka.val, by have := ka.isLt; omega⟩ = true → ka = kb := by
  decide

theorem cc5EdgeP_injective {n : Nat} [NeZero n]
    (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) (hW : W i = .P) :
    Function.Injective (cc5EdgeP W i hW) := by
  intro a b hab
  have hpred : i - 1 ≠ i := cc5Pred_ne_self i
  have hsucc : i + 1 ≠ i := cc5Succ_ne_self i
  have hopp : cc5Opp i ≠ i := cc5Opp_ne_self i
  by_cases ha : a.val < 38 <;> by_cases hb : b.val < 38
  · have ha_def : cc5EdgeP W i hW a =
        s(cc5VertP i hW (pLinkEnds ⟨a.val, ha⟩).1, cc5VertP i hW (pLinkEnds ⟨a.val, ha⟩).2) := by
      simp [cc5EdgeP, ha]
    have hb_def : cc5EdgeP W i hW b =
        s(cc5VertP i hW (pLinkEnds ⟨b.val, hb⟩).1, cc5VertP i hW (pLinkEnds ⟨b.val, hb⟩).2) := by
      simp [cc5EdgeP, hb]
    have hmap : Sym2.map (cc5VertP i hW) (pLinkAt ⟨a.val, ha⟩).val =
        Sym2.map (cc5VertP i hW) (pLinkAt ⟨b.val, hb⟩).val := by
      simpa only [pLinkAt, Sym2.map_mk] using (ha_def.symm.trans (hab.trans hb_def))
    have hval : (pLinkAt ⟨a.val, ha⟩).val = (pLinkAt ⟨b.val, hb⟩).val :=
      Sym2.map.injective (cc5VertP_injective i hW) hmap
    have hk := pLinkAt_bijective.injective (Subtype.ext hval)
    exact Fin.ext (by simpa using congrArg Fin.val hk)
  · exfalso
    have hmem : ∀ v ∈ cc5EdgeP W i hW a, v.1 = i := by
      simp only [cc5EdgeP, ha, ↓reduceDIte, Sym2.mem_iff]
      rintro v (rfl | rfl) <;> rfl
    have hex : ∃ v ∈ cc5EdgeP W i hW b, v.1 ≠ i := by
      simp only [cc5EdgeP, hb, ↓reduceDIte]
      split_ifs <;>
        [exact ⟨_, Sym2.mem_mk_left _ _, hpred⟩;
         exact ⟨_, Sym2.mem_mk_left _ _, hpred⟩;
         exact ⟨_, Sym2.mem_mk_right _ _, hsucc⟩;
         exact ⟨_, Sym2.mem_mk_right _ _, hsucc⟩;
         exact ⟨_, Sym2.mem_mk_right _ _, hopp⟩]
    obtain ⟨v, hv, hne⟩ := hex
    exact hne (hmem v (hab ▸ hv))
  · exfalso
    have hmem : ∀ v ∈ cc5EdgeP W i hW b, v.1 = i := by
      simp only [cc5EdgeP, hb, ↓reduceDIte, Sym2.mem_iff]
      rintro v (rfl | rfl) <;> rfl
    have hex : ∃ v ∈ cc5EdgeP W i hW a, v.1 ≠ i := by
      simp only [cc5EdgeP, ha, ↓reduceDIte]
      split_ifs <;>
        [exact ⟨_, Sym2.mem_mk_left _ _, hpred⟩;
         exact ⟨_, Sym2.mem_mk_left _ _, hpred⟩;
         exact ⟨_, Sym2.mem_mk_right _ _, hsucc⟩;
         exact ⟨_, Sym2.mem_mk_right _ _, hsucc⟩;
         exact ⟨_, Sym2.mem_mk_right _ _, hopp⟩]
    obtain ⟨v, hv, hne⟩ := hex
    exact hne (hmem v (hab.symm ▸ hv))
  · have hinc : cc5VertP i hW (pDanglingVert ⟨b.val - 38, by omega⟩) ∈ cc5EdgeP W i hW a := by
      rw [hab, cc5EdgeP_mem_iff_incident]
      unfold pIncidentB
      simp [hb]
    rw [cc5EdgeP_mem_iff_incident] at hinc
    have ha43 := a.isLt
    have hb43 := b.isLt
    have hka : (⟨38 + (a.val - 38), by omega⟩ : EdgeIndexP) = a := Fin.ext (by dsimp; omega)
    have hinc' : pIncidentB (pDanglingVert ⟨b.val - 38, by omega⟩) ⟨38 + (a.val - 38), by omega⟩ = true := by
      simpa only [hka] using hinc
    have heq := congrArg Fin.val (pDangling_inj ⟨a.val - 38, by omega⟩ ⟨b.val - 38, by omega⟩ hinc')
    dsimp at heq
    exact Fin.ext (by omega)

theorem cc5EdgeC_injective {n : Nat} [NeZero n]
    (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) (hW : W i = .C) :
    Function.Injective (cc5EdgeC W i hW) := by
  intro a b hab
  have hpred : i - 1 ≠ i := cc5Pred_ne_self i
  have hsucc : i + 1 ≠ i := cc5Succ_ne_self i
  have hopp : cc5Opp i ≠ i := cc5Opp_ne_self i
  by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5
  · have ha_def : cc5EdgeC W i hW a =
        s(cc5VertC i hW (cLinkEnds ⟨a.val, ha⟩).1, cc5VertC i hW (cLinkEnds ⟨a.val, ha⟩).2) := by
      simp [cc5EdgeC, ha]
    have hb_def : cc5EdgeC W i hW b =
        s(cc5VertC i hW (cLinkEnds ⟨b.val, hb⟩).1, cc5VertC i hW (cLinkEnds ⟨b.val, hb⟩).2) := by
      simp [cc5EdgeC, hb]
    have hmap : Sym2.map (cc5VertC i hW) (cLinkAt ⟨a.val, ha⟩).val =
        Sym2.map (cc5VertC i hW) (cLinkAt ⟨b.val, hb⟩).val := by
      simpa only [cLinkAt, Sym2.map_mk] using (ha_def.symm.trans (hab.trans hb_def))
    have hval : (cLinkAt ⟨a.val, ha⟩).val = (cLinkAt ⟨b.val, hb⟩).val :=
      Sym2.map.injective (cc5VertC_injective i hW) hmap
    have hk := cLinkAt_bijective.injective (Subtype.ext hval)
    exact Fin.ext (by simpa using congrArg Fin.val hk)
  · exfalso
    have hmem : ∀ v ∈ cc5EdgeC W i hW a, v.1 = i := by
      simp only [cc5EdgeC, ha, ↓reduceDIte, Sym2.mem_iff]
      rintro v (rfl | rfl) <;> rfl
    have hex : ∃ v ∈ cc5EdgeC W i hW b, v.1 ≠ i := by
      simp only [cc5EdgeC, hb, ↓reduceDIte]
      split_ifs <;>
        [exact ⟨_, Sym2.mem_mk_left _ _, hpred⟩;
         exact ⟨_, Sym2.mem_mk_left _ _, hpred⟩;
         exact ⟨_, Sym2.mem_mk_right _ _, hsucc⟩;
         exact ⟨_, Sym2.mem_mk_right _ _, hsucc⟩;
         exact ⟨_, Sym2.mem_mk_right _ _, hopp⟩]
    obtain ⟨v, hv, hne⟩ := hex
    exact hne (hmem v (hab ▸ hv))
  · exfalso
    have hmem : ∀ v ∈ cc5EdgeC W i hW b, v.1 = i := by
      simp only [cc5EdgeC, hb, ↓reduceDIte, Sym2.mem_iff]
      rintro v (rfl | rfl) <;> rfl
    have hex : ∃ v ∈ cc5EdgeC W i hW a, v.1 ≠ i := by
      simp only [cc5EdgeC, ha, ↓reduceDIte]
      split_ifs <;>
        [exact ⟨_, Sym2.mem_mk_left _ _, hpred⟩;
         exact ⟨_, Sym2.mem_mk_left _ _, hpred⟩;
         exact ⟨_, Sym2.mem_mk_right _ _, hsucc⟩;
         exact ⟨_, Sym2.mem_mk_right _ _, hsucc⟩;
         exact ⟨_, Sym2.mem_mk_right _ _, hopp⟩]
    obtain ⟨v, hv, hne⟩ := hex
    exact hne (hmem v (hab.symm ▸ hv))
  · have hinc : cc5VertC i hW (cDanglingVert ⟨b.val - 5, by omega⟩) ∈ cc5EdgeC W i hW a := by
      rw [hab, cc5EdgeC_mem_iff_incident]
      unfold cIncidentB
      simp [hb]
    rw [cc5EdgeC_mem_iff_incident] at hinc
    have ha10 := a.isLt
    have hb10 := b.isLt
    have hka : (⟨5 + (a.val - 5), by omega⟩ : EdgeIndexC) = a := Fin.ext (by dsimp; omega)
    have hinc' : cIncidentB (cDanglingVert ⟨b.val - 5, by omega⟩) ⟨5 + (a.val - 5), by omega⟩ = true := by
      simpa only [hka] using hinc
    have heq := congrArg Fin.val (cDangling_inj ⟨a.val - 5, by omega⟩ ⟨b.val - 5, by omega⟩ hinc')
    dsimp at heq
    exact Fin.ext (by omega)

theorem cc5PoleGraph_adj_P (v : Fin 27) (L : CC5Letter) (h : L = .P)
    (u : Fin (cc5PoleSize L)) (hadj : (cc5PoleGraph L).Adj (Fin.cast (by rw [h]; rfl) v) u) :
    ∃ u' : Fin 27, u = Fin.cast (by rw [h]; rfl) u' ∧ pGraph.Adj v u' := by
  subst h; exact ⟨u, rfl, hadj⟩

theorem cc5PoleGraph_adj_C (v : Fin 5) (L : CC5Letter) (h : L = .C)
    (u : Fin (cc5PoleSize L)) (hadj : (cc5PoleGraph L).Adj (Fin.cast (by rw [h]; rfl) v) u) :
    ∃ u' : Fin 5, u = Fin.cast (by rw [h]; rfl) u' ∧ cGraph.Adj v u' := by
  subst h; exact ⟨u, rfl, hadj⟩

theorem cc5_right_eq_of_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    {k i : Fin (2 * n)} (hk : k = i) (lane : Fin 2) (y : CC5WordVertex W)
    (hy : (⟨k + 1, cc5Left (W (k + 1)) lane⟩ : CC5WordVertex W) = y) :
    (⟨k, cc5Right (W k) lane⟩ : CC5WordVertex W) = ⟨i, cc5Right (W i) lane⟩ ∧
      y = ⟨i + 1, cc5Left (W (i + 1)) lane⟩ := by
  subst hk; exact ⟨rfl, hy.symm⟩

theorem cc5_left_eq_of_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    {k i : Fin (2 * n)} (hki : k = i - 1) (lane : Fin 2) (y : CC5WordVertex W)
    (hy : (⟨k, cc5Right (W k) lane⟩ : CC5WordVertex W) = y) :
    (⟨k + 1, cc5Left (W (k + 1)) lane⟩ : CC5WordVertex W) = ⟨i, cc5Left (W i) lane⟩ ∧
      y = ⟨i - 1, cc5Right (W (i - 1)) lane⟩ := by
  subst hki
  have hs : i - 1 + 1 = i := sub_add_cancel i 1
  exact ⟨(fun b (hb : b = i) => by subst hb; rfl :
    ∀ b, b = i → (⟨b, cc5Left (W b) lane⟩ : CC5WordVertex W) = ⟨i, cc5Left (W i) lane⟩) (i - 1 + 1) hs, hy.symm⟩

theorem cc5_diag_eq_of_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    {k i : Fin (2 * n)} (hk : k = i) (y : CC5WordVertex W)
    (hy : (⟨cc5Opp k, cc5Diag (W (cc5Opp k))⟩ : CC5WordVertex W) = y) :
    (⟨k, cc5Diag (W k)⟩ : CC5WordVertex W) = ⟨i, cc5Diag (W i)⟩ ∧
      y = ⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ := by
  subst hk; exact ⟨rfl, hy.symm⟩

theorem cc5_exists_edgeP_of_adj {n : Nat} [NeZero n]
    (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) (hW : W i = .P)
    (v : Fin 27) (y : CC5WordVertex W)
    (hadj : (cc5WordGraph W).Adj (cc5VertP i hW v) y) :
    ∃ idx : EdgeIndexP, cc5EdgeP W i hW idx = s(cc5VertP i hW v, y) := by
  rw [cc5WordGraph_adj_iff] at hadj
  rcases hadj with ⟨h1, hadj_int⟩ | ⟨k, lane, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ | ⟨k, hx, hy⟩
  · rcases y with ⟨j, u⟩
    dsimp at h1 hadj_int
    subst h1
    obtain ⟨u', hu', hadjP⟩ := cc5PoleGraph_adj_P v (W i) hW u hadj_int
    have he : s(v, u') ∈ pGraph.edgeFinset := pGraph.mem_edgeFinset.mpr hadjP
    obtain ⟨k, hk⟩ := pLinkAt_bijective.surjective ⟨s(v, u'), he⟩
    refine ⟨⟨k.val, by omega⟩, ?_⟩
    simp only [cc5EdgeP, k.isLt, ↓reduceDIte]
    have hval : s((pLinkEnds k).1, (pLinkEnds k).2) = s(v, u') := congrArg Subtype.val hk
    have hmap := congrArg (Sym2.map (cc5VertP i hW)) hval
    have hy' : (⟨(cc5VertP i hW v).1, u⟩ : CC5WordVertex W) = cc5VertP i hW u' := by
      change (⟨i, u⟩ : CC5WordVertex W) = cc5VertP i hW u'
      rw [hu']; rfl
    rw [hy']
    simpa only [Sym2.map_mk] using hmap
  · have hk : k = i := (congrArg (fun z : CC5WordVertex W => z.1) hx).symm
    obtain ⟨hxk, hy'⟩ := cc5_right_eq_of_eq W hk lane y hy.symm
    have hv_eq : v = cc5Right .P lane := by
      apply cc5VertP_injective i hW
      rw [← cc5VertP_cast_right i hW lane]
      exact hx.trans hxk
    subst hv_eq
    fin_cases lane
    · refine ⟨40, ?_⟩
      simp only [cc5EdgeP, show ((40 : EdgeIndexP) : Nat) = 40 from rfl,
        show ¬ (40 : Nat) < 38 by decide, show (40 : Nat) ≠ 38 by decide,
        show (40 : Nat) ≠ 39 by decide, ↓reduceDIte, ↓reduceIte]
      rw [hy']; rfl
    · refine ⟨41, ?_⟩
      simp only [cc5EdgeP, show ((41 : EdgeIndexP) : Nat) = 41 from rfl,
        show ¬ (41 : Nat) < 38 by decide, show (41 : Nat) ≠ 38 by decide,
        show (41 : Nat) ≠ 39 by decide, show (41 : Nat) ≠ 40 by decide, ↓reduceDIte, ↓reduceIte]
      rw [hy']; rfl
  · have hk0 : k + 1 = i := (congrArg (fun z : CC5WordVertex W => z.1) hx).symm
    have hki : k = i - 1 := eq_sub_of_add_eq hk0
    obtain ⟨hxk, hy'⟩ := cc5_left_eq_of_eq W hki lane y hy.symm
    have hv_eq : v = cc5Left .P lane := by
      apply cc5VertP_injective i hW
      rw [← cc5VertP_cast_left i hW lane]
      exact hx.trans hxk
    subst hv_eq
    fin_cases lane
    · refine ⟨38, ?_⟩
      rw [Sym2.eq_swap, hy']
      simp only [cc5EdgeP, show ((38 : EdgeIndexP) : Nat) = 38 from rfl,
        show ¬ (38 : Nat) < 38 by decide, ↓reduceDIte, ↓reduceIte]
      rfl
    · refine ⟨39, ?_⟩
      rw [Sym2.eq_swap, hy']
      simp only [cc5EdgeP, show ((39 : EdgeIndexP) : Nat) = 39 from rfl,
        show ¬ (39 : Nat) < 38 by decide, show (39 : Nat) ≠ 38 by decide, ↓reduceDIte, ↓reduceIte]
      rfl
  · have hk : k = i := (congrArg (fun z : CC5WordVertex W => z.1) hx).symm
    obtain ⟨hxk, hy'⟩ := cc5_diag_eq_of_eq W hk y hy.symm
    have hv_eq : v = cc5Diag .P := by
      apply cc5VertP_injective i hW
      rw [← cc5VertP_cast_diag i hW]
      exact hx.trans hxk
    subst hv_eq
    refine ⟨42, ?_⟩
    rw [hy']
    simp only [cc5EdgeP, show ((42 : EdgeIndexP) : Nat) = 42 from rfl,
      show ¬ (42 : Nat) < 38 by decide, show (42 : Nat) ≠ 38 by decide,
      show (42 : Nat) ≠ 39 by decide, show (42 : Nat) ≠ 40 by decide,
      show (42 : Nat) ≠ 41 by decide, ↓reduceDIte, ↓reduceIte]
    rfl

theorem cc5_exists_edgeC_of_adj {n : Nat} [NeZero n]
    (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) (hW : W i = .C)
    (v : Fin 5) (y : CC5WordVertex W)
    (hadj : (cc5WordGraph W).Adj (cc5VertC i hW v) y) :
    ∃ idx : EdgeIndexC, cc5EdgeC W i hW idx = s(cc5VertC i hW v, y) := by
  rw [cc5WordGraph_adj_iff] at hadj
  rcases hadj with ⟨h1, hadj_int⟩ | ⟨k, lane, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ | ⟨k, hx, hy⟩
  · rcases y with ⟨j, u⟩
    dsimp at h1 hadj_int
    subst h1
    obtain ⟨u', hu', hadjC⟩ := cc5PoleGraph_adj_C v (W i) hW u hadj_int
    have he : s(v, u') ∈ cGraph.edgeFinset := cGraph.mem_edgeFinset.mpr hadjC
    obtain ⟨k, hk⟩ := cLinkAt_bijective.surjective ⟨s(v, u'), he⟩
    refine ⟨⟨k.val, by omega⟩, ?_⟩
    simp only [cc5EdgeC, k.isLt, ↓reduceDIte]
    have hval : s((cLinkEnds k).1, (cLinkEnds k).2) = s(v, u') := congrArg Subtype.val hk
    have hmap := congrArg (Sym2.map (cc5VertC i hW)) hval
    have hy' : (⟨(cc5VertC i hW v).1, u⟩ : CC5WordVertex W) = cc5VertC i hW u' := by
      change (⟨i, u⟩ : CC5WordVertex W) = cc5VertC i hW u'
      rw [hu']; rfl
    rw [hy']
    simpa only [Sym2.map_mk] using hmap
  · have hk : k = i := (congrArg (fun z : CC5WordVertex W => z.1) hx).symm
    obtain ⟨hxk, hy'⟩ := cc5_right_eq_of_eq W hk lane y hy.symm
    have hv_eq : v = cc5Right .C lane := by
      apply cc5VertC_injective i hW
      rw [← cc5VertC_cast_right i hW lane]
      exact hx.trans hxk
    subst hv_eq
    fin_cases lane
    · refine ⟨7, ?_⟩
      simp only [cc5EdgeC, show ((7 : EdgeIndexC) : Nat) = 7 from rfl,
        show ¬ (7 : Nat) < 5 by decide, show (7 : Nat) ≠ 5 by decide,
        show (7 : Nat) ≠ 6 by decide, ↓reduceDIte, ↓reduceIte]
      rw [hy']; rfl
    · refine ⟨8, ?_⟩
      simp only [cc5EdgeC, show ((8 : EdgeIndexC) : Nat) = 8 from rfl,
        show ¬ (8 : Nat) < 5 by decide, show (8 : Nat) ≠ 5 by decide,
        show (8 : Nat) ≠ 6 by decide, show (8 : Nat) ≠ 7 by decide, ↓reduceDIte, ↓reduceIte]
      rw [hy']; rfl
  · have hk0 : k + 1 = i := (congrArg (fun z : CC5WordVertex W => z.1) hx).symm
    have hki : k = i - 1 := eq_sub_of_add_eq hk0
    obtain ⟨hxk, hy'⟩ := cc5_left_eq_of_eq W hki lane y hy.symm
    have hv_eq : v = cc5Left .C lane := by
      apply cc5VertC_injective i hW
      rw [← cc5VertC_cast_left i hW lane]
      exact hx.trans hxk
    subst hv_eq
    fin_cases lane
    · refine ⟨5, ?_⟩
      rw [Sym2.eq_swap, hy']
      simp only [cc5EdgeC, show ((5 : EdgeIndexC) : Nat) = 5 from rfl,
        show ¬ (5 : Nat) < 5 by decide, ↓reduceDIte, ↓reduceIte]
      rfl
    · refine ⟨6, ?_⟩
      rw [Sym2.eq_swap, hy']
      simp only [cc5EdgeC, show ((6 : EdgeIndexC) : Nat) = 6 from rfl,
        show ¬ (6 : Nat) < 5 by decide, show (6 : Nat) ≠ 5 by decide, ↓reduceDIte, ↓reduceIte]
      rfl
  · have hk : k = i := (congrArg (fun z : CC5WordVertex W => z.1) hx).symm
    obtain ⟨hxk, hy'⟩ := cc5_diag_eq_of_eq W hk y hy.symm
    have hv_eq : v = cc5Diag .C := by
      apply cc5VertC_injective i hW
      rw [← cc5VertC_cast_diag i hW]
      exact hx.trans hxk
    subst hv_eq
    refine ⟨9, ?_⟩
    rw [hy']
    simp only [cc5EdgeC, show ((9 : EdgeIndexC) : Nat) = 9 from rfl,
      show ¬ (9 : Nat) < 5 by decide, show (9 : Nat) ≠ 5 by decide,
      show (9 : Nat) ≠ 6 by decide, show (9 : Nat) ≠ 7 by decide,
      show (9 : Nat) ≠ 8 by decide, ↓reduceDIte, ↓reduceIte]
    rfl

/-! ## 2. Pullbacks of perfect matchings of `D(W)` -/

/-- Pullback of a perfect matching `M` of `D(W)` to `P`-block `i`. -/
def pullPM_P {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .P) : Finset EdgeIndexP :=
  univ.filter fun idx => cc5EdgeP W i hW idx ∈ M.val

/-- Pullback of a perfect matching `M` of `D(W)` to `C`-block `i`. -/
def pullPM_C {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .C) : Finset EdgeIndexC :=
  univ.filter fun idx => cc5EdgeC W i hW idx ∈ M.val

theorem sym2_mem_exists_other {α : Type*} {a : α} {e : Sym2 α} (ha : a ∈ e) :
    ∃ b : α, e = s(a, b) := by
  obtain ⟨u, w, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
  rcases Sym2.mem_iff.mp ha with rfl | rfl
  · exact ⟨w, rfl⟩
  · exact ⟨u, Sym2.eq_swap⟩

theorem pullPM_P_isPerfectMatching {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .P) :
    IsPerfectMatchingP (pullPM_P W M i hW) := by
  intro v
  have hbij : ((pullPM_P W M i hW).filter fun idx => pIncidentB v idx = true).card =
      (M.val.filter fun e => cc5VertP i hW v ∈ e).card := by
    apply Finset.card_bij (fun idx _ => cc5EdgeP W i hW idx)
    · intro idx hidx
      simp only [Finset.mem_filter, pullPM_P, Finset.mem_univ, true_and] at hidx
      exact Finset.mem_filter.mpr ⟨hidx.1, (cc5EdgeP_mem_iff_incident W i hW v idx).mpr hidx.2⟩
    · intro a _ b _ hab
      exact cc5EdgeP_injective W i hW hab
    · intro e he
      simp only [Finset.mem_filter] at he
      have hadj_e := (cc5WordGraph W).mem_edgeFinset.mp (M.property.1 he.1)
      obtain ⟨y, hy⟩ := sym2_mem_exists_other he.2
      have hadj : (cc5WordGraph W).Adj (cc5VertP i hW v) y := by
        rw [← SimpleGraph.mem_edgeSet, ← hy]
        exact hadj_e
      obtain ⟨idx, hidx⟩ := cc5_exists_edgeP_of_adj W i hW v y hadj
      refine ⟨idx, ?_, hidx.trans hy.symm⟩
      simp only [Finset.mem_filter, pullPM_P, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [hidx, ← hy]; exact he.1
      · rw [← cc5EdgeP_mem_iff_incident W i hW v idx, hidx, ← hy]
        exact he.2
  rw [hbij]
  exact M.property.2 (cc5VertP i hW v)

theorem pullPM_C_isPerfectMatching {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .C) :
    IsPerfectMatchingC (pullPM_C W M i hW) := by
  intro v
  have hbij : ((pullPM_C W M i hW).filter fun idx => cIncidentB v idx = true).card =
      (M.val.filter fun e => cc5VertC i hW v ∈ e).card := by
    apply Finset.card_bij (fun idx _ => cc5EdgeC W i hW idx)
    · intro idx hidx
      simp only [Finset.mem_filter, pullPM_C, Finset.mem_univ, true_and] at hidx
      exact Finset.mem_filter.mpr ⟨hidx.1, (cc5EdgeC_mem_iff_incident W i hW v idx).mpr hidx.2⟩
    · intro a _ b _ hab
      exact cc5EdgeC_injective W i hW hab
    · intro e he
      simp only [Finset.mem_filter] at he
      have hadj_e := (cc5WordGraph W).mem_edgeFinset.mp (M.property.1 he.1)
      obtain ⟨y, hy⟩ := sym2_mem_exists_other he.2
      have hadj : (cc5WordGraph W).Adj (cc5VertC i hW v) y := by
        rw [← SimpleGraph.mem_edgeSet, ← hy]
        exact hadj_e
      obtain ⟨idx, hidx⟩ := cc5_exists_edgeC_of_adj W i hW v y hadj
      refine ⟨idx, ?_, hidx.trans hy.symm⟩
      simp only [Finset.mem_filter, pullPM_C, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [hidx, ← hy]; exact he.1
      · rw [← cc5EdgeC_mem_iff_incident W i hW v idx, hidx, ← hy]
        exact he.2
  rw [hbij]
  exact M.property.2 (cc5VertC i hW v)

/-! ## 3. Double counting and telescoping upper bound -/

def uncov3 {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (e : Sym2 (CC5WordVertex W)) : Nat :=
  if e ∈ M0.val ∨ e ∈ M1.val ∨ e ∈ M2.val then 0 else 1

def blockDCost {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) : Nat :=
  match hW : W i with
  | .P => dCostP (pullPM_P W M0 i hW) (pullPM_P W M1 i hW) (pullPM_P W M2 i hW)
  | .C => dCostC (pullPM_C W M0 i hW) (pullPM_C W M1 i hW) (pullPM_C W M2 i hW)

private def blockLongCount {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) : Nat :=
  match hW : W i with
  | .P => pLongCount (pullPM_P W M0 i hW) (pullPM_P W M1 i hW) (pullPM_P W M2 i hW)
  | .C => cLongCount (pullPM_C W M0 i hW) (pullPM_C W M1 i hW) (pullPM_C W M2 i hW)

private def blockShortCount {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) : Nat :=
  match hW : W i with
  | .P => pShortCount (pullPM_P W M0 i hW) (pullPM_P W M1 i hW) (pullPM_P W M2 i hW)
  | .C => cShortCount (pullPM_C W M0 i hW) (pullPM_C W M1 i hW) (pullPM_C W M2 i hW)

private def edgeCardW {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (e : Sym2 (CC5WordVertex W)) : Nat :=
  (if e ∈ M0.val then 1 else 0) + (if e ∈ M1.val then 1 else 0) + (if e ∈ M2.val then 1 else 0)

private def juncLeftType {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) : Nat × Nat :=
  (edgeCardW W M0 M1 M2 (cc5JunctionEdge W (i - 1) 0),
    edgeCardW W M0 M1 M2 (cc5JunctionEdge W (i - 1) 1))

private def juncRightType {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) : Nat × Nat :=
  (edgeCardW W M0 M1 M2 (cc5JunctionEdge W i 0),
    edgeCardW W M0 M1 M2 (cc5JunctionEdge W i 1))

private theorem pullP_edgeLabelCard {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .P) (idx : EdgeIndexP) :
    edgeLabelCardP (pullPM_P W M0 i hW) (pullPM_P W M1 i hW)
        (pullPM_P W M2 i hW) idx =
      edgeCardW W M0 M1 M2 (cc5EdgeP W i hW idx) := by
  simp [edgeLabelCardP, pullPM_P, edgeCardW]

private theorem pullC_edgeLabelCard {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .C) (idx : EdgeIndexC) :
    edgeLabelCardC (pullPM_C W M0 i hW) (pullPM_C W M1 i hW)
        (pullPM_C W M2 i hW) idx =
      edgeCardW W M0 M1 M2 (cc5EdgeC W i hW idx) := by
  simp [edgeLabelCardC, pullPM_C, edgeCardW]

theorem cc5EdgeP_38_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) (hW : W i = .P) :
    cc5EdgeP W i hW 38 = cc5JunctionEdge W (i - 1) 0 := by
  unfold cc5EdgeP cc5JunctionEdge
  simp only [show ((38 : EdgeIndexP) : Nat) = 38 from rfl,
    show ¬ (38 : Nat) < 38 by decide, ↓reduceDIte, ↓reduceIte]
  rw [show (9 : Fin 27) = cc5Left .P 0 from rfl, ← cc5VertP_cast_left i hW 0]
  have hs : i - 1 + 1 = i := sub_add_cancel i 1
  rw [(fun a (ha : a = i) => by subst ha; rfl : ∀ a, a = i → (⟨a, cc5Left (W a) 0⟩ : CC5WordVertex W) = ⟨i, cc5Left (W i) 0⟩) (i - 1 + 1) hs]

theorem cc5EdgeP_39_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) (hW : W i = .P) :
    cc5EdgeP W i hW 39 = cc5JunctionEdge W (i - 1) 1 := by
  unfold cc5EdgeP cc5JunctionEdge
  simp only [show ((39 : EdgeIndexP) : Nat) = 39 from rfl,
    show ¬ (39 : Nat) < 38 by decide, show (39 : Nat) ≠ 38 by decide, ↓reduceDIte, ↓reduceIte]
  rw [show (23 : Fin 27) = cc5Left .P 1 from rfl, ← cc5VertP_cast_left i hW 1]
  have hs : i - 1 + 1 = i := sub_add_cancel i 1
  rw [(fun a (ha : a = i) => by subst ha; rfl : ∀ a, a = i → (⟨a, cc5Left (W a) 1⟩ : CC5WordVertex W) = ⟨i, cc5Left (W i) 1⟩) (i - 1 + 1) hs]

theorem cc5EdgeP_40_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) (hW : W i = .P) :
    cc5EdgeP W i hW 40 = cc5JunctionEdge W i 0 := by
  unfold cc5EdgeP cc5JunctionEdge
  simp only [show ((40 : EdgeIndexP) : Nat) = 40 from rfl,
    show ¬ (40 : Nat) < 38 by decide, show (40 : Nat) ≠ 38 by decide, show (40 : Nat) ≠ 39 by decide, ↓reduceDIte, ↓reduceIte]
  rw [show (18 : Fin 27) = cc5Right .P 0 from rfl, ← cc5VertP_cast_right i hW 0]

theorem cc5EdgeP_41_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) (hW : W i = .P) :
    cc5EdgeP W i hW 41 = cc5JunctionEdge W i 1 := by
  unfold cc5EdgeP cc5JunctionEdge
  simp only [show ((41 : EdgeIndexP) : Nat) = 41 from rfl,
    show ¬ (41 : Nat) < 38 by decide, show (41 : Nat) ≠ 38 by decide, show (41 : Nat) ≠ 39 by decide, show (41 : Nat) ≠ 40 by decide, ↓reduceDIte, ↓reduceIte]
  rw [show (10 : Fin 27) = cc5Right .P 1 from rfl, ← cc5VertP_cast_right i hW 1]

theorem cc5EdgeC_5_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) (hW : W i = .C) :
    cc5EdgeC W i hW 5 = cc5JunctionEdge W (i - 1) 0 := by
  unfold cc5EdgeC cc5JunctionEdge
  simp only [show ((5 : EdgeIndexC) : Nat) = 5 from rfl,
    show ¬ (5 : Nat) < 5 by decide, ↓reduceDIte, ↓reduceIte]
  rw [show (0 : Fin 5) = cc5Left .C 0 from rfl, ← cc5VertC_cast_left i hW 0]
  have hs : i - 1 + 1 = i := sub_add_cancel i 1
  rw [(fun a (ha : a = i) => by subst ha; rfl : ∀ a, a = i → (⟨a, cc5Left (W a) 0⟩ : CC5WordVertex W) = ⟨i, cc5Left (W i) 0⟩) (i - 1 + 1) hs]

theorem cc5EdgeC_6_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) (hW : W i = .C) :
    cc5EdgeC W i hW 6 = cc5JunctionEdge W (i - 1) 1 := by
  unfold cc5EdgeC cc5JunctionEdge
  simp only [show ((6 : EdgeIndexC) : Nat) = 6 from rfl,
    show ¬ (6 : Nat) < 5 by decide, show (6 : Nat) ≠ 5 by decide, ↓reduceDIte, ↓reduceIte]
  rw [show (1 : Fin 5) = cc5Left .C 1 from rfl, ← cc5VertC_cast_left i hW 1]
  have hs : i - 1 + 1 = i := sub_add_cancel i 1
  rw [(fun a (ha : a = i) => by subst ha; rfl : ∀ a, a = i → (⟨a, cc5Left (W a) 1⟩ : CC5WordVertex W) = ⟨i, cc5Left (W i) 1⟩) (i - 1 + 1) hs]

theorem cc5EdgeC_7_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) (hW : W i = .C) :
    cc5EdgeC W i hW 7 = cc5JunctionEdge W i 0 := by
  unfold cc5EdgeC cc5JunctionEdge
  simp only [show ((7 : EdgeIndexC) : Nat) = 7 from rfl,
    show ¬ (7 : Nat) < 5 by decide, show (7 : Nat) ≠ 5 by decide, show (7 : Nat) ≠ 6 by decide, ↓reduceDIte, ↓reduceIte]
  rw [show (2 : Fin 5) = cc5Right .C 0 from rfl, ← cc5VertC_cast_right i hW 0]

theorem cc5EdgeC_8_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) (hW : W i = .C) :
    cc5EdgeC W i hW 8 = cc5JunctionEdge W i 1 := by
  unfold cc5EdgeC cc5JunctionEdge
  simp only [show ((8 : EdgeIndexC) : Nat) = 8 from rfl,
    show ¬ (8 : Nat) < 5 by decide, show (8 : Nat) ≠ 5 by decide, show (8 : Nat) ≠ 6 by decide, show (8 : Nat) ≠ 7 by decide, ↓reduceDIte, ↓reduceIte]
  rw [show (4 : Fin 5) = cc5Right .C 1 from rfl, ← cc5VertC_cast_right i hW 1]

theorem blockDCost_eq_P {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .P) :
    blockDCost W M0 M1 M2 i =
      dCostP (pullPM_P W M0 i hW) (pullPM_P W M1 i hW) (pullPM_P W M2 i hW) := by
  unfold blockDCost; split
  · rfl
  · rename_i hc; exact absurd (hW.symm.trans hc) (by decide)

theorem blockDCost_eq_C {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .C) :
    blockDCost W M0 M1 M2 i =
      dCostC (pullPM_C W M0 i hW) (pullPM_C W M1 i hW) (pullPM_C W M2 i hW) := by
  unfold blockDCost; split
  · rename_i hp; exact absurd (hW.symm.trans hp) (by decide)
  · rfl

private theorem blockLongCount_eq_P {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .P) :
    blockLongCount W M0 M1 M2 i =
      pLongCount (pullPM_P W M0 i hW) (pullPM_P W M1 i hW) (pullPM_P W M2 i hW) := by
  unfold blockLongCount; split
  · rfl
  · rename_i hc; exact absurd (hW.symm.trans hc) (by decide)

private theorem blockLongCount_eq_C {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .C) :
    blockLongCount W M0 M1 M2 i =
      cLongCount (pullPM_C W M0 i hW) (pullPM_C W M1 i hW) (pullPM_C W M2 i hW) := by
  unfold blockLongCount; split
  · rename_i hp; exact absurd (hW.symm.trans hp) (by decide)
  · rfl

private theorem blockShortCount_eq_P {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .P) :
    blockShortCount W M0 M1 M2 i =
      pShortCount (pullPM_P W M0 i hW) (pullPM_P W M1 i hW) (pullPM_P W M2 i hW) := by
  unfold blockShortCount; split
  · rfl
  · rename_i hc; exact absurd (hW.symm.trans hc) (by decide)

private theorem blockShortCount_eq_C {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .C) :
    blockShortCount W M0 M1 M2 i =
      cShortCount (pullPM_C W M0 i hW) (pullPM_C W M1 i hW) (pullPM_C W M2 i hW) := by
  unfold blockShortCount; split
  · rename_i hp; exact absurd (hW.symm.trans hp) (by decide)
  · rfl

private theorem blockLong_short_eq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W)) (i : Fin (2 * n)) :
    (blockLongCount W M0 M1 M2 i =
      (if juncLeftType W M0 M1 M2 i = (2, 0) then 1 else 0) +
        (if juncRightType W M0 M1 M2 i = (0, 2) then 1 else 0)) ∧
    (blockShortCount W M0 M1 M2 i =
      (if juncLeftType W M0 M1 M2 i = (0, 2) then 1 else 0) +
        (if juncRightType W M0 M1 M2 i = (2, 0) then 1 else 0)) := by
  rcases (show W i = .P ∨ W i = .C by cases W i <;> simp) with hW | hW
  · rw [blockLongCount_eq_P W M0 M1 M2 i hW, blockShortCount_eq_P W M0 M1 M2 i hW]
    unfold pLongCount pShortCount pLeftType pRightType juncLeftType juncRightType
    simp only [pullP_edgeLabelCard, cc5EdgeP_38_eq, cc5EdgeP_39_eq, cc5EdgeP_40_eq, cc5EdgeP_41_eq]
    constructor <;> trivial
  · rw [blockLongCount_eq_C W M0 M1 M2 i hW, blockShortCount_eq_C W M0 M1 M2 i hW]
    unfold cLongCount cShortCount cLeftType cRightType juncLeftType juncRightType
    simp only [pullC_edgeLabelCard, cc5EdgeC_5_eq, cc5EdgeC_6_eq, cc5EdgeC_7_eq, cc5EdgeC_8_eq]
    constructor <;> trivial

private theorem sum_long_sub_short_eq_zero {n : Nat} [NeZero n]
    (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W)) :
    ∑ i : Fin (2 * n), ((blockLongCount W M0 M1 M2 i : Int) -
      (blockShortCount W M0 M1 M2 i : Int)) = 0 := by
  have h1 : ∀ i : Fin (2 * n),
      ((blockLongCount W M0 M1 M2 i : Int) - (blockShortCount W M0 M1 M2 i : Int)) =
        ((if juncLeftType W M0 M1 M2 i = (2, 0) then (1 : Int) else 0) -
          (if juncRightType W M0 M1 M2 i = (2, 0) then (1 : Int) else 0)) +
        ((if juncRightType W M0 M1 M2 i = (0, 2) then (1 : Int) else 0) -
          (if juncLeftType W M0 M1 M2 i = (0, 2) then (1 : Int) else 0)) := by
    intro i
    obtain ⟨hL, hS⟩ := blockLong_short_eq W M0 M1 M2 i
    rw [hL, hS]
    push_cast
    ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hshift20 : ∑ i : Fin (2 * n), (if juncLeftType W M0 M1 M2 i = (2, 0) then (1 : Int) else 0) =
      ∑ i : Fin (2 * n), (if juncRightType W M0 M1 M2 i = (2, 0) then (1 : Int) else 0) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin (2 * n))) _ _ ?_
    intro i
    simp [juncLeftType, juncRightType]
  have hshift02 : ∑ i : Fin (2 * n), (if juncLeftType W M0 M1 M2 i = (0, 2) then (1 : Int) else 0) =
      ∑ i : Fin (2 * n), (if juncRightType W M0 M1 M2 i = (0, 2) then (1 : Int) else 0) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin (2 * n))) _ _ ?_
    intro i
    simp [juncLeftType, juncRightType]
  rw [hshift20, hshift02]
  omega

private theorem block_potential_ineq {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) :
    (if W i = .P then (6 : Int) else 0) + (blockLongCount W M0 M1 M2 i : Int) -
      (blockShortCount W M0 M1 M2 i : Int) ≤ (blockDCost W M0 M1 M2 i : Int) := by
  rcases (show W i = .P ∨ W i = .C by cases W i <;> simp) with hW | hW
  · rw [blockDCost_eq_P W M0 M1 M2 i hW, blockLongCount_eq_P W M0 M1 M2 i hW,
      blockShortCount_eq_P W M0 M1 M2 i hW]
    simp only [hW, ↓reduceIte]
    exact (p_potential_bound _ _ _
      (pullPM_P_isPerfectMatching W M0 i hW)
      (pullPM_P_isPerfectMatching W M1 i hW)
      (pullPM_P_isPerfectMatching W M2 i hW)).2.2.2
  · rw [blockDCost_eq_C W M0 M1 M2 i hW, blockLongCount_eq_C W M0 M1 M2 i hW,
      blockShortCount_eq_C W M0 M1 M2 i hW]
    have hne : W i ≠ .P := by rw [hW]; decide
    simp only [hne, ↓reduceIte, zero_add]
    exact c_potential_bound _ _ _
      (pullPM_C_isPerfectMatching W M0 i hW)
      (pullPM_C_isPerfectMatching W M1 i hW)
      (pullPM_C_isPerfectMatching W M2 i hW)

theorem dCostP_eq_sum_uncov {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .P) :
    dCostP (pullPM_P W M0 i hW) (pullPM_P W M1 i hW) (pullPM_P W M2 i hW) =
      (2 * ∑ k : Fin 38, uncov3 W M0 M1 M2 (cc5EdgeP W i hW ⟨k.val, by omega⟩)) +
        (uncov3 W M0 M1 M2 (cc5JunctionEdge W (i - 1) 0) +
         uncov3 W M0 M1 M2 (cc5JunctionEdge W (i - 1) 1) +
         uncov3 W M0 M1 M2 (cc5JunctionEdge W i 0) +
         uncov3 W M0 M1 M2 (cc5JunctionEdge W i 1) +
         uncov3 W M0 M1 M2 (cc5DiagEdge W i)) := by
  let a := pullPM_P W M0 i hW
  let b := pullPM_P W M1 i hW
  let c := pullPM_P W M2 i hW
  have hcovL : 38 - coveredLinksP a b c =
      ∑ k : Fin 38, uncov3 W M0 M1 M2 (cc5EdgeP W i hW ⟨k.val, by omega⟩) := by
    have hcard : coveredLinksP a b c =
        ∑ k : Fin 38, (1 - uncov3 W M0 M1 M2 (cc5EdgeP W i hW ⟨k.val, by omega⟩)) := by
      unfold coveredLinksP
      have hsub : (univ.filter fun idx : EdgeIndexP => idx.val < 38 ∧ (idx ∈ a ∨ idx ∈ b ∨ idx ∈ c)).card =
          (univ.filter fun k : Fin 38 =>
            cc5EdgeP W i hW ⟨k.val, by omega⟩ ∈ M0.val ∨
            cc5EdgeP W i hW ⟨k.val, by omega⟩ ∈ M1.val ∨
            cc5EdgeP W i hW ⟨k.val, by omega⟩ ∈ M2.val).card := by
        apply Finset.card_bij (fun idx hidx => ⟨idx.val, (Finset.mem_filter.mp hidx).2.1⟩)
        · intro idx hidx
          have h2 := (Finset.mem_filter.mp hidx).2.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, b, c, pullPM_P] at h2 ⊢
          exact h2
        · intro idx1 _ idx2 _ h
          have hv := congrArg (Fin.val : Fin 38 → Nat) h
          exact Fin.ext hv
        · intro k hk
          have hk2 := (Finset.mem_filter.mp hk).2
          refine ⟨⟨k.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, b, c, pullPM_P]
          exact ⟨k.isLt, hk2⟩
      rw [hsub, filter_card_eq_sum_ite]
      apply Finset.sum_congr rfl
      intro k _
      unfold uncov3
      split_ifs <;> rfl
    have hcomb : ∑ k : Fin 38,
        ((1 - uncov3 W M0 M1 M2 (cc5EdgeP W i hW ⟨k.val, by omega⟩)) +
          uncov3 W M0 M1 M2 (cc5EdgeP W i hW ⟨k.val, by omega⟩)) = 38 := by
      have hpart (k : Fin 38) :
          (1 - uncov3 W M0 M1 M2 (cc5EdgeP W i hW ⟨k.val, by omega⟩)) +
            uncov3 W M0 M1 M2 (cc5EdgeP W i hW ⟨k.val, by omega⟩) = 1 := by
        unfold uncov3; split_ifs <;> rfl
      simp_rw [hpart]; decide
    rw [Finset.sum_add_distrib] at hcomb
    omega
  have hcovD : 5 - coveredDanglingP a b c =
      uncov3 W M0 M1 M2 (cc5JunctionEdge W (i - 1) 0) +
      uncov3 W M0 M1 M2 (cc5JunctionEdge W (i - 1) 1) +
      uncov3 W M0 M1 M2 (cc5JunctionEdge W i 0) +
      uncov3 W M0 M1 M2 (cc5JunctionEdge W i 1) +
      uncov3 W M0 M1 M2 (cc5DiagEdge W i) := by
    have h42 : cc5EdgeP W i hW 42 = cc5DiagEdge W i := by
      unfold cc5EdgeP cc5DiagEdge
      simp only [show ((42 : EdgeIndexP) : Nat) = 42 from rfl,
        show ¬ (42 : Nat) < 38 by decide, show (42 : Nat) ≠ 38 by decide,
        show (42 : Nat) ≠ 39 by decide, show (42 : Nat) ≠ 40 by decide,
        show (42 : Nat) ≠ 41 by decide, ↓reduceDIte, ↓reduceIte]
      rw [show (16 : Fin 27) = cc5Diag .P from rfl, ← cc5VertP_cast_diag i hW]
    have hcard : coveredDanglingP a b c =
        ∑ d : Fin 5, (if (⟨38 + d.val, by omega⟩ : EdgeIndexP) ∈ a ∨
          (⟨38 + d.val, by omega⟩ : EdgeIndexP) ∈ b ∨
          (⟨38 + d.val, by omega⟩ : EdgeIndexP) ∈ c then 1 else 0) := by
      unfold coveredDanglingP
      rw [← filter_card_eq_sum_ite Finset.univ]
      apply Finset.card_bij (fun idx hidx => ⟨idx.val - 38, by omega⟩)
      · intro idx hidx
        have h2 := (Finset.mem_filter.mp hidx).2
        have hge : 38 ≤ idx.val := h2.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (⟨38 + (idx.val - 38), by omega⟩ : EdgeIndexP) = idx :=
          Fin.ext (by dsimp; omega)
        rw [heq]; exact h2.2
      · intro idx1 h1 idx2 h2 heq
        have h1' := (Finset.mem_filter.mp h1).2.1
        have h2' := (Finset.mem_filter.mp h2).2.1
        exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      · intro d hd
        have hd' := (Finset.mem_filter.mp hd).2
        refine ⟨⟨38 + d.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right 38 d.val, hd'⟩,
          Fin.ext (by dsimp; omega)⟩
    have hpart (idx : EdgeIndexP) :
        (if idx ∈ a ∨ idx ∈ b ∨ idx ∈ c then 1 else 0) +
          uncov3 W M0 M1 M2 (cc5EdgeP W i hW idx) = 1 := by
      simp [a, b, c, pullPM_P, uncov3]
      split_ifs <;> rfl
    have hsum1 : ∑ d : Fin 5,
        ((if (⟨38 + d.val, by omega⟩ : EdgeIndexP) ∈ a ∨
          (⟨38 + d.val, by omega⟩ : EdgeIndexP) ∈ b ∨
          (⟨38 + d.val, by omega⟩ : EdgeIndexP) ∈ c then 1 else 0) +
          uncov3 W M0 M1 M2 (cc5EdgeP W i hW ⟨38 + d.val, by omega⟩)) = 5 := by
      simp_rw [hpart]; decide
    rw [Finset.sum_add_distrib] at hsum1
    have hdsum2 : ∑ d : Fin 5, uncov3 W M0 M1 M2 (cc5EdgeP W i hW ⟨38 + d.val, by omega⟩) =
        uncov3 W M0 M1 M2 (cc5EdgeP W i hW 38) +
        uncov3 W M0 M1 M2 (cc5EdgeP W i hW 39) +
        uncov3 W M0 M1 M2 (cc5EdgeP W i hW 40) +
        uncov3 W M0 M1 M2 (cc5EdgeP W i hW 41) +
        uncov3 W M0 M1 M2 (cc5EdgeP W i hW 42) := by
      rw [sum_fin5_nat]
      rfl
    rw [cc5EdgeP_38_eq, cc5EdgeP_39_eq, cc5EdgeP_40_eq, cc5EdgeP_41_eq, h42] at hdsum2
    omega
  unfold dCostP
  rw [hcovL, hcovD]

theorem dCostC_eq_sum_uncov {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W))
    (i : Fin (2 * n)) (hW : W i = .C) :
    dCostC (pullPM_C W M0 i hW) (pullPM_C W M1 i hW) (pullPM_C W M2 i hW) =
      (2 * ∑ k : Fin 5, uncov3 W M0 M1 M2 (cc5EdgeC W i hW ⟨k.val, by omega⟩)) +
        (uncov3 W M0 M1 M2 (cc5JunctionEdge W (i - 1) 0) +
         uncov3 W M0 M1 M2 (cc5JunctionEdge W (i - 1) 1) +
         uncov3 W M0 M1 M2 (cc5JunctionEdge W i 0) +
         uncov3 W M0 M1 M2 (cc5JunctionEdge W i 1) +
         uncov3 W M0 M1 M2 (cc5DiagEdge W i)) := by
  let a := pullPM_C W M0 i hW
  let b := pullPM_C W M1 i hW
  let c := pullPM_C W M2 i hW
  have hcovL : 5 - (univ.filter fun idx : EdgeIndexC => idx.val < 5 ∧ (idx ∈ a ∨ idx ∈ b ∨ idx ∈ c)).card =
      ∑ k : Fin 5, uncov3 W M0 M1 M2 (cc5EdgeC W i hW ⟨k.val, by omega⟩) := by
    have hsub : (univ.filter fun idx : EdgeIndexC => idx.val < 5 ∧ (idx ∈ a ∨ idx ∈ b ∨ idx ∈ c)).card =
        ∑ k : Fin 5, (1 - uncov3 W M0 M1 M2 (cc5EdgeC W i hW ⟨k.val, by omega⟩)) := by
      have hcard : (univ.filter fun idx : EdgeIndexC => idx.val < 5 ∧ (idx ∈ a ∨ idx ∈ b ∨ idx ∈ c)).card =
          (univ.filter fun k : Fin 5 =>
            cc5EdgeC W i hW ⟨k.val, by omega⟩ ∈ M0.val ∨
            cc5EdgeC W i hW ⟨k.val, by omega⟩ ∈ M1.val ∨
            cc5EdgeC W i hW ⟨k.val, by omega⟩ ∈ M2.val).card := by
        apply Finset.card_bij (fun idx hidx => ⟨idx.val, (Finset.mem_filter.mp hidx).2.1⟩)
        · intro idx hidx
          have h2 := (Finset.mem_filter.mp hidx).2.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, b, c, pullPM_C] at h2 ⊢
          exact h2
        · intro idx1 _ idx2 _ h
          have hv := congrArg (Fin.val : Fin 5 → Nat) h
          exact Fin.ext hv
        · intro k hk
          have hk2 := (Finset.mem_filter.mp hk).2
          refine ⟨⟨k.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, b, c, pullPM_C]
          exact ⟨k.isLt, hk2⟩
      rw [hcard, filter_card_eq_sum_ite]
      apply Finset.sum_congr rfl
      intro k _
      unfold uncov3
      split_ifs <;> rfl
    have hpart (k : Fin 5) :
        (1 - uncov3 W M0 M1 M2 (cc5EdgeC W i hW ⟨k.val, by omega⟩)) +
          uncov3 W M0 M1 M2 (cc5EdgeC W i hW ⟨k.val, by omega⟩) = 1 := by
      unfold uncov3; split_ifs <;> rfl
    have hsum1 : ∑ k : Fin 5,
        ((1 - uncov3 W M0 M1 M2 (cc5EdgeC W i hW ⟨k.val, by omega⟩)) +
          uncov3 W M0 M1 M2 (cc5EdgeC W i hW ⟨k.val, by omega⟩)) = 5 := by
      simp_rw [hpart]; decide
    rw [Finset.sum_add_distrib] at hsum1
    omega
  have hcovD : 5 - (univ.filter fun idx : EdgeIndexC => 5 ≤ idx.val ∧ (idx ∈ a ∨ idx ∈ b ∨ idx ∈ c)).card =
      uncov3 W M0 M1 M2 (cc5JunctionEdge W (i - 1) 0) +
      uncov3 W M0 M1 M2 (cc5JunctionEdge W (i - 1) 1) +
      uncov3 W M0 M1 M2 (cc5JunctionEdge W i 0) +
      uncov3 W M0 M1 M2 (cc5JunctionEdge W i 1) +
      uncov3 W M0 M1 M2 (cc5DiagEdge W i) := by
    have h9 : cc5EdgeC W i hW 9 = cc5DiagEdge W i := by
      unfold cc5EdgeC cc5DiagEdge
      simp only [show ((9 : EdgeIndexC) : Nat) = 9 from rfl,
        show ¬ (9 : Nat) < 5 by decide, show (9 : Nat) ≠ 5 by decide,
        show (9 : Nat) ≠ 6 by decide, show (9 : Nat) ≠ 7 by decide,
        show (9 : Nat) ≠ 8 by decide, ↓reduceDIte, ↓reduceIte]
      rw [show (3 : Fin 5) = cc5Diag .C from rfl, ← cc5VertC_cast_diag i hW]
    have hcard : (univ.filter fun idx : EdgeIndexC => 5 ≤ idx.val ∧ (idx ∈ a ∨ idx ∈ b ∨ idx ∈ c)).card =
        ∑ d : Fin 5, (if (⟨5 + d.val, by omega⟩ : EdgeIndexC) ∈ a ∨
          (⟨5 + d.val, by omega⟩ : EdgeIndexC) ∈ b ∨
          (⟨5 + d.val, by omega⟩ : EdgeIndexC) ∈ c then 1 else 0) := by
      rw [← filter_card_eq_sum_ite Finset.univ]
      apply Finset.card_bij (fun idx hidx => ⟨idx.val - 5, by omega⟩)
      · intro idx hidx
        have h2 := (Finset.mem_filter.mp hidx).2
        have hge : 5 ≤ idx.val := h2.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (⟨5 + (idx.val - 5), by omega⟩ : EdgeIndexC) = idx :=
          Fin.ext (by dsimp; omega)
        rw [heq]; exact h2.2
      · intro idx1 h1 idx2 h2 heq
        have h1' := (Finset.mem_filter.mp h1).2.1
        have h2' := (Finset.mem_filter.mp h2).2.1
        exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      · intro d hd
        have hd' := (Finset.mem_filter.mp hd).2
        refine ⟨⟨5 + d.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right 5 d.val, hd'⟩,
          Fin.ext (by dsimp; omega)⟩
    have hpart (idx : EdgeIndexC) :
        (if idx ∈ a ∨ idx ∈ b ∨ idx ∈ c then 1 else 0) +
          uncov3 W M0 M1 M2 (cc5EdgeC W i hW idx) = 1 := by
      simp [a, b, c, pullPM_C, uncov3]
      split_ifs <;> rfl
    have hsum1 : ∑ d : Fin 5,
        ((if (⟨5 + d.val, by omega⟩ : EdgeIndexC) ∈ a ∨
          (⟨5 + d.val, by omega⟩ : EdgeIndexC) ∈ b ∨
          (⟨5 + d.val, by omega⟩ : EdgeIndexC) ∈ c then 1 else 0) +
          uncov3 W M0 M1 M2 (cc5EdgeC W i hW ⟨5 + d.val, by omega⟩)) = 5 := by
      simp_rw [hpart]; decide
    rw [Finset.sum_add_distrib] at hsum1
    have hdsum2 : ∑ d : Fin 5, uncov3 W M0 M1 M2 (cc5EdgeC W i hW ⟨5 + d.val, by omega⟩) =
        uncov3 W M0 M1 M2 (cc5EdgeC W i hW 5) +
        uncov3 W M0 M1 M2 (cc5EdgeC W i hW 6) +
        uncov3 W M0 M1 M2 (cc5EdgeC W i hW 7) +
        uncov3 W M0 M1 M2 (cc5EdgeC W i hW 8) +
        uncov3 W M0 M1 M2 (cc5EdgeC W i hW 9) := by
      rw [sum_fin5_nat]
      rfl
    rw [cc5EdgeC_5_eq, cc5EdgeC_6_eq, cc5EdgeC_7_eq, cc5EdgeC_8_eq, h9] at hdsum2
    omega
  unfold dCostC
  rw [hcovL, hcovD]

theorem cc5Opp_mod_eq {n : Nat} [NeZero n] (i : Fin (2 * n)) :
    ∃ d : Fin n, i = ⟨d.val, by omega⟩ ∨ i = cc5Opp ⟨d.val, by omega⟩ := by
  have hn := NeZero.pos n
  by_cases hi : i.val < n
  · refine ⟨⟨i.val, hi⟩, Or.inl (Fin.ext rfl)⟩
  · refine ⟨⟨i.val - n, by omega⟩, Or.inr ?_⟩
    apply Fin.ext
    rw [cc5Opp_val]
    have hlt : i.val - n < n := by have := i.isLt; omega
    simp [hlt]
    have := i.isLt; omega

theorem cc5DiagEdge_opp {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) :
    cc5DiagEdge W (cc5Opp i) = cc5DiagEdge W i := by
  unfold cc5DiagEdge
  rw [cc5Opp_opp i, Sym2.eq_swap]

theorem cc5EdgePartition {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph W)) :
    ∑ i : Fin (2 * n), blockDCost W M0 M1 M2 i =
      2 * (∑ e ∈ (cc5WordGraph W).edgeFinset, uncov3 W M0 M1 M2 e) := by
  have hn := NeZero.pos n
  let g := uncov3 W M0 M1 M2
  let intEdges : Finset (Sym2 (CC5WordVertex W)) :=
    (cc5WordGraph W).edgeFinset.filter fun e =>
      ∃ i : Fin (2 * n), ∀ v ∈ e, v.1 = i
  let juncEdges : Finset (Sym2 (CC5WordVertex W)) :=
    (univ : Finset (Fin (2 * n) × Fin 2)).image fun p => cc5JunctionEdge W p.1 p.2
  let diagEdges : Finset (Sym2 (CC5WordVertex W)) :=
    (univ : Finset (Fin n)).image fun d => cc5DiagEdge W ⟨d.val, by omega⟩
  have hJuncInj : Function.Injective (fun p : Fin (2 * n) × Fin 2 => cc5JunctionEdge W p.1 p.2) := by
    rintro ⟨i1, l1⟩ ⟨i2, l2⟩ h
    dsimp only at h
    have hin : (⟨i1, cc5Right (W i1) l1⟩ : CC5WordVertex W) ∈ cc5JunctionEdge W i2 l2 := by
      rw [← h]; exact Sym2.mem_mk_left _ _
    simp only [cc5JunctionEdge, Sym2.mem_iff] at hin
    rcases hin with hx | hx
    · have hi : i1 = i2 := congrArg (fun z : CC5WordVertex W => z.1) hx
      subst hi
      have hr : cc5Right (W i1) l1 = cc5Right (W i1) l2 := eq_of_heq (Sigma.ext_iff.mp hx).2
      have hl : l1 = l2 := by
        have htv := cc5TerminalVert_injective (W i1)
          (a₁ := ⟨2 + l1.val, by omega⟩) (a₂ := ⟨2 + l2.val, by omega⟩)
          (by fin_cases l1 <;> fin_cases l2 <;> exact hr)
        have hv := congrArg Fin.val htv
        dsimp at hv; ext; omega
      subst hl; rfl
    · have hi : i1 = i2 + 1 := congrArg (fun z : CC5WordVertex W => z.1) hx
      subst hi
      have hr : cc5Right (W (i2 + 1)) l1 = cc5Left (W (i2 + 1)) l2 :=
        eq_of_heq (Sigma.ext_iff.mp hx).2
      have htv := cc5TerminalVert_injective (W (i2 + 1))
        (a₁ := ⟨2 + l1.val, by omega⟩) (a₂ := ⟨l2.val, by omega⟩)
        (by fin_cases l1 <;> fin_cases l2 <;> exact hr)
      have hv := congrArg Fin.val htv
      dsimp at hv; exfalso; omega
  have hDiagInj : Function.Injective (fun d : Fin n => cc5DiagEdge W ⟨d.val, by omega⟩) := by
    intro d1 d2 h
    dsimp only at h
    have hin : (⟨⟨d1.val, by omega⟩, cc5Diag (W ⟨d1.val, by omega⟩)⟩ : CC5WordVertex W) ∈
        cc5DiagEdge W ⟨d2.val, by omega⟩ := by
      rw [← h]; exact Sym2.mem_mk_left _ _
    simp only [cc5DiagEdge, Sym2.mem_iff] at hin
    rcases hin with hx | hx
    · exact Fin.ext (by have := congrArg (fun z : CC5WordVertex W => z.1.val) hx; simpa using this)
    · exfalso
      have hv := congrArg (fun z : CC5WordVertex W => z.1.val) hx
      dsimp at hv
      rw [cc5Opp_val] at hv
      have h2 := d2.isLt
      simp [h2] at hv
      have h1 := d1.isLt
      omega
  have hEdgeSplit : (cc5WordGraph W).edgeFinset = intEdges ∪ juncEdges ∪ diagEdges := by
    ext e
    simp only [Finset.mem_union]
    constructor
    · intro he
      obtain ⟨u, v, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
      have hadj := (cc5WordGraph_adj_iff W u v).mp ((cc5WordGraph W).mem_edgeFinset.mp he)
      rcases hadj with ⟨h1, _⟩ | ⟨i, lane, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, rfl, rfl⟩
      · left; left
        refine Finset.mem_filter.mpr ⟨he, u.1, ?_⟩
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · rfl
        · exact h1.symm
      · left; right
        exact Finset.mem_image.mpr ⟨(i, lane), Finset.mem_univ _, rfl⟩
      · left; right
        rw [Sym2.eq_swap]
        exact Finset.mem_image.mpr ⟨(i, lane), Finset.mem_univ _, rfl⟩
      · right
        obtain ⟨d, hd | hd⟩ := cc5Opp_mod_eq i
        · rw [hd]
          exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
        · change cc5DiagEdge W i ∈ diagEdges
          rw [hd, cc5DiagEdge_opp W ⟨d.val, by omega⟩]
          exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
    · intro he
      rcases he with (h | h) | h
      · exact (Finset.mem_filter.mp h).1
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
        exact cc5JunctionEdge_mem_edgeFinset W p.1 p.2
      · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h
        exact cc5DiagEdge_mem_edgeFinset W ⟨d.val, by omega⟩
  have hDisjIJ : Disjoint intEdges juncEdges := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨⟨j, lane⟩, _, rfl⟩ := Finset.mem_image.mp h2
    have hjl := hi _ (Sym2.mem_mk_left _ _)
    have hjr := hi _ (Sym2.mem_mk_right _ _)
    exact cc5Succ_ne_self j (hjr.trans hjl.symm)
  have hDisjID : Disjoint intEdges diagEdges := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h2
    have hl := hi _ (Sym2.mem_mk_left _ _)
    have hr := hi _ (Sym2.mem_mk_right _ _)
    exact cc5Opp_ne_self ⟨d.val, by omega⟩ (hr.trans hl.symm)
  have hDisjJD : Disjoint juncEdges diagEdges := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨⟨j, lane⟩, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨d, _, hde⟩ := Finset.mem_image.mp h2
    have hin : (⟨j, cc5Right (W j) lane⟩ : CC5WordVertex W) ∈ cc5DiagEdge W ⟨d.val, by omega⟩ :=
      hde ▸ Sym2.mem_mk_left _ _
    simp only [cc5DiagEdge, Sym2.mem_iff] at hin
    rcases hin with hx | hx
    · have hj : j = ⟨d.val, by omega⟩ := congrArg (fun z : CC5WordVertex W => z.1) hx
      subst hj
      have hr : cc5Right (W _) lane = cc5Diag (W _) := eq_of_heq (Sigma.ext_iff.mp hx).2
      have htv := cc5TerminalVert_injective (W _)
        (a₁ := ⟨2 + lane.val, by omega⟩) (a₂ := 4)
        (by fin_cases lane <;> exact hr)
      have hv := congrArg Fin.val htv
      dsimp at hv; omega
    · have hj : j = cc5Opp ⟨d.val, by omega⟩ := congrArg (fun z : CC5WordVertex W => z.1) hx
      subst hj
      have hr : cc5Right (W _) lane = cc5Diag (W _) := eq_of_heq (Sigma.ext_iff.mp hx).2
      have htv := cc5TerminalVert_injective (W _)
        (a₁ := ⟨2 + lane.val, by omega⟩) (a₂ := 4)
        (by fin_cases lane <;> exact hr)
      have hv := congrArg Fin.val htv
      dsimp at hv; omega
  have hSumG : ∑ e ∈ (cc5WordGraph W).edgeFinset, g e =
      (∑ e ∈ intEdges, g e) + (∑ e ∈ juncEdges, g e) + ∑ e ∈ diagEdges, g e := by
    rw [hEdgeSplit, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hDisjID, hDisjJD⟩),
      Finset.sum_union hDisjIJ]
  have hSumJunc : ∑ e ∈ juncEdges, g e = ∑ p : Fin (2 * n) × Fin 2, g (cc5JunctionEdge W p.1 p.2) :=
    Finset.sum_image (fun x _ y _ h => hJuncInj h)
  have hSumDiag : 2 * ∑ e ∈ diagEdges, g e = ∑ i : Fin (2 * n), g (cc5DiagEdge W i) := by
    rw [Finset.sum_image (fun x _ y _ h => hDiagInj h)]
    have hsplit_fin : ∑ i : Fin (2 * n), g (cc5DiagEdge W i) =
        (∑ d : Fin n, g (cc5DiagEdge W ⟨d.val, by omega⟩)) +
          ∑ d : Fin n, g (cc5DiagEdge W ⟨d.val + n, by omega⟩) := by
      let emb1 : Fin n ↪ Fin (2 * n) :=
        ⟨fun d => ⟨d.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      let emb2 : Fin n ↪ Fin (2 * n) :=
        ⟨fun d => ⟨d.val + n, by omega⟩,
          fun a b h => Fin.ext (by have hv := congrArg Fin.val h; change a.val + n = b.val + n at hv; omega)⟩
      have heq : (univ : Finset (Fin (2 * n))) = (univ : Finset (Fin n)).map emb1 ∪ (univ : Finset (Fin n)).map emb2 := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map,
          true_and, true_iff, emb1, emb2]
        by_cases hi : i.val < n
        · left; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · right; refine ⟨⟨i.val - n, by omega⟩, Fin.ext ?_⟩
          have hlt_i := i.isLt
          change (i.val - n) + n = i.val
          omega
      have hdisj : Disjoint ((univ : Finset (Fin n)).map emb1) ((univ : Finset (Fin n)).map emb2) := by
        rw [Finset.disjoint_left]
        rintro x hx1 hx2
        obtain ⟨d1, _, rfl⟩ := Finset.mem_map.mp hx1
        obtain ⟨d2, _, he⟩ := Finset.mem_map.mp hx2
        have hv := congrArg Fin.val he
        change d2.val + n = d1.val at hv
        have hd1 := d1.isLt
        omega
      rw [heq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
      rfl
    rw [hsplit_fin]
    have hopp_same : ∑ d : Fin n, g (cc5DiagEdge W ⟨d.val + n, by omega⟩) =
        ∑ d : Fin n, g (cc5DiagEdge W ⟨d.val, by omega⟩) := by
      apply Finset.sum_congr rfl
      intro d _
      have heq : (⟨d.val + n, by omega⟩ : Fin (2 * n)) = cc5Opp ⟨d.val, by omega⟩ := by
        apply Fin.ext
        rw [cc5Opp_val]
        simp [d.isLt]
      rw [heq, cc5DiagEdge_opp]
    rw [hopp_same, two_mul]
  let blockIntSum : Fin (2 * n) → Nat := fun i =>
    match hW : W i with
    | .P => ∑ k : Fin 38, g (cc5EdgeP W i hW ⟨k.val, by omega⟩)
    | .C => ∑ k : Fin 5, g (cc5EdgeC W i hW ⟨k.val, by omega⟩)
  have hSumInt : ∑ e ∈ intEdges, g e = ∑ i : Fin (2 * n), blockIntSum i := by
    let blockIntSet (i : Fin (2 * n)) : Finset (Sym2 (CC5WordVertex W)) :=
      intEdges.filter fun e => ∀ v ∈ e, v.1 = i
    have hpart : intEdges = (univ : Finset (Fin (2 * n))).biUnion blockIntSet := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blockIntSet, Finset.mem_filter]
      constructor
      · intro he
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp he).2
        exact ⟨i, he, hi⟩
      · rintro ⟨i, he, _⟩
        exact he
    have hdisj : (Set.univ : Set (Fin (2 * n))).PairwiseDisjoint blockIntSet := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨u, v, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
      have h1' := (Finset.mem_filter.mp h1).2 u (Sym2.mem_mk_left _ _)
      have h2' := (Finset.mem_filter.mp h2).2 u (Sym2.mem_mk_left _ _)
      exact hij (h1'.symm.trans h2')
    have hintP : ∀ (i : Fin (2 * n)) (hW : W i = .P)
        (u' v' : Fin (cc5PoleSize (W i))),
        s((⟨i, u'⟩ : CC5WordVertex W), ⟨i, v'⟩) ∈ (cc5WordGraph W).edgeFinset →
        ∃ k : Fin 38, cc5EdgeP W i hW ⟨k.val, by omega⟩ = s(⟨i, u'⟩, ⟨i, v'⟩) := by
      intro i hW u' v' he
      have hadj := (cc5WordGraph_adj_iff W _ _).mp ((cc5WordGraph W).mem_edgeFinset.mp he)
      rcases hadj with ⟨_, hadj_int⟩ | ⟨k, lane, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ | ⟨k, hx, hy⟩
      · have hL : ∀ (L : CC5Letter) (h : L = .P) (u' v' : Fin (cc5PoleSize L)),
            (cc5PoleGraph L).Adj u' v' →
            ∃ u0 v0 : Fin 27, u' = Fin.cast (by rw [h]; rfl) u0 ∧
              v' = Fin.cast (by rw [h]; rfl) v0 ∧ pGraph.Adj u0 v0 := by
          intro L h u0 v0 had; subst h; exact ⟨u0, v0, rfl, rfl, had⟩
        obtain ⟨u0, v0, hu0, hv0, hadjP⟩ := hL (W i) hW u' v' hadj_int
        have heP : s(u0, v0) ∈ pGraph.edgeFinset := pGraph.mem_edgeFinset.mpr hadjP
        obtain ⟨k, hk⟩ := pLinkAt_bijective.surjective ⟨s(u0, v0), heP⟩
        refine ⟨k, ?_⟩
        simp only [cc5EdgeP, k.isLt, ↓reduceDIte]
        have hval := congrArg Subtype.val hk
        have hmap := congrArg (Sym2.map (cc5VertP i hW)) hval
        have hx' : (⟨i, u'⟩ : CC5WordVertex W) = cc5VertP i hW u0 := by rw [hu0]; rfl
        have hy' : (⟨i, v'⟩ : CC5WordVertex W) = cc5VertP i hW v0 := by rw [hv0]; rfl
        rw [hx', hy']
        simpa only [pLinkAt, Sym2.map_mk] using hmap
      · have h1 : i = k := congrArg Sigma.fst hx
        have h2 : i = k + 1 := congrArg Sigma.fst hy
        exact absurd (h2.symm.trans h1) (cc5Succ_ne_self k)
      · have h1 : i = k + 1 := congrArg Sigma.fst hx
        have h2 : i = k := congrArg Sigma.fst hy
        exact absurd (h1.symm.trans h2) (cc5Succ_ne_self k)
      · have h1 : i = k := congrArg Sigma.fst hx
        have h2 : i = cc5Opp k := congrArg Sigma.fst hy
        exact absurd (h2.symm.trans h1) (cc5Opp_ne_self k)
    have hintC : ∀ (i : Fin (2 * n)) (hW : W i = .C)
        (u' v' : Fin (cc5PoleSize (W i))),
        s((⟨i, u'⟩ : CC5WordVertex W), ⟨i, v'⟩) ∈ (cc5WordGraph W).edgeFinset →
        ∃ k : Fin 5, cc5EdgeC W i hW ⟨k.val, by omega⟩ = s(⟨i, u'⟩, ⟨i, v'⟩) := by
      intro i hW u' v' he
      have hadj := (cc5WordGraph_adj_iff W _ _).mp ((cc5WordGraph W).mem_edgeFinset.mp he)
      rcases hadj with ⟨_, hadj_int⟩ | ⟨k, lane, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ | ⟨k, hx, hy⟩
      · have hL : ∀ (L : CC5Letter) (h : L = .C) (u' v' : Fin (cc5PoleSize L)),
            (cc5PoleGraph L).Adj u' v' →
            ∃ u0 v0 : Fin 5, u' = Fin.cast (by rw [h]; rfl) u0 ∧
              v' = Fin.cast (by rw [h]; rfl) v0 ∧ cGraph.Adj u0 v0 := by
          intro L h u0 v0 had; subst h; exact ⟨u0, v0, rfl, rfl, had⟩
        obtain ⟨u0, v0, hu0, hv0, hadjC⟩ := hL (W i) hW u' v' hadj_int
        have heC : s(u0, v0) ∈ cGraph.edgeFinset := cGraph.mem_edgeFinset.mpr hadjC
        obtain ⟨k, hk⟩ := cLinkAt_bijective.surjective ⟨s(u0, v0), heC⟩
        refine ⟨k, ?_⟩
        simp only [cc5EdgeC, k.isLt, ↓reduceDIte]
        have hval := congrArg Subtype.val hk
        have hmap := congrArg (Sym2.map (cc5VertC i hW)) hval
        have hx' : (⟨i, u'⟩ : CC5WordVertex W) = cc5VertC i hW u0 := by rw [hu0]; rfl
        have hy' : (⟨i, v'⟩ : CC5WordVertex W) = cc5VertC i hW v0 := by rw [hv0]; rfl
        rw [hx', hy']
        simpa only [cLinkAt, Sym2.map_mk] using hmap
      · have h1 : i = k := congrArg Sigma.fst hx
        have h2 : i = k + 1 := congrArg Sigma.fst hy
        exact absurd (h2.symm.trans h1) (cc5Succ_ne_self k)
      · have h1 : i = k + 1 := congrArg Sigma.fst hx
        have h2 : i = k := congrArg Sigma.fst hy
        exact absurd (h1.symm.trans h2) (cc5Succ_ne_self k)
      · have h1 : i = k := congrArg Sigma.fst hx
        have h2 : i = cc5Opp k := congrArg Sigma.fst hy
        exact absurd (h2.symm.trans h1) (cc5Opp_ne_self k)
    rw [hpart, Finset.sum_biUnion (by intro i _ j _ hij; exact hdisj (Set.mem_univ i) (Set.mem_univ j) hij)]
    apply Finset.sum_congr rfl
    intro i _
    rcases (show W i = .P ∨ W i = .C by cases W i <;> simp) with hW | hW
    · have hset : blockIntSet i =
          (univ : Finset (Fin 38)).image fun k => cc5EdgeP W i hW ⟨k.val, by omega⟩ := by
        ext e
        simp only [blockIntSet, intEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨he, _, _⟩, hall⟩
          obtain ⟨u, v, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
          have hu := hall u (Sym2.mem_mk_left _ _)
          have hv := hall v (Sym2.mem_mk_right _ _)
          rcases u with ⟨iu, u'⟩
          rcases v with ⟨iv, v'⟩
          dsimp only at hu hv
          subst hu hv
          obtain ⟨k, hk⟩ := hintP _ hW u' v' he
          exact ⟨k, hk⟩
        · rintro ⟨k, rfl⟩
          refine ⟨⟨cc5EdgeP_mem_edgeFinset W i hW ⟨k.val, by omega⟩, i, ?_⟩, ?_⟩
          · intro w hw
            simp only [cc5EdgeP, k.isLt, ↓reduceDIte, Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> rfl
          · intro w hw
            simp only [cc5EdgeP, k.isLt, ↓reduceDIte, Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> rfl
      rw [hset, Finset.sum_image]
      · dsimp only [blockIntSum]; split
        · rfl
        · rename_i hc; exact absurd (hW.symm.trans hc) (by decide)
      · intro k1 _ k2 _ hk
        have hfin := cc5EdgeP_injective W i hW hk
        exact Fin.ext (by simpa using congrArg Fin.val hfin)
    · have hset : blockIntSet i =
          (univ : Finset (Fin 5)).image fun k => cc5EdgeC W i hW ⟨k.val, by omega⟩ := by
        ext e
        simp only [blockIntSet, intEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨he, _, _⟩, hall⟩
          obtain ⟨u, v, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
          have hu := hall u (Sym2.mem_mk_left _ _)
          have hv := hall v (Sym2.mem_mk_right _ _)
          rcases u with ⟨iu, u'⟩
          rcases v with ⟨iv, v'⟩
          dsimp only at hu hv
          subst hu hv
          obtain ⟨k, hk⟩ := hintC _ hW u' v' he
          exact ⟨k, hk⟩
        · rintro ⟨k, rfl⟩
          refine ⟨⟨cc5EdgeC_mem_edgeFinset W i hW ⟨k.val, by omega⟩, i, ?_⟩, ?_⟩
          · intro w hw
            simp only [cc5EdgeC, k.isLt, ↓reduceDIte, Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> rfl
          · intro w hw
            simp only [cc5EdgeC, k.isLt, ↓reduceDIte, Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> rfl
      rw [hset, Finset.sum_image]
      · dsimp only [blockIntSum]; split
        · rename_i hp; exact absurd (hW.symm.trans hp) (by decide)
        · rfl
      · intro k1 _ k2 _ hk
        have hfin := cc5EdgeC_injective W i hW hk
        exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hBlock : ∀ i : Fin (2 * n), blockDCost W M0 M1 M2 i =
      2 * blockIntSum i +
        (g (cc5JunctionEdge W (i - 1) 0) + g (cc5JunctionEdge W (i - 1) 1)) +
        (g (cc5JunctionEdge W i 0) + g (cc5JunctionEdge W i 1)) +
        g (cc5DiagEdge W i) := by
    intro i
    rcases (show W i = .P ∨ W i = .C by cases W i <;> simp) with hW | hW
    · rw [blockDCost_eq_P W M0 M1 M2 i hW]
      have hd := dCostP_eq_sum_uncov W M0 M1 M2 i hW
      have hi : blockIntSum i = ∑ k : Fin 38, g (cc5EdgeP W i hW ⟨k.val, by omega⟩) := by
        dsimp [blockIntSum]; split
        · rfl
        · rename_i hc; exact absurd (hW.symm.trans hc) (by decide)
      dsimp only [g] at hi ⊢
      omega
    · rw [blockDCost_eq_C W M0 M1 M2 i hW]
      have hd := dCostC_eq_sum_uncov W M0 M1 M2 i hW
      have hi : blockIntSum i = ∑ k : Fin 5, g (cc5EdgeC W i hW ⟨k.val, by omega⟩) := by
        dsimp [blockIntSum]; split
        · rename_i hp; exact absurd (hW.symm.trans hp) (by decide)
        · rfl
      dsimp only [g] at hi ⊢
      omega
  have hSumExp : ∑ i : Fin (2 * n), blockDCost W M0 M1 M2 i =
      (2 * ∑ i : Fin (2 * n), blockIntSum i) +
        (∑ i : Fin (2 * n), (g (cc5JunctionEdge W (i - 1) 0) + g (cc5JunctionEdge W (i - 1) 1))) +
        (∑ i : Fin (2 * n), (g (cc5JunctionEdge W i 0) + g (cc5JunctionEdge W i 1))) +
        ∑ i : Fin (2 * n), g (cc5DiagEdge W i) := by
    rw [Finset.sum_congr rfl (fun i _ => hBlock i)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hL : ∑ i : Fin (2 * n), (g (cc5JunctionEdge W (i - 1) 0) + g (cc5JunctionEdge W (i - 1) 1)) =
      ∑ i : Fin (2 * n), (g (cc5JunctionEdge W i 0) + g (cc5JunctionEdge W i 1)) :=
    Fintype.sum_equiv (Equiv.subRight (1 : Fin (2 * n))) _ _ (fun _ => rfl)
  have hPair : ∑ i : Fin (2 * n), (g (cc5JunctionEdge W i 0) + g (cc5JunctionEdge W i 1)) =
      ∑ p : Fin (2 * n) × Fin 2, g (cc5JunctionEdge W p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    exact sum_fin2_nat fun x => g (cc5JunctionEdge W i x)
  rw [hSumExp, ← hSumInt, hL, hPair, ← hSumJunc, ← hSumDiag, hSumG]
  omega

theorem cc5_maxCovered_three_le {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter) :
    maxCovered (cc5WordGraph W) 3 ≤
      (cc5WordGraph W).edgeFinset.card - 3 * cc5CountP W := by
  apply maxCovered_three_le_of_all
  intro M0 M1 M2
  let G := cc5WordGraph W
  have hSub : M0.val ∪ M1.val ∪ M2.val ⊆ G.edgeFinset :=
    Finset.union_subset (Finset.union_subset M0.property.1 M1.property.1) M2.property.1
  have hUncovSum : G.edgeFinset.card - (M0.val ∪ M1.val ∪ M2.val).card =
      ∑ e ∈ G.edgeFinset, uncov3 W M0 M1 M2 e := by
    have hcov : (M0.val ∪ M1.val ∪ M2.val).card =
        ∑ e ∈ G.edgeFinset, (if e ∈ M0.val ∨ e ∈ M1.val ∨ e ∈ M2.val then 1 else 0) := by
      have : M0.val ∪ M1.val ∪ M2.val =
          G.edgeFinset.filter (fun e => e ∈ M0.val ∨ e ∈ M1.val ∨ e ∈ M2.val) := by
        ext e
        rw [Finset.mem_filter]
        exact ⟨fun h => ⟨hSub h, by simpa only [Finset.mem_union, or_assoc] using h⟩,
          fun h => by simpa only [Finset.mem_union, or_assoc] using h.2⟩
      rw [this, filter_card_eq_sum_ite]
    have hsumG : ∑ e ∈ G.edgeFinset,
        ((if e ∈ M0.val ∨ e ∈ M1.val ∨ e ∈ M2.val then 1 else 0) + uncov3 W M0 M1 M2 e) =
        G.edgeFinset.card := by
      trans ∑ _e ∈ G.edgeFinset, 1
      · apply Finset.sum_congr rfl
        intro e _
        unfold uncov3
        split_ifs <;> rfl
      · simp
    rw [Finset.sum_add_distrib] at hsumG
    omega
  have hPart := cc5EdgePartition W M0 M1 M2
  have hSumIneq : (∑ i : Fin (2 * n), (if W i = .P then (6 : Int) else 0)) +
      (∑ i : Fin (2 * n), ((blockLongCount W M0 M1 M2 i : Int) -
        (blockShortCount W M0 M1 M2 i : Int))) ≤
      ∑ i : Fin (2 * n), (blockDCost W M0 M1 M2 i : Int) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hb := block_potential_ineq W M0 M1 M2 i
    omega
  have hCountP : (∑ i : Fin (2 * n), (if W i = .P then (6 : Int) else 0)) =
      (6 * cc5CountP W : Int) := by
    have hP : (univ.filter fun i : Fin (2 * n) => W i = .P).card = cc5CountP W := rfl
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun i => W i = .P) (f := fun _ => (6 : Int))]
    rw [Finset.sum_const, nsmul_eq_mul, hP]
    ring
  rw [hCountP, sum_long_sub_short_eq_zero, add_zero] at hSumIneq
  have hSumInt : ∑ i : Fin (2 * n), (blockDCost W M0 M1 M2 i : Int) =
      ((∑ i : Fin (2 * n), blockDCost W M0 M1 M2 i : Nat) : Int) := by
    push_cast; rfl
  rw [hSumInt, hPart, ← hUncovSum] at hSumIneq
  dsimp only [G] at hSub hUncovSum hSumIneq
  have hNat : 6 * cc5CountP W ≤ 2 * ((cc5WordGraph W).edgeFinset.card - (M0.val ∪ M1.val ∪ M2.val).card) := by
    omega
  have hCardLe : (M0.val ∪ M1.val ∪ M2.val).card ≤ (cc5WordGraph W).edgeFinset.card := Finset.card_le_card hSub
  omega

/-! ## 4. The `w^12` attaining 3-matching construction (`lem:cc5defect`) -/

/-- `12`-fold repetition of an even-length non-empty word `w` (`[NeZero k]`). -/
def cc5Rep12 {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter) :
    Fin (2 * (12 * k)) → CC5Letter :=
  fun i => w ⟨i.val % (2 * k), Nat.mod_lt _ (by have := NeZero.pos k; omega)⟩

instance (k : Nat) [NeZero k] : NeZero (12 * k) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne k)⟩

/-- `cc5CountP (cc5Rep12 w) = 12 * cc5CountP w`. -/
theorem cc5CountP_rep12 {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter) :
    cc5CountP (cc5Rep12 w) = 12 * cc5CountP w := by
  have hk := NeZero.pos k
  unfold cc5CountP
  have hcard : (univ.filter fun i : Fin (2 * (12 * k)) => cc5Rep12 w i = .P).card =
      ((univ : Finset (Fin 12)) ×ˢ univ.filter (fun j : Fin (2 * k) => w j = .P)).card := by
    apply Finset.card_bij (fun i _ =>
      (⟨i.val / (2 * k), by have := i.isLt; exact Nat.div_lt_of_lt_mul (by omega)⟩,
       ⟨i.val % (2 * k), Nat.mod_lt _ (by omega)⟩))
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hi ⊢
      exact hi
    · intro i1 _ i2 _ heq
      have hd := congrArg (fun p : Fin 12 × Fin (2 * k) => p.1.val) heq
      have hm := congrArg (fun p : Fin 12 × Fin (2 * k) => p.2.val) heq
      dsimp at hd hm
      apply Fin.ext
      have e1 := Nat.div_add_mod i1.val (2 * k)
      have e2 := Nat.div_add_mod i2.val (2 * k)
      rw [← e1, ← e2, hd, hm]
    · intro ⟨q, r⟩ hqr
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hqr
      let i : Fin (2 * (12 * k)) := ⟨q.val * (2 * k) + r.val, by
        have hq := q.isLt; have hr := r.isLt; nlinarith⟩
      have hdiv : i.val / (2 * k) = q.val := by
        dsimp [i]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt r.isLt, Nat.zero_add]
      have hmod : i.val % (2 * k) = r.val := by
        dsimp [i]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp [cc5Rep12]
        have hr_eq : (⟨i.val % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = r := Fin.ext hmod
        rw [hr_eq]; exact hqr
      · apply Prod.ext <;> exact Fin.ext (by assumption)
  rw [hcard, Finset.card_product, Finset.card_fin]

/-- `cc5CountC (cc5Rep12 w) = 12 * cc5CountC w`. -/
theorem cc5CountC_rep12 {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter) :
    cc5CountC (cc5Rep12 w) = 12 * cc5CountC w := by
  have h1 := cc5CountP_add_countC (cc5Rep12 w)
  have h2 := cc5CountP_add_countC w
  rw [cc5CountP_rep12 w] at h1
  omega

/-- Colour permutation on `Fin 3` induced by traversing one block (`P` swaps `0, 1`; `C` cycles `0 -> 2 -> 1 -> 0`). -/
def cc5Tau : CC5Letter → Equiv.Perm (Fin 3)
  | .P => Equiv.swap 0 1
  | .C => Equiv.swap 1 2 * Equiv.swap 0 1

private theorem cc5Tau_P_vals : cc5Tau .P 0 = 1 ∧ cc5Tau .P 1 = 0 ∧ cc5Tau .P 2 = 2 := by
  decide

private theorem cc5Tau_C_vals : cc5Tau .C 0 = 2 ∧ cc5Tau .C 1 = 0 ∧ cc5Tau .C 2 = 1 := by
  decide

private theorem perm_fin3_pow_six (π : Equiv.Perm (Fin 3)) : π ^ 6 = 1 := by
  have hi0 := π.injective
  have h01 : π 0 ≠ π 1 := fun h => by have := hi0 h; exact absurd this (by decide)
  have h02 : π 0 ≠ π 2 := fun h => by have := hi0 h; exact absurd this (by decide)
  have h12 : π 1 ≠ π 2 := fun h => by have := hi0 h; exact absurd this (by decide)
  generalize ha : π 0 = a at h01 h02
  generalize hb : π 1 = b at h01 h12
  generalize hc : π 2 = c at h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | (ext x; fin_cases x <;> simp [pow_succ, Equiv.Perm.mul_apply, ha, hb, hc])

/-- Prefix colour permutation along an infinite periodic lift of `w`. -/
def cc5PrefixPerm {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter) :
    Nat → Equiv.Perm (Fin 3)
  | 0 => 1
  | r + 1 => cc5PrefixPerm w r * cc5Tau (w ⟨r % (2 * k), Nat.mod_lt _ (by have := NeZero.pos k; omega)⟩)

private def cc5SegmentPerm {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (r : Nat) : Nat → Equiv.Perm (Fin 3)
  | 0 => 1
  | t + 1 => cc5SegmentPerm w r t * cc5Tau (w ⟨(r + t) % (2 * k), Nat.mod_lt _ (by have := NeZero.pos k; omega)⟩)

private theorem cc5PrefixPerm_add {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (r t : Nat) :
    cc5PrefixPerm w (r + t) = cc5PrefixPerm w r * cc5SegmentPerm w r t := by
  induction t with
  | zero => simp [cc5SegmentPerm]
  | succ t ih =>
    rw [← Nat.add_assoc, cc5PrefixPerm, ih, cc5SegmentPerm, mul_assoc]

private theorem cc5SegmentPerm_add_period {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (r t : Nat) :
    cc5SegmentPerm w (r + 2 * k) t = cc5SegmentPerm w r t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [cc5SegmentPerm, ih]
    refine congrArg (fun x => cc5SegmentPerm w r t * cc5Tau (w x)) ?_
    apply Fin.ext
    dsimp
    rw [show r + 2 * k + t = (r + t) + 1 * (2 * k) by omega, Nat.add_mul_mod_self_right]

private theorem cc5PrefixPerm_add_six_periods {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (r : Nat) :
    cc5PrefixPerm w (r + 6 * (2 * k)) = cc5PrefixPerm w r := by
  have hseg : ∀ q' : Nat,
      cc5SegmentPerm w (r + q' * (2 * k)) (2 * k) = cc5SegmentPerm w r (2 * k) := by
    intro q'
    induction q' with
    | zero => simp
    | succ q' ihq =>
      rw [show r + (q' + 1) * (2 * k) = (r + q' * (2 * k)) + 2 * k by ring,
        cc5SegmentPerm_add_period, ihq]
  have hstep : ∀ q : Nat,
      cc5PrefixPerm w (r + q * (2 * k)) =
        cc5PrefixPerm w r * (cc5SegmentPerm w r (2 * k)) ^ q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + (q + 1) * (2 * k) = (r + q * (2 * k)) + 2 * k by ring,
        cc5PrefixPerm_add, ih, hseg q, pow_succ, mul_assoc]
  rw [hstep 6, perm_fin3_pow_six, mul_one]

private theorem cc5PrefixPerm_periodic {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (r : Nat) :
    cc5PrefixPerm w (r + 2 * (12 * k)) = cc5PrefixPerm w r := by
  rw [show r + 2 * (12 * k) = (r + 6 * (2 * k)) + 6 * (2 * k) by omega,
    cc5PrefixPerm_add_six_periods, cc5PrefixPerm_add_six_periods]

private theorem cc5PrefixPerm_mod {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (r : Nat) :
    cc5PrefixPerm w (r % (2 * (12 * k))) = cc5PrefixPerm w r := by
  have hm := Nat.div_add_mod r (2 * (12 * k))
  have hdiv : ∀ q : Nat, cc5PrefixPerm w (2 * (12 * k) * q + r % (2 * (12 * k))) =
      cc5PrefixPerm w (r % (2 * (12 * k))) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (12 * k) * (q + 1) + r % (2 * (12 * k)) =
          (2 * (12 * k) * q + r % (2 * (12 * k))) + 2 * (12 * k) by ring,
        cc5PrefixPerm_periodic, ih]
  rw [← hdiv (r / (2 * (12 * k))), hm]

/-- Swapped attaining 3-matching of `C` so left labels are `({0}, {2})`,
right labels are `({2}, {1})`, and `s` has label `{2}`. -/
def cAttainSet' : Fin 3 → Finset EdgeIndexC
  | 0 => cAttainSet 0
  | 1 => cAttainSet 2
  | 2 => cAttainSet 1

theorem cAttainSet'_witness :
    (∀ c, IsPerfectMatchingC (cAttainSet' c)) ∧
      dCostC (cAttainSet' 0) (cAttainSet' 1) (cAttainSet' 2) = 0 ∧
      (5 ∈ cAttainSet' 0 ∧ 5 ∉ cAttainSet' 1 ∧ 5 ∉ cAttainSet' 2) ∧
      (6 ∉ cAttainSet' 0 ∧ 6 ∉ cAttainSet' 1 ∧ 6 ∈ cAttainSet' 2) ∧
      (7 ∉ cAttainSet' 0 ∧ 7 ∉ cAttainSet' 1 ∧ 7 ∈ cAttainSet' 2) ∧
      (8 ∉ cAttainSet' 0 ∧ 8 ∈ cAttainSet' 1 ∧ 8 ∉ cAttainSet' 2) ∧
      (9 ∉ cAttainSet' 0 ∧ 9 ∉ cAttainSet' 1 ∧ 9 ∈ cAttainSet' 2) := by
  obtain ⟨hpm, hdc, h5, h6, h7, h8, h9⟩ := c_attaining_witness
  refine ⟨fun c => by fin_cases c <;> exact hpm _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cAttainSet' dCostC
    have hu : (univ.filter fun i : EdgeIndexC => i.val < 5 ∧ (i ∈ cAttainSet 0 ∨ i ∈ cAttainSet 2 ∨ i ∈ cAttainSet 1)) =
        (univ.filter fun i : EdgeIndexC => i.val < 5 ∧ (i ∈ cAttainSet 0 ∨ i ∈ cAttainSet 1 ∨ i ∈ cAttainSet 2)) := by
      ext i; simp [or_comm]
    have hd : (univ.filter fun i : EdgeIndexC => 5 ≤ i.val ∧ (i ∈ cAttainSet 0 ∨ i ∈ cAttainSet 2 ∨ i ∈ cAttainSet 1)) =
        (univ.filter fun i : EdgeIndexC => 5 ≤ i.val ∧ (i ∈ cAttainSet 0 ∨ i ∈ cAttainSet 1 ∨ i ∈ cAttainSet 2)) := by
      ext i; simp [or_comm]
    dsimp [dCostC] at hdc
    rw [hu, hd]
    exact hdc
  · exact ⟨h5.1, h5.2.2, h5.2.1⟩
  · exact ⟨h6.1, h6.2.2, h6.2.1⟩
  · exact ⟨h7.1, h7.2.2, h7.2.1⟩
  · exact ⟨h8.1, h8.2.2, h8.2.1⟩
  · exact ⟨h9.1, h9.2.2, h9.2.1⟩

/-- Explicit attaining matching `c` on `cc5WordGraph (cc5Rep12 w)`. -/
noncomputable def cc5AttainEdges {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (c : Fin 3) : Finset (Sym2 (CC5WordVertex (cc5Rep12 w))) :=
  let W := cc5Rep12 w
  (cc5WordGraph W).edgeFinset.filter fun e =>
    (∃ (i : Fin (2 * (12 * k))) (hW : W i = .P) (idx : Fin 38),
      e = cc5EdgeP W i hW ⟨idx.val, by omega⟩ ∧
        (⟨idx.val, by omega⟩ : EdgeIndexP) ∈ pAttainSet ((cc5PrefixPerm w i.val).symm c)) ∨
    (∃ (i : Fin (2 * (12 * k))) (hW : W i = .C) (idx : Fin 5),
      e = cc5EdgeC W i hW ⟨idx.val, by omega⟩ ∧
        (⟨idx.val, by omega⟩ : EdgeIndexC) ∈ cAttainSet' ((cc5PrefixPerm w i.val).symm c)) ∨
    (∃ i : Fin (2 * (12 * k)),
      (e = cc5JunctionEdge W i 0 ∧ c = cc5PrefixPerm w (i.val + 1) 0) ∨
      (e = cc5JunctionEdge W i 1 ∧ c = cc5PrefixPerm w (i.val + 1) 2)) ∨
    (∃ i : Fin (2 * (12 * k)),
      e = cc5DiagEdge W i ∧ c = cc5PrefixPerm w i.val 2)

private theorem cc5Perm_step_succ {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (i : Fin (2 * (12 * k))) :
    cc5PrefixPerm w (i.val + 1) =
      cc5PrefixPerm w i.val * cc5Tau (cc5Rep12 w i) := rfl

private theorem cc5Perm_succ_fin {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (i : Fin (2 * (12 * k))) :
    cc5PrefixPerm w (i + 1).val = cc5PrefixPerm w (i.val + 1) := by
  have hk := NeZero.pos k
  dsimp [Fin.val_add]
  rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * (12 * k)), cc5PrefixPerm_mod]

private theorem cc5Perm_opp_fin {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (i : Fin (2 * (12 * k))) :
    cc5PrefixPerm w (cc5Opp i).val = cc5PrefixPerm w i.val := by
  dsimp [cc5Opp, Fin.val_add]
  rw [cc5PrefixPerm_mod, show i.val + 12 * k = i.val + 6 * (2 * k) by ring,
    cc5PrefixPerm_add_six_periods]

private theorem cc5Internal_ne_junction {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i j : Fin (2 * n)) (l : Fin 2) (u v : Fin (cc5PoleSize (W i))) :
    s((⟨i, u⟩ : CC5WordVertex W), ⟨i, v⟩) ≠ cc5JunctionEdge W j l := by
  intro h
  have h1 : (⟨j, cc5Right (W j) l⟩ : CC5WordVertex W) ∈ s((⟨i, u⟩ : CC5WordVertex W), ⟨i, v⟩) :=
    h.symm ▸ Sym2.mem_mk_left _ _
  have h2 : (⟨j + 1, cc5Left (W (j + 1)) l⟩ : CC5WordVertex W) ∈ s((⟨i, u⟩ : CC5WordVertex W), ⟨i, v⟩) :=
    h.symm ▸ Sym2.mem_mk_right _ _
  simp only [Sym2.mem_iff] at h1 h2
  have hj1 : j = i := by
    rcases h1 with h1 | h1 <;> exact congrArg (fun z : CC5WordVertex W => z.1) h1
  have hj2 : j + 1 = i := by
    rcases h2 with h2 | h2 <;> exact congrArg (fun z : CC5WordVertex W => z.1) h2
  exact cc5Succ_ne_self j (hj2.trans hj1.symm)

private theorem cc5Internal_ne_diag {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i j : Fin (2 * n)) (u v : Fin (cc5PoleSize (W i))) :
    s((⟨i, u⟩ : CC5WordVertex W), ⟨i, v⟩) ≠ cc5DiagEdge W j := by
  intro h
  have h1 : (⟨j, cc5Diag (W j)⟩ : CC5WordVertex W) ∈ s((⟨i, u⟩ : CC5WordVertex W), ⟨i, v⟩) :=
    h.symm ▸ Sym2.mem_mk_left _ _
  have h2 : (⟨cc5Opp j, cc5Diag (W (cc5Opp j))⟩ : CC5WordVertex W) ∈ s((⟨i, u⟩ : CC5WordVertex W), ⟨i, v⟩) :=
    h.symm ▸ Sym2.mem_mk_right _ _
  simp only [Sym2.mem_iff] at h1 h2
  have hj1 : j = i := by
    rcases h1 with h1 | h1 <;> exact congrArg (fun z : CC5WordVertex W => z.1) h1
  have hj2 : cc5Opp j = i := by
    rcases h2 with h2 | h2 <;> exact congrArg (fun z : CC5WordVertex W => z.1) h2
  exact cc5Opp_ne_self j (hj2.trans hj1.symm)

private theorem cc5Internal_P_ne_C {n : Nat} (W : Fin (2 * n) → CC5Letter)
    (i1 i2 : Fin (2 * n)) (h1 : W i1 = .P) (h2 : W i2 = .C)
    (u1 v1 : Fin 27) (u2 v2 : Fin 5) :
    s(cc5VertP i1 h1 u1, cc5VertP i1 h1 v1) ≠ s(cc5VertC i2 h2 u2, cc5VertC i2 h2 v2) := by
  intro h
  have hin : cc5VertP i1 h1 u1 ∈ s(cc5VertC i2 h2 u2, cc5VertC i2 h2 v2) :=
    h ▸ Sym2.mem_mk_left _ _
  simp only [Sym2.mem_iff] at hin
  have hi : i1 = i2 := by
    rcases hin with hm | hm <;> exact congrArg (fun z : CC5WordVertex W => z.1) hm
  subst hi
  rw [h1] at h2
  cases h2

private theorem cc5JunctionEdge_ne_diag {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i j : Fin (2 * n)) (l : Fin 2) :
    cc5JunctionEdge W i l ≠ cc5DiagEdge W j := by
  intro h
  have hin : (⟨i, cc5Right (W i) l⟩ : CC5WordVertex W) ∈ cc5DiagEdge W j :=
    h ▸ Sym2.mem_mk_left _ _
  simp only [cc5DiagEdge, Sym2.mem_iff] at hin
  rcases hin with hx | hx
  · have hi : i = j := congrArg (fun z : CC5WordVertex W => z.1) hx
    subst hi
    have hr : cc5Right (W i) l = cc5Diag (W i) := eq_of_heq (Sigma.ext_iff.mp hx).2
    have htv := cc5TerminalVert_injective (W i) (a₁ := ⟨2 + l.val, by omega⟩) (a₂ := 4)
      (by fin_cases l <;> exact hr)
    have hv := congrArg Fin.val htv
    fin_cases l <;> simp at hv
  · have hi : i = cc5Opp j := congrArg (fun z : CC5WordVertex W => z.1) hx
    subst hi
    have hr : cc5Right (W _) l = cc5Diag (W _) := eq_of_heq (Sigma.ext_iff.mp hx).2
    have htv := cc5TerminalVert_injective (W _) (a₁ := ⟨2 + l.val, by omega⟩) (a₂ := 4)
      (by fin_cases l <;> exact hr)
    have hv := congrArg Fin.val htv
    fin_cases l <;> simp at hv

private theorem cc5JunctionEdge_inj {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    {i1 i2 : Fin (2 * n)} {l1 l2 : Fin 2}
    (h : cc5JunctionEdge W i1 l1 = cc5JunctionEdge W i2 l2) :
    i1 = i2 ∧ l1 = l2 := by
  have hin : (⟨i1, cc5Right (W i1) l1⟩ : CC5WordVertex W) ∈ cc5JunctionEdge W i2 l2 :=
    h ▸ Sym2.mem_mk_left _ _
  simp only [cc5JunctionEdge, Sym2.mem_iff] at hin
  rcases hin with hx | hx
  · have hi : i1 = i2 := congrArg (fun z : CC5WordVertex W => z.1) hx
    subst hi
    have hr : cc5Right (W i1) l1 = cc5Right (W i1) l2 := eq_of_heq (Sigma.ext_iff.mp hx).2
    have htv := cc5TerminalVert_injective (W i1)
      (a₁ := ⟨2 + l1.val, by omega⟩) (a₂ := ⟨2 + l2.val, by omega⟩)
      (by fin_cases l1 <;> fin_cases l2 <;> exact hr)
    have hv := congrArg Fin.val htv
    refine ⟨rfl, Fin.ext ?_⟩
    fin_cases l1 <;> fin_cases l2 <;> simp at hv ⊢
  · have hi : i1 = i2 + 1 := congrArg (fun z : CC5WordVertex W => z.1) hx
    subst hi
    have hr : cc5Right (W _) l1 = cc5Left (W _) l2 := eq_of_heq (Sigma.ext_iff.mp hx).2
    have htv := cc5TerminalVert_injective (W _)
      (a₁ := ⟨2 + l1.val, by omega⟩) (a₂ := ⟨l2.val, by omega⟩)
      (by fin_cases l1 <;> fin_cases l2 <;> exact hr)
    have hv := congrArg Fin.val htv
    exfalso; fin_cases l1 <;> fin_cases l2 <;> simp at hv

private theorem cc5DiagEdge_eq_iff {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i j : Fin (2 * n)) :
    cc5DiagEdge W i = cc5DiagEdge W j ↔ j = i ∨ j = cc5Opp i := by
  constructor
  · intro h
    have hin : (⟨j, cc5Diag (W j)⟩ : CC5WordVertex W) ∈ cc5DiagEdge W i :=
      h.symm ▸ Sym2.mem_mk_left _ _
    simp only [cc5DiagEdge, Sym2.mem_iff] at hin
    rcases hin with hx | hx
    · left; exact congrArg (fun z : CC5WordVertex W => z.1) hx
    · right; exact congrArg (fun z : CC5WordVertex W => z.1) hx
  · rintro (rfl | rfl)
    · rfl
    · exact (cc5DiagEdge_opp W i).symm

private lemma perm_symm_eq_iff (p : Equiv.Perm (Fin 3)) (x y : Fin 3) :
    p.symm x = y ↔ x = p y := by
  constructor <;> rintro rfl <;> simp

private theorem cc5Attain_mem_edge_P {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (c : Fin 3) (i : Fin (2 * (12 * k))) (hW : cc5Rep12 w i = .P) (idx : EdgeIndexP) :
    cc5EdgeP (cc5Rep12 w) i hW idx ∈ cc5AttainEdges w c ↔
      idx ∈ pAttainSet ((cc5PrefixPerm w i.val).symm c) := by
  let W := cc5Rep12 w
  have hmem : cc5EdgeP W i hW idx ∈ (cc5WordGraph W).edgeFinset :=
    cc5EdgeP_mem_edgeFinset W i hW idx
  simp only [cc5AttainEdges, Finset.mem_filter]
  rw [and_iff_right hmem]
  have ⟨_, _, h38, h39, h40, h41, h42⟩ := p_attaining_witness
  have hp_case (q : Fin 3) : (38 ∈ pAttainSet q ↔ q = 0) ∧ (39 ∈ pAttainSet q ↔ q = 2) ∧
      (40 ∈ pAttainSet q ↔ q = 1) ∧ (41 ∈ pAttainSet q ↔ q = 2) ∧ (42 ∈ pAttainSet q ↔ q = 2) := by
    fin_cases q <;> simp [h38, h39, h40, h41, h42]
  by_cases hlt : idx.val < 38
  · have hdef : cc5EdgeP W i hW idx =
        s(cc5VertP i hW (pLinkEnds ⟨idx.val, hlt⟩).1, cc5VertP i hW (pLinkEnds ⟨idx.val, hlt⟩).2) := by
      simp [cc5EdgeP, hlt]
    constructor
    · rintro (⟨j, hjW, kidx, hkeq, hkin⟩ | ⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, ⟨hj, _⟩ | ⟨hj, _⟩⟩ | ⟨j, hj, _⟩)
      · have hkeq' : cc5EdgeP W j hjW ⟨kidx.val, by omega⟩ =
            s(cc5VertP j hjW (pLinkEnds kidx).1, cc5VertP j hjW (pLinkEnds kidx).2) := by
          simp [cc5EdgeP, kidx.isLt]
        have heq := hdef.symm.trans (hkeq.trans hkeq')
        have hin : cc5VertP i hW (pLinkEnds ⟨idx.val, hlt⟩).1 ∈
            s(cc5VertP j hjW (pLinkEnds kidx).1, cc5VertP j hjW (pLinkEnds kidx).2) :=
          heq ▸ Sym2.mem_mk_left _ _
        simp only [Sym2.mem_iff] at hin
        have hij : i = j := by
          rcases hin with hx | hx <;> exact congrArg (fun z : CC5WordVertex W => z.1) hx
        subst hij
        have hidx : idx = ⟨kidx.val, by omega⟩ := by
          apply cc5EdgeP_injective W i hW
          rw [hdef, heq]
          simp [cc5EdgeP, kidx.isLt]
        rw [hidx]
        exact hkin
      · have hkeq' : cc5EdgeC W j hjW ⟨kidx.val, by omega⟩ =
            s(cc5VertC j hjW (cLinkEnds kidx).1, cc5VertC j hjW (cLinkEnds kidx).2) := by
          simp [cc5EdgeC, kidx.isLt]
        exact False.elim (cc5Internal_P_ne_C W i j hW hjW _ _ _ _ (hdef.symm.trans (hkeq.trans hkeq')))
      · exact False.elim (cc5Internal_ne_junction W i j 0 _ _ (hdef.symm.trans hj))
      · exact False.elim (cc5Internal_ne_junction W i j 1 _ _ (hdef.symm.trans hj))
      · exact False.elim (cc5Internal_ne_diag W i j _ _ (hdef.symm.trans hj))
    · intro hkin
      left
      refine ⟨i, hW, ⟨idx.val, hlt⟩, rfl, ?_⟩
      simpa using hkin
  · have hidx43 := idx.isLt
    have hPcases : idx = 38 ∨ idx = 39 ∨ idx = 40 ∨ idx = 41 ∨ idx = 42 := by
      rcases (show idx.val = 38 ∨ idx.val = 39 ∨ idx.val = 40 ∨ idx.val = 41 ∨ idx.val = 42 by omega) with
        h | h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
    have h42_eq : cc5EdgeP W i hW 42 = cc5DiagEdge W i := by
      unfold cc5EdgeP cc5DiagEdge
      simp only [show ((42 : EdgeIndexP) : Nat) = 42 from rfl,
        show ¬ (42 : Nat) < 38 by decide, show (42 : Nat) ≠ 38 by decide,
        show (42 : Nat) ≠ 39 by decide, show (42 : Nat) ≠ 40 by decide,
        show (42 : Nat) ≠ 41 by decide, ↓reduceDIte, ↓reduceIte]
      rw [show (16 : Fin 27) = cc5Diag .P from rfl, ← cc5VertP_cast_diag i hW]
    have hnotP (j : Fin (2 * (12 * k))) (hjW : W j = .P) (kidx : Fin 38) :
        cc5EdgeP W i hW idx ≠ cc5EdgeP W j hjW ⟨kidx.val, by omega⟩ := by
      intro h
      have hkeq : cc5EdgeP W j hjW ⟨kidx.val, by omega⟩ =
          s(cc5VertP j hjW (pLinkEnds kidx).1, cc5VertP j hjW (pLinkEnds kidx).2) := by
        simp [cc5EdgeP, kidx.isLt]
      rw [hkeq] at h
      rcases hPcases with rfl | rfl | rfl | rfl | rfl
      · rw [cc5EdgeP_38_eq] at h; exact cc5Internal_ne_junction W j _ 0 _ _ h.symm
      · rw [cc5EdgeP_39_eq] at h; exact cc5Internal_ne_junction W j _ 1 _ _ h.symm
      · rw [cc5EdgeP_40_eq] at h; exact cc5Internal_ne_junction W j i 0 _ _ h.symm
      · rw [cc5EdgeP_41_eq] at h; exact cc5Internal_ne_junction W j i 1 _ _ h.symm
      · rw [h42_eq] at h; exact cc5Internal_ne_diag W j i _ _ h.symm
    have hnotC (j : Fin (2 * (12 * k))) (hjW : W j = .C) (kidx : Fin 5) :
        cc5EdgeP W i hW idx ≠ cc5EdgeC W j hjW ⟨kidx.val, by omega⟩ := by
      intro h
      have hkeq : cc5EdgeC W j hjW ⟨kidx.val, by omega⟩ =
          s(cc5VertC j hjW (cLinkEnds kidx).1, cc5VertC j hjW (cLinkEnds kidx).2) := by
        simp [cc5EdgeC, kidx.isLt]
      rw [hkeq] at h
      rcases hPcases with rfl | rfl | rfl | rfl | rfl
      · rw [cc5EdgeP_38_eq] at h; exact cc5Internal_ne_junction W j _ 0 _ _ h.symm
      · rw [cc5EdgeP_39_eq] at h; exact cc5Internal_ne_junction W j _ 1 _ _ h.symm
      · rw [cc5EdgeP_40_eq] at h; exact cc5Internal_ne_junction W j i 0 _ _ h.symm
      · rw [cc5EdgeP_41_eq] at h; exact cc5Internal_ne_junction W j i 1 _ _ h.symm
      · rw [h42_eq] at h; exact cc5Internal_ne_diag W j i _ _ h.symm
    rcases hPcases with rfl | rfl | rfl | rfl | rfl
    · rw [cc5EdgeP_38_eq, (hp_case _).1]
      have hperm : cc5PrefixPerm w ((i - 1).val + 1) = cc5PrefixPerm w i.val := by
        rw [← cc5Perm_succ_fin w (i - 1), sub_add_cancel]
      constructor
      · rintro (⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, ⟨hj, hc⟩ | ⟨hj, _⟩⟩ | ⟨j, hj, _⟩)
        · exact absurd (cc5EdgeP_38_eq W i hW ▸ hkeq) (hnotP j hjW kidx)
        · exact absurd (cc5EdgeP_38_eq W i hW ▸ hkeq) (hnotC j hjW kidx)
        · obtain ⟨rfl, _⟩ := cc5JunctionEdge_inj W hj
          rw [hperm] at hc
          exact (perm_symm_eq_iff _ _ _).mpr hc
        · obtain ⟨_, hl⟩ := cc5JunctionEdge_inj W hj
          cases hl
        · exact absurd hj (cc5JunctionEdge_ne_diag W (i - 1) j 0)
      · intro hsym
        right; right; left
        refine ⟨i - 1, Or.inl ⟨rfl, ?_⟩⟩
        rw [hperm]
        exact (perm_symm_eq_iff _ _ _).mp hsym
    · rw [cc5EdgeP_39_eq, (hp_case _).2.1]
      have hperm : cc5PrefixPerm w ((i - 1).val + 1) = cc5PrefixPerm w i.val := by
        rw [← cc5Perm_succ_fin w (i - 1), sub_add_cancel]
      constructor
      · rintro (⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, ⟨hj, _⟩ | ⟨hj, hc⟩⟩ | ⟨j, hj, _⟩)
        · exact absurd (cc5EdgeP_39_eq W i hW ▸ hkeq) (hnotP j hjW kidx)
        · exact absurd (cc5EdgeP_39_eq W i hW ▸ hkeq) (hnotC j hjW kidx)
        · obtain ⟨_, hl⟩ := cc5JunctionEdge_inj W hj
          cases hl
        · obtain ⟨rfl, _⟩ := cc5JunctionEdge_inj W hj
          rw [hperm] at hc
          exact (perm_symm_eq_iff _ _ _).mpr hc
        · exact absurd hj (cc5JunctionEdge_ne_diag W (i - 1) j 1)
      · intro hsym
        right; right; left
        refine ⟨i - 1, Or.inr ⟨rfl, ?_⟩⟩
        rw [hperm]
        exact (perm_symm_eq_iff _ _ _).mp hsym
    · rw [cc5EdgeP_40_eq, (hp_case _).2.2.1]
      have hperm : cc5PrefixPerm w (i.val + 1) = cc5PrefixPerm w i.val * cc5Tau .P := by
        rw [cc5Perm_step_succ, hW]
      have hperm0 : cc5PrefixPerm w (i.val + 1) 0 = cc5PrefixPerm w i.val 1 := by
        rw [hperm, Equiv.Perm.mul_apply, cc5Tau_P_vals.1]
      constructor
      · rintro (⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, ⟨hj, hc⟩ | ⟨hj, _⟩⟩ | ⟨j, hj, _⟩)
        · exact absurd (cc5EdgeP_40_eq W i hW ▸ hkeq) (hnotP j hjW kidx)
        · exact absurd (cc5EdgeP_40_eq W i hW ▸ hkeq) (hnotC j hjW kidx)
        · obtain ⟨rfl, _⟩ := cc5JunctionEdge_inj W hj
          rw [hperm0] at hc
          exact (perm_symm_eq_iff _ _ _).mpr hc
        · obtain ⟨_, hl⟩ := cc5JunctionEdge_inj W hj
          cases hl
        · exact absurd hj (cc5JunctionEdge_ne_diag W i j 0)
      · intro hsym
        right; right; left
        refine ⟨i, Or.inl ⟨rfl, ?_⟩⟩
        rw [hperm0]
        exact (perm_symm_eq_iff _ _ _).mp hsym
    · rw [cc5EdgeP_41_eq, (hp_case _).2.2.2.1]
      have hperm : cc5PrefixPerm w (i.val + 1) = cc5PrefixPerm w i.val * cc5Tau .P := by
        rw [cc5Perm_step_succ, hW]
      have hperm2 : cc5PrefixPerm w (i.val + 1) 2 = cc5PrefixPerm w i.val 2 := by
        rw [hperm, Equiv.Perm.mul_apply, cc5Tau_P_vals.2.2]
      constructor
      · rintro (⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, ⟨hj, _⟩ | ⟨hj, hc⟩⟩ | ⟨j, hj, _⟩)
        · exact absurd (cc5EdgeP_41_eq W i hW ▸ hkeq) (hnotP j hjW kidx)
        · exact absurd (cc5EdgeP_41_eq W i hW ▸ hkeq) (hnotC j hjW kidx)
        · obtain ⟨_, hl⟩ := cc5JunctionEdge_inj W hj
          cases hl
        · obtain ⟨rfl, _⟩ := cc5JunctionEdge_inj W hj
          rw [hperm2] at hc
          exact (perm_symm_eq_iff _ _ _).mpr hc
        · exact absurd hj (cc5JunctionEdge_ne_diag W i j 1)
      · intro hsym
        right; right; left
        refine ⟨i, Or.inr ⟨rfl, ?_⟩⟩
        rw [hperm2]
        exact (perm_symm_eq_iff _ _ _).mp hsym
    · rw [h42_eq, (hp_case _).2.2.2.2]
      constructor
      · rintro (⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, ⟨hj, _⟩ | ⟨hj, _⟩⟩ | ⟨j, hj, hc⟩)
        · exact absurd (h42_eq.trans hkeq) (hnotP j hjW kidx)
        · exact absurd (h42_eq.trans hkeq) (hnotC j hjW kidx)
        · exact absurd hj.symm (cc5JunctionEdge_ne_diag W j i 0)
        · exact absurd hj.symm (cc5JunctionEdge_ne_diag W j i 1)
        · obtain hji | hji := (cc5DiagEdge_eq_iff W i j).mp hj
          · subst hji; exact (perm_symm_eq_iff _ _ _).mpr hc
          · subst hji
            rw [cc5Perm_opp_fin] at hc
            exact (perm_symm_eq_iff _ _ _).mpr hc
      · intro hsym
        right; right; right
        exact ⟨i, rfl, (perm_symm_eq_iff _ _ _).mp hsym⟩

private theorem cc5Attain_mem_edge_C {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (c : Fin 3) (i : Fin (2 * (12 * k))) (hW : cc5Rep12 w i = .C) (idx : EdgeIndexC) :
    cc5EdgeC (cc5Rep12 w) i hW idx ∈ cc5AttainEdges w c ↔
      idx ∈ cAttainSet' ((cc5PrefixPerm w i.val).symm c) := by
  let W := cc5Rep12 w
  have hmem : cc5EdgeC W i hW idx ∈ (cc5WordGraph W).edgeFinset :=
    cc5EdgeC_mem_edgeFinset W i hW idx
  simp only [cc5AttainEdges, Finset.mem_filter]
  rw [and_iff_right hmem]
  have ⟨_, _, h5, h6, h7, h8, h9⟩ := cAttainSet'_witness
  have hc_case (q : Fin 3) : (5 ∈ cAttainSet' q ↔ q = 0) ∧ (6 ∈ cAttainSet' q ↔ q = 2) ∧
      (7 ∈ cAttainSet' q ↔ q = 2) ∧ (8 ∈ cAttainSet' q ↔ q = 1) ∧ (9 ∈ cAttainSet' q ↔ q = 2) := by
    fin_cases q <;> simp [h5, h6, h7, h8, h9]
  by_cases hlt : idx.val < 5
  · have hdef : cc5EdgeC W i hW idx =
        s(cc5VertC i hW (cLinkEnds ⟨idx.val, hlt⟩).1, cc5VertC i hW (cLinkEnds ⟨idx.val, hlt⟩).2) := by
      simp [cc5EdgeC, hlt]
    constructor
    · rintro (⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, hjW, kidx, hkeq, hkin⟩ | ⟨j, ⟨hj, _⟩ | ⟨hj, _⟩⟩ | ⟨j, hj, _⟩)
      · have hkeq' : cc5EdgeP W j hjW ⟨kidx.val, by omega⟩ =
            s(cc5VertP j hjW (pLinkEnds kidx).1, cc5VertP j hjW (pLinkEnds kidx).2) := by
          simp [cc5EdgeP, kidx.isLt]
        exact False.elim (cc5Internal_P_ne_C W j i hjW hW _ _ _ _ ((hkeq.trans hkeq').symm.trans hdef))
      · have hkeq' : cc5EdgeC W j hjW ⟨kidx.val, by omega⟩ =
            s(cc5VertC j hjW (cLinkEnds kidx).1, cc5VertC j hjW (cLinkEnds kidx).2) := by
          simp [cc5EdgeC, kidx.isLt]
        have heq := hdef.symm.trans (hkeq.trans hkeq')
        have hin : cc5VertC i hW (cLinkEnds ⟨idx.val, hlt⟩).1 ∈
            s(cc5VertC j hjW (cLinkEnds kidx).1, cc5VertC j hjW (cLinkEnds kidx).2) :=
          heq ▸ Sym2.mem_mk_left _ _
        simp only [Sym2.mem_iff] at hin
        have hij : i = j := by
          rcases hin with hx | hx <;> exact congrArg (fun z : CC5WordVertex W => z.1) hx
        subst hij
        have hidx : idx = ⟨kidx.val, by omega⟩ := by
          apply cc5EdgeC_injective W i hW
          rw [hdef, heq]
          simp [cc5EdgeC, kidx.isLt]
        rw [hidx]
        exact hkin
      · exact False.elim (cc5Internal_ne_junction W i j 0 _ _ (hdef.symm.trans hj))
      · exact False.elim (cc5Internal_ne_junction W i j 1 _ _ (hdef.symm.trans hj))
      · exact False.elim (cc5Internal_ne_diag W i j _ _ (hdef.symm.trans hj))
    · intro hkin
      right; left
      refine ⟨i, hW, ⟨idx.val, hlt⟩, rfl, ?_⟩
      simpa using hkin
  · have hidx10 := idx.isLt
    have hCcases : idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 := by
      rcases (show idx.val = 5 ∨ idx.val = 6 ∨ idx.val = 7 ∨ idx.val = 8 ∨ idx.val = 9 by omega) with
        h | h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
    have h9_eq : cc5EdgeC W i hW 9 = cc5DiagEdge W i := by
      unfold cc5EdgeC cc5DiagEdge
      simp only [show ((9 : EdgeIndexC) : Nat) = 9 from rfl,
        show ¬ (9 : Nat) < 5 by decide, show (9 : Nat) ≠ 5 by decide,
        show (9 : Nat) ≠ 6 by decide, show (9 : Nat) ≠ 7 by decide,
        show (9 : Nat) ≠ 8 by decide, ↓reduceDIte, ↓reduceIte]
      rw [show (3 : Fin 5) = cc5Diag .C from rfl, ← cc5VertC_cast_diag i hW]
    have hnotP (j : Fin (2 * (12 * k))) (hjW : W j = .P) (kidx : Fin 38) :
        cc5EdgeC W i hW idx ≠ cc5EdgeP W j hjW ⟨kidx.val, by omega⟩ := by
      intro h
      have hkeq : cc5EdgeP W j hjW ⟨kidx.val, by omega⟩ =
          s(cc5VertP j hjW (pLinkEnds kidx).1, cc5VertP j hjW (pLinkEnds kidx).2) := by
        simp [cc5EdgeP, kidx.isLt]
      rw [hkeq] at h
      rcases hCcases with rfl | rfl | rfl | rfl | rfl
      · rw [cc5EdgeC_5_eq] at h; exact cc5Internal_ne_junction W j _ 0 _ _ h.symm
      · rw [cc5EdgeC_6_eq] at h; exact cc5Internal_ne_junction W j _ 1 _ _ h.symm
      · rw [cc5EdgeC_7_eq] at h; exact cc5Internal_ne_junction W j i 0 _ _ h.symm
      · rw [cc5EdgeC_8_eq] at h; exact cc5Internal_ne_junction W j i 1 _ _ h.symm
      · rw [h9_eq] at h; exact cc5Internal_ne_diag W j i _ _ h.symm
    have hnotC (j : Fin (2 * (12 * k))) (hjW : W j = .C) (kidx : Fin 5) :
        cc5EdgeC W i hW idx ≠ cc5EdgeC W j hjW ⟨kidx.val, by omega⟩ := by
      intro h
      have hkeq : cc5EdgeC W j hjW ⟨kidx.val, by omega⟩ =
          s(cc5VertC j hjW (cLinkEnds kidx).1, cc5VertC j hjW (cLinkEnds kidx).2) := by
        simp [cc5EdgeC, kidx.isLt]
      rw [hkeq] at h
      rcases hCcases with rfl | rfl | rfl | rfl | rfl
      · rw [cc5EdgeC_5_eq] at h; exact cc5Internal_ne_junction W j _ 0 _ _ h.symm
      · rw [cc5EdgeC_6_eq] at h; exact cc5Internal_ne_junction W j _ 1 _ _ h.symm
      · rw [cc5EdgeC_7_eq] at h; exact cc5Internal_ne_junction W j i 0 _ _ h.symm
      · rw [cc5EdgeC_8_eq] at h; exact cc5Internal_ne_junction W j i 1 _ _ h.symm
      · rw [h9_eq] at h; exact cc5Internal_ne_diag W j i _ _ h.symm
    rcases hCcases with rfl | rfl | rfl | rfl | rfl
    · rw [cc5EdgeC_5_eq, (hc_case _).1]
      have hperm : cc5PrefixPerm w ((i - 1).val + 1) = cc5PrefixPerm w i.val := by
        rw [← cc5Perm_succ_fin w (i - 1), sub_add_cancel]
      constructor
      · rintro (⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, ⟨hj, hc⟩ | ⟨hj, _⟩⟩ | ⟨j, hj, _⟩)
        · exact absurd (cc5EdgeC_5_eq W i hW ▸ hkeq) (hnotP j hjW kidx)
        · exact absurd (cc5EdgeC_5_eq W i hW ▸ hkeq) (hnotC j hjW kidx)
        · obtain ⟨rfl, _⟩ := cc5JunctionEdge_inj W hj
          rw [hperm] at hc
          exact (perm_symm_eq_iff _ _ _).mpr hc
        · obtain ⟨_, hl⟩ := cc5JunctionEdge_inj W hj
          cases hl
        · exact absurd hj (cc5JunctionEdge_ne_diag W (i - 1) j 0)
      · intro hsym
        right; right; left
        refine ⟨i - 1, Or.inl ⟨rfl, ?_⟩⟩
        rw [hperm]
        exact (perm_symm_eq_iff _ _ _).mp hsym
    · rw [cc5EdgeC_6_eq, (hc_case _).2.1]
      have hperm : cc5PrefixPerm w ((i - 1).val + 1) = cc5PrefixPerm w i.val := by
        rw [← cc5Perm_succ_fin w (i - 1), sub_add_cancel]
      constructor
      · rintro (⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, ⟨hj, _⟩ | ⟨hj, hc⟩⟩ | ⟨j, hj, _⟩)
        · exact absurd (cc5EdgeC_6_eq W i hW ▸ hkeq) (hnotP j hjW kidx)
        · exact absurd (cc5EdgeC_6_eq W i hW ▸ hkeq) (hnotC j hjW kidx)
        · obtain ⟨_, hl⟩ := cc5JunctionEdge_inj W hj
          cases hl
        · obtain ⟨rfl, _⟩ := cc5JunctionEdge_inj W hj
          rw [hperm] at hc
          exact (perm_symm_eq_iff _ _ _).mpr hc
        · exact absurd hj (cc5JunctionEdge_ne_diag W (i - 1) j 1)
      · intro hsym
        right; right; left
        refine ⟨i - 1, Or.inr ⟨rfl, ?_⟩⟩
        rw [hperm]
        exact (perm_symm_eq_iff _ _ _).mp hsym
    · rw [cc5EdgeC_7_eq, (hc_case _).2.2.1]
      have hperm : cc5PrefixPerm w (i.val + 1) = cc5PrefixPerm w i.val * cc5Tau .C := by
        rw [cc5Perm_step_succ, hW]
      have hperm0 : cc5PrefixPerm w (i.val + 1) 0 = cc5PrefixPerm w i.val 2 := by
        rw [hperm, Equiv.Perm.mul_apply, cc5Tau_C_vals.1]
      constructor
      · rintro (⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, ⟨hj, hc⟩ | ⟨hj, _⟩⟩ | ⟨j, hj, _⟩)
        · exact absurd (cc5EdgeC_7_eq W i hW ▸ hkeq) (hnotP j hjW kidx)
        · exact absurd (cc5EdgeC_7_eq W i hW ▸ hkeq) (hnotC j hjW kidx)
        · obtain ⟨rfl, _⟩ := cc5JunctionEdge_inj W hj
          rw [hperm0] at hc
          exact (perm_symm_eq_iff _ _ _).mpr hc
        · obtain ⟨_, hl⟩ := cc5JunctionEdge_inj W hj
          cases hl
        · exact absurd hj (cc5JunctionEdge_ne_diag W i j 0)
      · intro hsym
        right; right; left
        refine ⟨i, Or.inl ⟨rfl, ?_⟩⟩
        rw [hperm0]
        exact (perm_symm_eq_iff _ _ _).mp hsym
    · rw [cc5EdgeC_8_eq, (hc_case _).2.2.2.1]
      have hperm : cc5PrefixPerm w (i.val + 1) = cc5PrefixPerm w i.val * cc5Tau .C := by
        rw [cc5Perm_step_succ, hW]
      have hperm2 : cc5PrefixPerm w (i.val + 1) 2 = cc5PrefixPerm w i.val 1 := by
        rw [hperm, Equiv.Perm.mul_apply, cc5Tau_C_vals.2.2]
      constructor
      · rintro (⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, ⟨hj, _⟩ | ⟨hj, hc⟩⟩ | ⟨j, hj, _⟩)
        · exact absurd (cc5EdgeC_8_eq W i hW ▸ hkeq) (hnotP j hjW kidx)
        · exact absurd (cc5EdgeC_8_eq W i hW ▸ hkeq) (hnotC j hjW kidx)
        · obtain ⟨_, hl⟩ := cc5JunctionEdge_inj W hj
          cases hl
        · obtain ⟨rfl, _⟩ := cc5JunctionEdge_inj W hj
          rw [hperm2] at hc
          exact (perm_symm_eq_iff _ _ _).mpr hc
        · exact absurd hj (cc5JunctionEdge_ne_diag W i j 1)
      · intro hsym
        right; right; left
        refine ⟨i, Or.inr ⟨rfl, ?_⟩⟩
        rw [hperm2]
        exact (perm_symm_eq_iff _ _ _).mp hsym
    · rw [h9_eq, (hc_case _).2.2.2.2]
      constructor
      · rintro (⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, hjW, kidx, hkeq, _⟩ | ⟨j, ⟨hj, _⟩ | ⟨hj, _⟩⟩ | ⟨j, hj, hc⟩)
        · exact absurd (h9_eq.trans hkeq) (hnotP j hjW kidx)
        · exact absurd (h9_eq.trans hkeq) (hnotC j hjW kidx)
        · exact absurd hj.symm (cc5JunctionEdge_ne_diag W j i 0)
        · exact absurd hj.symm (cc5JunctionEdge_ne_diag W j i 1)
        · obtain hji | hji := (cc5DiagEdge_eq_iff W i j).mp hj
          · subst hji; exact (perm_symm_eq_iff _ _ _).mpr hc
          · subst hji
            rw [cc5Perm_opp_fin] at hc
            exact (perm_symm_eq_iff _ _ _).mpr hc
      · intro hsym
        right; right; right
        exact ⟨i, rfl, (perm_symm_eq_iff _ _ _).mp hsym⟩

/-- `cc5AttainEdges w c` as a certified perfect matching of `D(cc5Rep12 w)`. -/
noncomputable def cc5AttainPM {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter)
    (c : Fin 3) : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph (cc5Rep12 w)) :=
  ⟨cc5AttainEdges w c, by
    classical
    let W := cc5Rep12 w
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rintro ⟨i, u⟩
    rcases (show W i = .P ∨ W i = .C by cases W i <;> simp) with hW | hW
    · have hW' : cc5PoleSize (W i) = 27 := by rw [hW]; rfl
      let u' : Fin 27 := Fin.cast hW' u
      have hu : (⟨i, u⟩ : CC5WordVertex W) = cc5VertP i hW u' := by
        unfold cc5VertP
        exact congrArg (Sigma.mk i) (Fin.ext rfl)
      rw [hu]
      let hadjP_ex : ∀ e, e ∈ (cc5AttainEdges w c).filter (fun e => cc5VertP i hW u' ∈ e) →
          ∃ idx : EdgeIndexP, cc5EdgeP W i hW idx = e := fun e he => by
        have he' := Finset.mem_filter.mp he
        have hadj_e := (cc5WordGraph W).mem_edgeFinset.mp (Finset.filter_subset _ _ he'.1)
        obtain ⟨y, hy⟩ := sym2_mem_exists_other he'.2
        have hadj : (cc5WordGraph W).Adj (cc5VertP i hW u') y := by
          rw [← SimpleGraph.mem_edgeSet, ← hy]; exact hadj_e
        obtain ⟨idx, hidx⟩ := cc5_exists_edgeP_of_adj W i hW u' y hadj
        exact ⟨idx, hidx.trans hy.symm⟩
      have hbij : ((cc5AttainEdges w c).filter fun e => cc5VertP i hW u' ∈ e).card =
          ((pAttainSet ((cc5PrefixPerm w i.val).symm c)).filter fun idx => pIncidentB u' idx = true).card := by
        apply Finset.card_bij (fun e he => Classical.choose (hadjP_ex e he))
        · intro e he
          have he' := Finset.mem_filter.mp he
          have hspec : cc5EdgeP W i hW (Classical.choose (hadjP_ex e he)) = e :=
            Classical.choose_spec (hadjP_ex e he)
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [← cc5Attain_mem_edge_P w c i hW _, hspec]; exact he'.1
          · rw [← cc5EdgeP_mem_iff_incident W i hW u' _, hspec]; exact he'.2
        · intro e1 h1 e2 h2 heq
          have hs1 : cc5EdgeP W i hW (Classical.choose (hadjP_ex e1 h1)) = e1 :=
            Classical.choose_spec (hadjP_ex e1 h1)
          have hs2 : cc5EdgeP W i hW (Classical.choose (hadjP_ex e2 h2)) = e2 :=
            Classical.choose_spec (hadjP_ex e2 h2)
          rw [← hs1, ← hs2, heq]
        · intro idx hidx
          have hidx' := Finset.mem_filter.mp hidx
          have he_mem : cc5EdgeP W i hW idx ∈
              (cc5AttainEdges w c).filter (fun e => cc5VertP i hW u' ∈ e) :=
            Finset.mem_filter.mpr
              ⟨(cc5Attain_mem_edge_P w c i hW idx).mpr hidx'.1,
               (cc5EdgeP_mem_iff_incident W i hW u' idx).mpr hidx'.2⟩
          exact ⟨cc5EdgeP W i hW idx, he_mem,
            cc5EdgeP_injective W i hW (Classical.choose_spec (hadjP_ex _ he_mem))⟩
      rw [hbij]
      exact p_attaining_witness.1 ((cc5PrefixPerm w i.val).symm c) u'
    · have hW' : cc5PoleSize (W i) = 5 := by rw [hW]; rfl
      let u' : Fin 5 := Fin.cast hW' u
      have hu : (⟨i, u⟩ : CC5WordVertex W) = cc5VertC i hW u' := by
        unfold cc5VertC
        exact congrArg (Sigma.mk i) (Fin.ext rfl)
      rw [hu]
      let hadjC_ex : ∀ e, e ∈ (cc5AttainEdges w c).filter (fun e => cc5VertC i hW u' ∈ e) →
          ∃ idx : EdgeIndexC, cc5EdgeC W i hW idx = e := fun e he => by
        have he' := Finset.mem_filter.mp he
        have hadj_e := (cc5WordGraph W).mem_edgeFinset.mp (Finset.filter_subset _ _ he'.1)
        obtain ⟨y, hy⟩ := sym2_mem_exists_other he'.2
        have hadj : (cc5WordGraph W).Adj (cc5VertC i hW u') y := by
          rw [← SimpleGraph.mem_edgeSet, ← hy]; exact hadj_e
        obtain ⟨idx, hidx⟩ := cc5_exists_edgeC_of_adj W i hW u' y hadj
        exact ⟨idx, hidx.trans hy.symm⟩
      have hbij : ((cc5AttainEdges w c).filter fun e => cc5VertC i hW u' ∈ e).card =
          ((cAttainSet' ((cc5PrefixPerm w i.val).symm c)).filter fun idx => cIncidentB u' idx = true).card := by
        apply Finset.card_bij (fun e he => Classical.choose (hadjC_ex e he))
        · intro e he
          have he' := Finset.mem_filter.mp he
          have hspec : cc5EdgeC W i hW (Classical.choose (hadjC_ex e he)) = e :=
            Classical.choose_spec (hadjC_ex e he)
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [← cc5Attain_mem_edge_C w c i hW _, hspec]; exact he'.1
          · rw [← cc5EdgeC_mem_iff_incident W i hW u' _, hspec]; exact he'.2
        · intro e1 h1 e2 h2 heq
          have hs1 : cc5EdgeC W i hW (Classical.choose (hadjC_ex e1 h1)) = e1 :=
            Classical.choose_spec (hadjC_ex e1 h1)
          have hs2 : cc5EdgeC W i hW (Classical.choose (hadjC_ex e2 h2)) = e2 :=
            Classical.choose_spec (hadjC_ex e2 h2)
          rw [← hs1, ← hs2, heq]
        · intro idx hidx
          have hidx' := Finset.mem_filter.mp hidx
          have he_mem : cc5EdgeC W i hW idx ∈
              (cc5AttainEdges w c).filter (fun e => cc5VertC i hW u' ∈ e) :=
            Finset.mem_filter.mpr
              ⟨(cc5Attain_mem_edge_C w c i hW idx).mpr hidx'.1,
               (cc5EdgeC_mem_iff_incident W i hW u' idx).mpr hidx'.2⟩
          exact ⟨cc5EdgeC W i hW idx, he_mem,
            cc5EdgeC_injective W i hW (Classical.choose_spec (hadjC_ex _ he_mem))⟩
      rw [hbij]
      exact cAttainSet'_witness.1 ((cc5PrefixPerm w i.val).symm c) u'⟩

/-- Exact colouring defect `df(D(cc5Rep12 w)) = 3 * cc5CountP (cc5Rep12 w)` (`lem:cc5defect`). -/
theorem cc5_defect_rep12 {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter) :
    ColouringDefectEq (cc5WordGraph (cc5Rep12 w))
      (3 * cc5CountP (cc5Rep12 w)) := by
  let W := cc5Rep12 w
  let G := cc5WordGraph W
  let M0 := cc5AttainPM w 0
  let M1 := cc5AttainPM w 1
  let M2 := cc5AttainPM w 2
  refine ⟨M0, le_antisymm (cc5_maxCovered_three_le W) ?_⟩
  apply maxCovered_three_ge_of_witness G _ M0 M1 M2
  have hSub : M0.val ∪ M1.val ∪ M2.val ⊆ G.edgeFinset :=
    Finset.union_subset (Finset.union_subset M0.property.1 M1.property.1) M2.property.1
  have hUncovSum : G.edgeFinset.card - (M0.val ∪ M1.val ∪ M2.val).card =
      ∑ e ∈ G.edgeFinset, uncov3 W M0 M1 M2 e := by
    have hcov : (M0.val ∪ M1.val ∪ M2.val).card =
        ∑ e ∈ G.edgeFinset, (if e ∈ M0.val ∨ e ∈ M1.val ∨ e ∈ M2.val then 1 else 0) := by
      have : M0.val ∪ M1.val ∪ M2.val =
          G.edgeFinset.filter (fun e => e ∈ M0.val ∨ e ∈ M1.val ∨ e ∈ M2.val) := by
        ext e
        rw [Finset.mem_filter]
        exact ⟨fun h => ⟨hSub h, by simpa only [Finset.mem_union, or_assoc] using h⟩,
          fun h => by simpa only [Finset.mem_union, or_assoc] using h.2⟩
      rw [this, filter_card_eq_sum_ite]
    have hsumG : ∑ e ∈ G.edgeFinset,
        ((if e ∈ M0.val ∨ e ∈ M1.val ∨ e ∈ M2.val then 1 else 0) + uncov3 W M0 M1 M2 e) =
        G.edgeFinset.card := by
      trans ∑ _e ∈ G.edgeFinset, 1
      · apply Finset.sum_congr rfl
        intro e _
        unfold uncov3
        split_ifs <;> rfl
      · simp
    rw [Finset.sum_add_distrib] at hsumG
    omega
  have hPart := cc5EdgePartition W M0 M1 M2
  have hdBlock (i : Fin (2 * (12 * k))) :
      blockDCost W M0 M1 M2 i = if W i = .P then 6 else 0 := by
    have hcases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
    rcases (show W i = .P ∨ W i = .C by cases W i <;> simp) with hW | hW
    · have hpull (c : Fin 3) : pullPM_P W (cc5AttainPM w c) i hW =
          pAttainSet ((cc5PrefixPerm w i.val).symm c) := by
        ext idx
        simp only [pullPM_P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact cc5Attain_mem_edge_P w c i hW idx
      rw [blockDCost_eq_P W M0 M1 M2 i hW]
      simp only [hW, ↓reduceIte, M0, M1, M2, hpull 0, hpull 1, hpull 2]
      let π := (cc5PrefixPerm w i.val).symm
      have hor1 : ∀ idx : EdgeIndexP,
          (idx ∈ pAttainSet (π 0) ∨ idx ∈ pAttainSet (π 1) ∨ idx ∈ pAttainSet (π 2)) ↔
          (idx ∈ pAttainSet 0 ∨ idx ∈ pAttainSet 1 ∨ idx ∈ pAttainSet 2) := by
        intro idx
        have hsurj : ∀ c : Fin 3, ∃ d : Fin 3, π d = c := fun c => ⟨π.symm c, π.apply_symm_apply c⟩
        constructor
        · rintro (h | h | h)
          · rcases hcases (π 0) with h0 | h0 | h0 <;> [exact Or.inl (h0 ▸ h); exact Or.inr (Or.inl (h0 ▸ h)); exact Or.inr (Or.inr (h0 ▸ h))]
          · rcases hcases (π 1) with h1 | h1 | h1 <;> [exact Or.inl (h1 ▸ h); exact Or.inr (Or.inl (h1 ▸ h)); exact Or.inr (Or.inr (h1 ▸ h))]
          · rcases hcases (π 2) with h2 | h2 | h2 <;> [exact Or.inl (h2 ▸ h); exact Or.inr (Or.inl (h2 ▸ h)); exact Or.inr (Or.inr (h2 ▸ h))]
        · rintro (h | h | h)
          · obtain ⟨d, hd⟩ := hsurj 0; rcases hcases d with rfl | rfl | rfl <;> [exact Or.inl (hd.symm ▸ h); exact Or.inr (Or.inl (hd.symm ▸ h)); exact Or.inr (Or.inr (hd.symm ▸ h))]
          · obtain ⟨d, hd⟩ := hsurj 1; rcases hcases d with rfl | rfl | rfl <;> [exact Or.inl (hd.symm ▸ h); exact Or.inr (Or.inl (hd.symm ▸ h)); exact Or.inr (Or.inr (hd.symm ▸ h))]
          · obtain ⟨d, hd⟩ := hsurj 2; rcases hcases d with rfl | rfl | rfl <;> [exact Or.inl (hd.symm ▸ h); exact Or.inr (Or.inl (hd.symm ▸ h)); exact Or.inr (Or.inr (hd.symm ▸ h))]
      have hf1 : (univ.filter fun idx : EdgeIndexP => idx.val < 38 ∧
          (idx ∈ pAttainSet (π 0) ∨ idx ∈ pAttainSet (π 1) ∨ idx ∈ pAttainSet (π 2))).card =
          (univ.filter fun idx : EdgeIndexP => idx.val < 38 ∧
          (idx ∈ pAttainSet 0 ∨ idx ∈ pAttainSet 1 ∨ idx ∈ pAttainSet 2)).card := by
        congr 1; ext idx; simp [hor1 idx]
      have hf2 : (univ.filter fun idx : EdgeIndexP => 38 ≤ idx.val ∧
          (idx ∈ pAttainSet (π 0) ∨ idx ∈ pAttainSet (π 1) ∨ idx ∈ pAttainSet (π 2))).card =
          (univ.filter fun idx : EdgeIndexP => 38 ≤ idx.val ∧
          (idx ∈ pAttainSet 0 ∨ idx ∈ pAttainSet 1 ∨ idx ∈ pAttainSet 2)).card := by
        congr 1; ext idx; simp [hor1 idx]
      have hd_eq : dCostP (pAttainSet (π 0)) (pAttainSet (π 1)) (pAttainSet (π 2)) =
          dCostP (pAttainSet 0) (pAttainSet 1) (pAttainSet 2) := by
        dsimp only [dCostP, coveredLinksP, coveredDanglingP]
        rw [hf1, hf2]
      rw [hd_eq]
      exact p_attaining_witness.2.1
    · have hpull (c : Fin 3) : pullPM_C W (cc5AttainPM w c) i hW =
          cAttainSet' ((cc5PrefixPerm w i.val).symm c) := by
        ext idx
        simp only [pullPM_C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact cc5Attain_mem_edge_C w c i hW idx
      rw [blockDCost_eq_C W M0 M1 M2 i hW]
      simp only [hW, reduceCtorEq, ↓reduceIte, M0, M1, M2, hpull 0, hpull 1, hpull 2]
      let π := (cc5PrefixPerm w i.val).symm
      have hor1 : ∀ idx : EdgeIndexC,
          (idx ∈ cAttainSet' (π 0) ∨ idx ∈ cAttainSet' (π 1) ∨ idx ∈ cAttainSet' (π 2)) ↔
          (idx ∈ cAttainSet' 0 ∨ idx ∈ cAttainSet' 1 ∨ idx ∈ cAttainSet' 2) := by
        intro idx
        have hsurj : ∀ c : Fin 3, ∃ d : Fin 3, π d = c := fun c => ⟨π.symm c, π.apply_symm_apply c⟩
        constructor
        · rintro (h | h | h)
          · rcases hcases (π 0) with h0 | h0 | h0 <;> [exact Or.inl (h0 ▸ h); exact Or.inr (Or.inl (h0 ▸ h)); exact Or.inr (Or.inr (h0 ▸ h))]
          · rcases hcases (π 1) with h1 | h1 | h1 <;> [exact Or.inl (h1 ▸ h); exact Or.inr (Or.inl (h1 ▸ h)); exact Or.inr (Or.inr (h1 ▸ h))]
          · rcases hcases (π 2) with h2 | h2 | h2 <;> [exact Or.inl (h2 ▸ h); exact Or.inr (Or.inl (h2 ▸ h)); exact Or.inr (Or.inr (h2 ▸ h))]
        · rintro (h | h | h)
          · obtain ⟨d, hd⟩ := hsurj 0; rcases hcases d with rfl | rfl | rfl <;> [exact Or.inl (hd.symm ▸ h); exact Or.inr (Or.inl (hd.symm ▸ h)); exact Or.inr (Or.inr (hd.symm ▸ h))]
          · obtain ⟨d, hd⟩ := hsurj 1; rcases hcases d with rfl | rfl | rfl <;> [exact Or.inl (hd.symm ▸ h); exact Or.inr (Or.inl (hd.symm ▸ h)); exact Or.inr (Or.inr (hd.symm ▸ h))]
          · obtain ⟨d, hd⟩ := hsurj 2; rcases hcases d with rfl | rfl | rfl <;> [exact Or.inl (hd.symm ▸ h); exact Or.inr (Or.inl (hd.symm ▸ h)); exact Or.inr (Or.inr (hd.symm ▸ h))]
      have hf1 : (univ.filter fun idx : EdgeIndexC => idx.val < 5 ∧
          (idx ∈ cAttainSet' (π 0) ∨ idx ∈ cAttainSet' (π 1) ∨ idx ∈ cAttainSet' (π 2))).card =
          (univ.filter fun idx : EdgeIndexC => idx.val < 5 ∧
          (idx ∈ cAttainSet' 0 ∨ idx ∈ cAttainSet' 1 ∨ idx ∈ cAttainSet' 2)).card := by
        congr 1; ext idx; simp [hor1 idx]
      have hf2 : (univ.filter fun idx : EdgeIndexC => 5 ≤ idx.val ∧
          (idx ∈ cAttainSet' (π 0) ∨ idx ∈ cAttainSet' (π 1) ∨ idx ∈ cAttainSet' (π 2))).card =
          (univ.filter fun idx : EdgeIndexC => 5 ≤ idx.val ∧
          (idx ∈ cAttainSet' 0 ∨ idx ∈ cAttainSet' 1 ∨ idx ∈ cAttainSet' 2)).card := by
        congr 1; ext idx; simp [hor1 idx]
      have hd_eq : dCostC (cAttainSet' (π 0)) (cAttainSet' (π 1)) (cAttainSet' (π 2)) =
          dCostC (cAttainSet' 0) (cAttainSet' 1) (cAttainSet' 2) := by
        dsimp only [dCostC]
        rw [hf1, hf2]
      rw [hd_eq]
      exact cAttainSet'_witness.2.1
  have hSumB : ∑ i : Fin (2 * (12 * k)), blockDCost W M0 M1 M2 i = 6 * cc5CountP W := by
    simp_rw [hdBlock]
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun i => W i = .P) (f := fun _ => 6)]
    rw [Finset.sum_const, smul_eq_mul, cc5CountP]
    ring
  rw [hSumB, ← hUncovSum] at hPart
  dsimp only [G, W] at hSub hPart hUncovSum
  omega

/-- Coverage ratio `m_3(D(cc5Rep12 w)) = (25 a + 5 b) / (27 a + 5 b)` for `a = cc5CountP w`, `b = cc5CountC w`. -/
theorem cc5_coverage_ratio_rep12 {k : Nat} [NeZero k] (w : Fin (2 * k) → CC5Letter) :
    CoverageRatioEq (cc5WordGraph (cc5Rep12 w))
      ((27 * cc5CountP w + 5 * cc5CountC w) - 2 * cc5CountP w)
      (27 * cc5CountP w + 5 * cc5CountC w) := by
  have hk := NeZero.pos k
  let W := cc5Rep12 w
  let G := cc5WordGraph W
  obtain ⟨hpm, hcov⟩ := cc5_defect_rep12 w
  refine ⟨hpm, ?_⟩
  have hcub := cc5WordGraph_cubic W
  have hedge := cubic_edge_count G hcub
  rw [cc5WordVertex_card, cc5CountP_rep12 w, cc5CountC_rep12 w] at hedge
  have hP : cc5CountP W = 12 * cc5CountP w := cc5CountP_rep12 w
  have hE : G.edgeFinset.card = 18 * (27 * cc5CountP w + 5 * cc5CountC w) := by omega
  have h3d : 3 * cc5CountP W ≤ G.edgeFinset.card := by omega
  dsimp only [G, W] at hE h3d
  rw [hcov, hE, hP]
  zify [show 3 * (12 * cc5CountP w) ≤ 18 * (27 * cc5CountP w + 5 * cc5CountC w) by omega,
    show 2 * cc5CountP w ≤ 27 * cc5CountP w + 5 * cc5CountC w by omega]
  ring

end SnarkBounds.DefectRatio
