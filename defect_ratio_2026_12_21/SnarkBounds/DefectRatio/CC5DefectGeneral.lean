module

public import SnarkBounds.DefectRatio.CC5Defect
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Colouring defect of `D(W)` for `W = w^12` with arbitrary period (`lem:cc5defect`)

Generalisation of `SnarkBounds.DefectRatio.cc5_defect_rep12` (CC5Defect.lean) from even-length
periods `2 * k` to an arbitrary period `L >= 1`. The 12-fold repetition `cc5RepL w` of a word
`w : Fin L -> CC5Letter` has length `2 * (6 * L)`, so `D(cc5RepL w)` is well defined for every
`L`, odd or even. The chain of CC5Defect.lean (permutation argument with `pi^6 = 1` and the
half-length shift `6 * L`) is copied with the period replaced by `L`. The generic helpers it uses
are imported from CC5Defect.lean (they are public there).

Main result: `cc5_defect_general` (and `cc5_defect_paper`, the statement of `lem:cc5defect`).
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph


/-- `12`-fold repetition of a non-empty word `w` (`[NeZero L]`). -/
def cc5RepL {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter) :
    Fin (2 * (6 * L)) → CC5Letter :=
  fun i => w ⟨i.val % (L), Nat.mod_lt _ (by have := NeZero.pos L; omega)⟩

instance (L : Nat) [NeZero L] : NeZero (6 * L) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne L)⟩

/-- `cc5CountP (cc5RepL w) = 12 * cc5CountP w`. -/
theorem cc5CountP_repL {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter) :
    cc5CountP (cc5RepL w) = 12 * cc5CountP w := by
  have hk := NeZero.pos L
  unfold cc5CountP
  have hcard : (univ.filter fun i : Fin (2 * (6 * L)) => cc5RepL w i = .P).card =
      ((univ : Finset (Fin 12)) ×ˢ univ.filter (fun j : Fin (L) => w j = .P)).card := by
    apply Finset.card_bij (fun i _ =>
      (⟨i.val / (L), by have := i.isLt; exact Nat.div_lt_of_lt_mul (by omega)⟩,
       ⟨i.val % (L), Nat.mod_lt _ (by omega)⟩))
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hi ⊢
      exact hi
    · intro i1 _ i2 _ heq
      have hd := congrArg (fun p : Fin 12 × Fin (L) => p.1.val) heq
      have hm := congrArg (fun p : Fin 12 × Fin (L) => p.2.val) heq
      dsimp at hd hm
      apply Fin.ext
      have e1 := Nat.div_add_mod i1.val (L)
      have e2 := Nat.div_add_mod i2.val (L)
      rw [← e1, ← e2, hd, hm]
    · intro ⟨q, r⟩ hqr
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hqr
      let i : Fin (2 * (6 * L)) := ⟨q.val * (L) + r.val, by
        have hq := q.isLt; have hr := r.isLt; nlinarith⟩
      have hdiv : i.val / (L) = q.val := by
        dsimp [i]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt r.isLt, Nat.zero_add]
      have hmod : i.val % (L) = r.val := by
        dsimp [i]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp [cc5RepL]
        have hr_eq : (⟨i.val % (L), Nat.mod_lt _ (by omega)⟩ : Fin (L)) = r := Fin.ext hmod
        rw [hr_eq]; exact hqr
      · apply Prod.ext <;> exact Fin.ext (by assumption)
  rw [hcard, Finset.card_product, Finset.card_fin]

/-- `cc5CountC (cc5RepL w) = 12 * cc5CountC w`. -/
theorem cc5CountC_repL {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter) :
    cc5CountC (cc5RepL w) = 12 * cc5CountC w := by
  have h1 := cc5CountP_add_countC (cc5RepL w)
  have h2 := cc5CountP_add_countC w
  rw [cc5CountP_repL w] at h1
  omega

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
def cc5PrefixPermL {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter) :
    Nat → Equiv.Perm (Fin 3)
  | 0 => 1
  | r + 1 => cc5PrefixPermL w r * cc5Tau (w ⟨r % (L), Nat.mod_lt _ (by have := NeZero.pos L; omega)⟩)

private def cc5SegmentPerm {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (r : Nat) : Nat → Equiv.Perm (Fin 3)
  | 0 => 1
  | t + 1 => cc5SegmentPerm w r t * cc5Tau (w ⟨(r + t) % (L), Nat.mod_lt _ (by have := NeZero.pos L; omega)⟩)

private theorem cc5PrefixPerm_add {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (r t : Nat) :
    cc5PrefixPermL w (r + t) = cc5PrefixPermL w r * cc5SegmentPerm w r t := by
  induction t with
  | zero => simp [cc5SegmentPerm]
  | succ t ih =>
    rw [← Nat.add_assoc, cc5PrefixPermL, ih, cc5SegmentPerm, mul_assoc]

private theorem cc5SegmentPerm_add_period {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (r t : Nat) :
    cc5SegmentPerm w (r + L) t = cc5SegmentPerm w r t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [cc5SegmentPerm, ih]
    refine congrArg (fun x => cc5SegmentPerm w r t * cc5Tau (w x)) ?_
    apply Fin.ext
    dsimp
    rw [show r + L + t = (r + t) + 1 * (L) by omega, Nat.add_mul_mod_self_right]

private theorem cc5PrefixPerm_add_six_periods {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (r : Nat) :
    cc5PrefixPermL w (r + 6 * (L)) = cc5PrefixPermL w r := by
  have hseg : ∀ q' : Nat,
      cc5SegmentPerm w (r + q' * (L)) (L) = cc5SegmentPerm w r (L) := by
    intro q'
    induction q' with
    | zero => simp
    | succ q' ihq =>
      rw [show r + (q' + 1) * (L) = (r + q' * (L)) + L by ring,
        cc5SegmentPerm_add_period, ihq]
  have hstep : ∀ q : Nat,
      cc5PrefixPermL w (r + q * (L)) =
        cc5PrefixPermL w r * (cc5SegmentPerm w r (L)) ^ q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + (q + 1) * (L) = (r + q * (L)) + L by ring,
        cc5PrefixPerm_add, ih, hseg q, pow_succ, mul_assoc]
  rw [hstep 6, perm_fin3_pow_six, mul_one]

private theorem cc5PrefixPerm_periodic {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (r : Nat) :
    cc5PrefixPermL w (r + 2 * (6 * L)) = cc5PrefixPermL w r := by
  rw [show r + 2 * (6 * L) = (r + 6 * (L)) + 6 * (L) by omega,
    cc5PrefixPerm_add_six_periods, cc5PrefixPerm_add_six_periods]

private theorem cc5PrefixPerm_mod {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (r : Nat) :
    cc5PrefixPermL w (r % (2 * (6 * L))) = cc5PrefixPermL w r := by
  have hm := Nat.div_add_mod r (2 * (6 * L))
  have hdiv : ∀ q : Nat, cc5PrefixPermL w (2 * (6 * L) * q + r % (2 * (6 * L))) =
      cc5PrefixPermL w (r % (2 * (6 * L))) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (6 * L) * (q + 1) + r % (2 * (6 * L)) =
          (2 * (6 * L) * q + r % (2 * (6 * L))) + 2 * (6 * L) by ring,
        cc5PrefixPerm_periodic, ih]
  rw [← hdiv (r / (2 * (6 * L))), hm]

/-- Explicit attaining matching `c` on `cc5WordGraph (cc5RepL w)`. -/
noncomputable def cc5AttainEdgesL {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (c : Fin 3) : Finset (Sym2 (CC5WordVertex (cc5RepL w))) :=
  let W := cc5RepL w
  (cc5WordGraph W).edgeFinset.filter fun e =>
    (∃ (i : Fin (2 * (6 * L))) (hW : W i = .P) (idx : Fin 38),
      e = cc5EdgeP W i hW ⟨idx.val, by omega⟩ ∧
        (⟨idx.val, by omega⟩ : EdgeIndexP) ∈ pAttainSet ((cc5PrefixPermL w i.val).symm c)) ∨
    (∃ (i : Fin (2 * (6 * L))) (hW : W i = .C) (idx : Fin 5),
      e = cc5EdgeC W i hW ⟨idx.val, by omega⟩ ∧
        (⟨idx.val, by omega⟩ : EdgeIndexC) ∈ cAttainSet' ((cc5PrefixPermL w i.val).symm c)) ∨
    (∃ i : Fin (2 * (6 * L)),
      (e = cc5JunctionEdge W i 0 ∧ c = cc5PrefixPermL w (i.val + 1) 0) ∨
      (e = cc5JunctionEdge W i 1 ∧ c = cc5PrefixPermL w (i.val + 1) 2)) ∨
    (∃ i : Fin (2 * (6 * L)),
      e = cc5DiagEdge W i ∧ c = cc5PrefixPermL w i.val 2)

private theorem cc5Perm_step_succ {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (i : Fin (2 * (6 * L))) :
    cc5PrefixPermL w (i.val + 1) =
      cc5PrefixPermL w i.val * cc5Tau (cc5RepL w i) := rfl

private theorem cc5Perm_succ_fin {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (i : Fin (2 * (6 * L))) :
    cc5PrefixPermL w (i + 1).val = cc5PrefixPermL w (i.val + 1) := by
  have hk := NeZero.pos L
  dsimp [Fin.val_add]
  rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * (6 * L)), cc5PrefixPerm_mod]

private theorem cc5Perm_opp_fin {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (i : Fin (2 * (6 * L))) :
    cc5PrefixPermL w (cc5Opp i).val = cc5PrefixPermL w i.val := by
  dsimp [cc5Opp, Fin.val_add]
  rw [cc5PrefixPerm_mod, show i.val + 6 * L = i.val + 6 * (L) by ring,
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

private theorem cc5Attain_mem_edge_P {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (c : Fin 3) (i : Fin (2 * (6 * L))) (hW : cc5RepL w i = .P) (idx : EdgeIndexP) :
    cc5EdgeP (cc5RepL w) i hW idx ∈ cc5AttainEdgesL w c ↔
      idx ∈ pAttainSet ((cc5PrefixPermL w i.val).symm c) := by
  let W := cc5RepL w
  have hmem : cc5EdgeP W i hW idx ∈ (cc5WordGraph W).edgeFinset :=
    cc5EdgeP_mem_edgeFinset W i hW idx
  simp only [cc5AttainEdgesL, Finset.mem_filter]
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
    have hnotP (j : Fin (2 * (6 * L))) (hjW : W j = .P) (kidx : Fin 38) :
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
    have hnotC (j : Fin (2 * (6 * L))) (hjW : W j = .C) (kidx : Fin 5) :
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
      have hperm : cc5PrefixPermL w ((i - 1).val + 1) = cc5PrefixPermL w i.val := by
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
      have hperm : cc5PrefixPermL w ((i - 1).val + 1) = cc5PrefixPermL w i.val := by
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
      have hperm : cc5PrefixPermL w (i.val + 1) = cc5PrefixPermL w i.val * cc5Tau .P := by
        rw [cc5Perm_step_succ, hW]
      have hperm0 : cc5PrefixPermL w (i.val + 1) 0 = cc5PrefixPermL w i.val 1 := by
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
      have hperm : cc5PrefixPermL w (i.val + 1) = cc5PrefixPermL w i.val * cc5Tau .P := by
        rw [cc5Perm_step_succ, hW]
      have hperm2 : cc5PrefixPermL w (i.val + 1) 2 = cc5PrefixPermL w i.val 2 := by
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

private theorem cc5Attain_mem_edge_C {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (c : Fin 3) (i : Fin (2 * (6 * L))) (hW : cc5RepL w i = .C) (idx : EdgeIndexC) :
    cc5EdgeC (cc5RepL w) i hW idx ∈ cc5AttainEdgesL w c ↔
      idx ∈ cAttainSet' ((cc5PrefixPermL w i.val).symm c) := by
  let W := cc5RepL w
  have hmem : cc5EdgeC W i hW idx ∈ (cc5WordGraph W).edgeFinset :=
    cc5EdgeC_mem_edgeFinset W i hW idx
  simp only [cc5AttainEdgesL, Finset.mem_filter]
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
    have hnotP (j : Fin (2 * (6 * L))) (hjW : W j = .P) (kidx : Fin 38) :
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
    have hnotC (j : Fin (2 * (6 * L))) (hjW : W j = .C) (kidx : Fin 5) :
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
      have hperm : cc5PrefixPermL w ((i - 1).val + 1) = cc5PrefixPermL w i.val := by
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
      have hperm : cc5PrefixPermL w ((i - 1).val + 1) = cc5PrefixPermL w i.val := by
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
      have hperm : cc5PrefixPermL w (i.val + 1) = cc5PrefixPermL w i.val * cc5Tau .C := by
        rw [cc5Perm_step_succ, hW]
      have hperm0 : cc5PrefixPermL w (i.val + 1) 0 = cc5PrefixPermL w i.val 2 := by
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
      have hperm : cc5PrefixPermL w (i.val + 1) = cc5PrefixPermL w i.val * cc5Tau .C := by
        rw [cc5Perm_step_succ, hW]
      have hperm2 : cc5PrefixPermL w (i.val + 1) 2 = cc5PrefixPermL w i.val 1 := by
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

/-- `cc5AttainEdgesL w c` as a certified perfect matching of `D(cc5RepL w)`. -/
noncomputable def cc5AttainPML {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter)
    (c : Fin 3) : Cubic.Matching.PerfectMatchingEdges (cc5WordGraph (cc5RepL w)) :=
  ⟨cc5AttainEdgesL w c, by
    classical
    let W := cc5RepL w
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rintro ⟨i, u⟩
    rcases (show W i = .P ∨ W i = .C by cases W i <;> simp) with hW | hW
    · have hW' : cc5PoleSize (W i) = 27 := by rw [hW]; rfl
      let u' : Fin 27 := Fin.cast hW' u
      have hu : (⟨i, u⟩ : CC5WordVertex W) = cc5VertP i hW u' := by
        unfold cc5VertP
        exact congrArg (Sigma.mk i) (Fin.ext rfl)
      rw [hu]
      let hadjP_ex : ∀ e, e ∈ (cc5AttainEdgesL w c).filter (fun e => cc5VertP i hW u' ∈ e) →
          ∃ idx : EdgeIndexP, cc5EdgeP W i hW idx = e := fun e he => by
        have he' := Finset.mem_filter.mp he
        have hadj_e := (cc5WordGraph W).mem_edgeFinset.mp (Finset.filter_subset _ _ he'.1)
        obtain ⟨y, hy⟩ := sym2_mem_exists_other he'.2
        have hadj : (cc5WordGraph W).Adj (cc5VertP i hW u') y := by
          rw [← SimpleGraph.mem_edgeSet, ← hy]; exact hadj_e
        obtain ⟨idx, hidx⟩ := cc5_exists_edgeP_of_adj W i hW u' y hadj
        exact ⟨idx, hidx.trans hy.symm⟩
      have hbij : ((cc5AttainEdgesL w c).filter fun e => cc5VertP i hW u' ∈ e).card =
          ((pAttainSet ((cc5PrefixPermL w i.val).symm c)).filter fun idx => pIncidentB u' idx = true).card := by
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
              (cc5AttainEdgesL w c).filter (fun e => cc5VertP i hW u' ∈ e) :=
            Finset.mem_filter.mpr
              ⟨(cc5Attain_mem_edge_P w c i hW idx).mpr hidx'.1,
               (cc5EdgeP_mem_iff_incident W i hW u' idx).mpr hidx'.2⟩
          exact ⟨cc5EdgeP W i hW idx, he_mem,
            cc5EdgeP_injective W i hW (Classical.choose_spec (hadjP_ex _ he_mem))⟩
      rw [hbij]
      exact p_attaining_witness.1 ((cc5PrefixPermL w i.val).symm c) u'
    · have hW' : cc5PoleSize (W i) = 5 := by rw [hW]; rfl
      let u' : Fin 5 := Fin.cast hW' u
      have hu : (⟨i, u⟩ : CC5WordVertex W) = cc5VertC i hW u' := by
        unfold cc5VertC
        exact congrArg (Sigma.mk i) (Fin.ext rfl)
      rw [hu]
      let hadjC_ex : ∀ e, e ∈ (cc5AttainEdgesL w c).filter (fun e => cc5VertC i hW u' ∈ e) →
          ∃ idx : EdgeIndexC, cc5EdgeC W i hW idx = e := fun e he => by
        have he' := Finset.mem_filter.mp he
        have hadj_e := (cc5WordGraph W).mem_edgeFinset.mp (Finset.filter_subset _ _ he'.1)
        obtain ⟨y, hy⟩ := sym2_mem_exists_other he'.2
        have hadj : (cc5WordGraph W).Adj (cc5VertC i hW u') y := by
          rw [← SimpleGraph.mem_edgeSet, ← hy]; exact hadj_e
        obtain ⟨idx, hidx⟩ := cc5_exists_edgeC_of_adj W i hW u' y hadj
        exact ⟨idx, hidx.trans hy.symm⟩
      have hbij : ((cc5AttainEdgesL w c).filter fun e => cc5VertC i hW u' ∈ e).card =
          ((cAttainSet' ((cc5PrefixPermL w i.val).symm c)).filter fun idx => cIncidentB u' idx = true).card := by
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
              (cc5AttainEdgesL w c).filter (fun e => cc5VertC i hW u' ∈ e) :=
            Finset.mem_filter.mpr
              ⟨(cc5Attain_mem_edge_C w c i hW idx).mpr hidx'.1,
               (cc5EdgeC_mem_iff_incident W i hW u' idx).mpr hidx'.2⟩
          exact ⟨cc5EdgeC W i hW idx, he_mem,
            cc5EdgeC_injective W i hW (Classical.choose_spec (hadjC_ex _ he_mem))⟩
      rw [hbij]
      exact cAttainSet'_witness.1 ((cc5PrefixPermL w i.val).symm c) u'⟩

/-- Exact colouring defect `df(D(cc5RepL w)) = 3 * cc5CountP (cc5RepL w)` (`lem:cc5defect`). -/
theorem cc5_defect_repL {L : Nat} [NeZero L] (w : Fin (L) → CC5Letter) :
    ColouringDefectEq (cc5WordGraph (cc5RepL w))
      (3 * cc5CountP (cc5RepL w)) := by
  let W := cc5RepL w
  let G := cc5WordGraph W
  let M0 := cc5AttainPML w 0
  let M1 := cc5AttainPML w 1
  let M2 := cc5AttainPML w 2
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
  have hdBlock (i : Fin (2 * (6 * L))) :
      blockDCost W M0 M1 M2 i = if W i = .P then 6 else 0 := by
    have hcases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
    rcases (show W i = .P ∨ W i = .C by cases W i <;> simp) with hW | hW
    · have hpull (c : Fin 3) : pullPM_P W (cc5AttainPML w c) i hW =
          pAttainSet ((cc5PrefixPermL w i.val).symm c) := by
        ext idx
        simp only [pullPM_P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact cc5Attain_mem_edge_P w c i hW idx
      rw [blockDCost_eq_P W M0 M1 M2 i hW]
      simp only [hW, ↓reduceIte, M0, M1, M2, hpull 0, hpull 1, hpull 2]
      let π := (cc5PrefixPermL w i.val).symm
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
    · have hpull (c : Fin 3) : pullPM_C W (cc5AttainPML w c) i hW =
          cAttainSet' ((cc5PrefixPermL w i.val).symm c) := by
        ext idx
        simp only [pullPM_C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact cc5Attain_mem_edge_C w c i hW idx
      rw [blockDCost_eq_C W M0 M1 M2 i hW]
      simp only [hW, reduceCtorEq, ↓reduceIte, M0, M1, M2, hpull 0, hpull 1, hpull 2]
      let π := (cc5PrefixPermL w i.val).symm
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
  have hSumB : ∑ i : Fin (2 * (6 * L)), blockDCost W M0 M1 M2 i = 6 * cc5CountP W := by
    simp_rw [hdBlock]
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun i => W i = .P) (f := fun _ => 6)]
    rw [Finset.sum_const, smul_eq_mul, cc5CountP]
    ring
  rw [hSumB, ← hUncovSum] at hPart
  dsimp only [G, W] at hSub hPart hUncovSum
  omega


/-! ## Main results -/

/-- `12`-fold repetition of an arbitrary non-empty word: exact colouring defect `3 * cc5CountP`. -/
theorem cc5_defect_general {L : Nat} [NeZero L] (w : Fin L -> CC5Letter) :
    ColouringDefectEq (cc5WordGraph (cc5RepL w)) (3 * cc5CountP (cc5RepL w)) :=
  cc5_defect_repL w

end SnarkBounds.DefectRatio
