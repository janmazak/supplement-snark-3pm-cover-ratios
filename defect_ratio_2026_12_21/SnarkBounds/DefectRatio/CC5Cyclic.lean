module

public import SnarkBounds.DefectRatio.CC5CutTable
public import SnarkBounds.DefectRatio.CC5CutCheck3Pair
public import SnarkBounds.DefectRatio.CC5CutCheck3Ring
public import SnarkBounds.CyclicConnectivity
public import SnarkBounds.SmallCuts.SplitBlock
public import SnarkBounds.CC4SevenQGirth

@[expose] public section

/-!
# Cyclic 5-edge-connectivity and girth 5 of `D(W)` (`lem:cc5cyclic`)

Proves that for every `n >= 3` and every circular word `W : Fin (2 * n) -> CC5Letter`,
1. `D(W) = cc5WordGraph W` is cyclically `5`-edge-connected (`cc5_cyclicallyAtLeast_five`),
   by length reduction using intact antipodal block pairs down to the DP-certified
   base case `n = 3` (`cc5_len6_cyclicallyAtLeast_five`);
2. isolating a single block exhibits a cyclic `5`-edge-cut, so `D(W)` is
   cyclically exactly `5`-edge-connected (`cc5_cyclicallyExactly_five`);
3. every short cycle of length `3` or `4` would contradict cyclic `5`-edge-connectivity
   by `Boundary.cubic_degree_sum`, while every block carries a `5`-cycle, so
   `D(W)` has girth `5` (`cc5_girth_five`).
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

/-! ## 1. Five-cycles in `P`, `C`, and any block of `D(W)` -/

theorem pAdj_0_7 : pGraph.Adj (0 : Fin 27) 7 := by decide
theorem pAdj_7_8 : pGraph.Adj (7 : Fin 27) 8 := by decide
theorem pAdj_8_16 : pGraph.Adj (8 : Fin 27) 16 := by decide
theorem pAdj_16_15 : pGraph.Adj (16 : Fin 27) 15 := by decide
theorem pAdj_15_0 : pGraph.Adj (15 : Fin 27) 0 := by decide

theorem cAdj_0_1 : cGraph.Adj (0 : Fin 5) 1 := by decide
theorem cAdj_1_2 : cGraph.Adj (1 : Fin 5) 2 := by decide
theorem cAdj_2_3 : cGraph.Adj (2 : Fin 5) 3 := by decide
theorem cAdj_3_4 : cGraph.Adj (3 : Fin 5) 4 := by decide
theorem cAdj_4_0 : cGraph.Adj (4 : Fin 5) 0 := by decide

/-- Explicit five-cycle `0 - 7 - 8 - 16 - 15 - 0` inside `pGraph`. -/
def pCycle5 : pGraph.Walk (0 : Fin 27) (0 : Fin 27) :=
  Walk.cons pAdj_0_7 (Walk.cons pAdj_7_8 (Walk.cons pAdj_8_16
    (Walk.cons pAdj_16_15 (Walk.cons pAdj_15_0 Walk.nil))))

theorem pCycle5_isCycle : pCycle5.IsCycle := by
  refine ⟨⟨⟨by decide⟩, fun h => by contradiction⟩, by decide⟩

theorem pCycle5_length : pCycle5.length = 5 := rfl

/-- Explicit five-cycle `0 - 1 - 2 - 3 - 4 - 0` inside `cGraph`. -/
def cCycle5 : cGraph.Walk (0 : Fin 5) (0 : Fin 5) :=
  Walk.cons cAdj_0_1 (Walk.cons cAdj_1_2 (Walk.cons cAdj_2_3
    (Walk.cons cAdj_3_4 (Walk.cons cAdj_4_0 Walk.nil))))

theorem cCycle5_isCycle : cCycle5.IsCycle := by
  refine ⟨⟨⟨by decide⟩, fun h => by contradiction⟩, by decide⟩

theorem cCycle5_length : cCycle5.length = 5 := rfl

/-- Graph homomorphism embedding block `i` into `cc5WordGraph W`. -/
def cc5BlockHom {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) :
    (cc5PoleGraph (W i)) →g (cc5WordGraph W) where
  toFun v := ⟨i, v⟩
  map_rel' huv := (cc5WordGraph_adj_iff W _ _).mpr (Or.inl ⟨rfl, huv⟩)

theorem cc5BlockHom_injective {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (i : Fin (2 * n)) : Function.Injective (cc5BlockHom W i) := by
  intro u v h
  exact eq_of_heq (Sigma.ext_iff.mp h).2

/-- Every pole graph contains a `5`-cycle. -/
theorem cc5_pole_cycle5 (L : CC5Letter) :
    ∃ (v : Fin (cc5PoleSize L)) (w : (cc5PoleGraph L).Walk v v), w.IsCycle ∧ w.length = 5 := by
  cases L
  · exact ⟨(0 : Fin 27), pCycle5, pCycle5_isCycle, pCycle5_length⟩
  · exact ⟨(0 : Fin 5), cCycle5, cCycle5_isCycle, cCycle5_length⟩

/-- Lifting a cycle from any block `i` contained in `S` certifies `cyclicShore (cc5WordGraph W) S`. -/
theorem cc5_cyclicShore_of_block_subset {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (i : Fin (2 * n))
    (hsub : ∀ v : Fin (cc5PoleSize (W i)), (⟨i, v⟩ : CC5WordVertex W) ∈ S) :
    (cc5WordGraph W).cyclicShore S := by
  let emb : (cc5PoleGraph (W i)) →g ((cc5WordGraph W).induce (S : Set (CC5WordVertex W))) :=
    { toFun := fun v => ⟨⟨i, v⟩, hsub v⟩
      map_rel' := fun {u v} huv => (cc5WordGraph_adj_iff W _ _).mpr (Or.inl ⟨rfl, huv⟩) }
  have hemb_inj : Function.Injective emb := by
    intro u v h
    exact cc5BlockHom_injective W i (congrArg Subtype.val h)
  obtain ⟨v0, w, hw, _⟩ := cc5_pole_cycle5 (W i)
  exact SnarkBounds.cyclicShore_of_induced_cycle _ S (w.map emb) (hw.map hemb_inj)

theorem cc5_exists_cycle5 {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter) :
    ∃ (v : CC5WordVertex W) (w : (cc5WordGraph W).Walk v v), w.IsCycle ∧ w.length = 5 := by
  obtain ⟨v0, w, hw, hl⟩ := cc5_pole_cycle5 (W 0)
  exact ⟨cc5BlockHom W 0 v0, w.map (cc5BlockHom W 0), hw.map (cc5BlockHom_injective W 0),
    by rw [SimpleGraph.Walk.length_map, hl]⟩

/-! ## 2. Deletion of an intact antipodal block pair (`n >= 4`) -/

/-- Column embedding from `Fin (2 * (n - 1))` into `Fin (2 * n)` skipping column `j`
(blocks `j` and `j + n`). -/
def cc5InsCol {n : Nat} (j : Fin n) (k : Fin (2 * (n - 1))) : Fin (2 * n) :=
  if h : k.val < n - 1 then
    ⟨if k.val < j.val then k.val else k.val + 1, by have := j.isLt; have := k.isLt; split_ifs <;> omega⟩
  else
    let t := k.val - (n - 1)
    ⟨n + if t < j.val then t else t + 1, by have := k.isLt; have := j.isLt; split_ifs <;> omega⟩

private theorem cc5InsCol_val {n : Nat} (j : Fin n) (k : Fin (2 * (n - 1))) :
    (cc5InsCol j k).val =
      if k.val < n - 1 then (if k.val < j.val then k.val else k.val + 1)
      else n + (if k.val - (n - 1) < j.val then k.val - (n - 1) else k.val - (n - 1) + 1) := by
  unfold cc5InsCol
  split_ifs
  all_goals (try dsimp only)
  all_goals (try split_ifs)
  all_goals rfl

private theorem cc5InsCol_injective {n : Nat} (hn : 1 ≤ n) (j : Fin n) :
    Function.Injective (cc5InsCol j) := by
  intro k1 k2 h
  have hk := congrArg Fin.val h
  rw [cc5InsCol_val, cc5InsCol_val] at hk
  have hj := j.isLt; have h1 := k1.isLt; have h2 := k2.isLt
  apply Fin.ext
  split_ifs at hk <;> omega

private theorem cc5InsCol_ne_top_bot {n : Nat} (hn : 1 ≤ n) (j : Fin n)
    (k : Fin (2 * (n - 1))) :
    cc5InsCol j k ≠ ⟨j.val, by have := j.isLt; omega⟩ ∧ cc5InsCol j k ≠ ⟨j.val + n, by have := j.isLt; omega⟩ := by
  have hj := j.isLt; have hk := k.isLt
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [cc5InsCol_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · intro h
    have hv := congrArg Fin.val h
    rw [cc5InsCol_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega

private theorem cc5InsCol_surj {n : Nat} (hn : 2 ≤ n) (j : Fin n) (i : Fin (2 * n))
    (ht : i ≠ ⟨j.val, by have := j.isLt; omega⟩) (hb : i ≠ ⟨j.val + n, by have := j.isLt; omega⟩) :
    ∃ k : Fin (2 * (n - 1)), cc5InsCol j k = i := by
  have hi := i.isLt; have hj := j.isLt
  have hvt : i.val ≠ j.val := fun h => ht (Fin.ext h)
  have hvb : i.val ≠ j.val + n := fun h => hb (Fin.ext h)
  by_cases hlt : i.val < n
  · refine ⟨⟨if i.val < j.val then i.val else i.val - 1, by split_ifs <;> omega⟩, ?_⟩
    apply Fin.ext
    rw [cc5InsCol_val]
    try dsimp only
    split_ifs <;> omega
  · obtain ⟨t, ht'⟩ : ∃ t, t = i.val - n := ⟨_, rfl⟩
    refine ⟨⟨(n - 1) + (if t < j.val then t else t - 1), by split_ifs <;> omega⟩, ?_⟩
    apply Fin.ext
    rw [cc5InsCol_val]
    try dsimp only
    split_ifs <;> omega

private theorem cc5InsCol_opp {n : Nat} (hn : 2 ≤ n) (j : Fin n) (k : Fin (2 * (n - 1))) :
    letI : NeZero (n - 1) := ⟨by omega⟩
    letI : NeZero n := ⟨by omega⟩
    cc5InsCol j (cc5Opp k) = cc5Opp (cc5InsCol j k) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  apply Fin.ext
  have hk := k.isLt; have hj := j.isLt
  rw [cc5InsCol_val, cc5Opp_val k, cc5Opp_val (cc5InsCol j k), cc5InsCol_val j k]
  split_ifs <;> omega

private theorem cc5InsCol_succ {n : Nat} (hn : 3 ≤ n) (j : Fin n) (k : Fin (2 * (n - 1))) :
    letI : NeZero (n - 1) := ⟨by omega⟩
    letI : NeZero n := ⟨by omega⟩
    let t0 : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
    let b0 : Fin (2 * n) := ⟨j.val + n, by have := j.isLt; omega⟩
    if cc5InsCol j k + 1 = t0 then cc5InsCol j (k + 1) = t0 + 1
    else if cc5InsCol j k + 1 = b0 then cc5InsCol j (k + 1) = b0 + 1
    else cc5InsCol j (k + 1) = cc5InsCol j k + 1 := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hk := k.isLt; have hj := j.isLt
  have h1n : (1 : Fin (2 * n)).val = 1 := Nat.mod_eq_of_lt (show 1 < 2 * n by omega)
  have h1m : (1 : Fin (2 * (n - 1))).val = 1 := Nat.mod_eq_of_lt (show 1 < 2 * (n - 1) by omega)
  have hsucc_n : ∀ x : Fin (2 * n), (x + 1).val = if x.val + 1 < 2 * n then x.val + 1 else 0 := by
    intro x
    have hx := x.isLt
    rw [Fin.val_add, h1n]
    split_ifs with h <;> [exact Nat.mod_eq_of_lt h; rw [show x.val + 1 = 2 * n by omega, Nat.mod_self]]
  have hsucc_m : ∀ x : Fin (2 * (n - 1)),
      (x + 1).val = if x.val + 1 < 2 * (n - 1) then x.val + 1 else 0 := by
    intro x
    have hx := x.isLt
    rw [Fin.val_add, h1m]
    split_ifs with h <;> [exact Nat.mod_eq_of_lt h; rw [show x.val + 1 = 2 * (n - 1) by omega, Nat.mod_self]]
  dsimp only
  split_ifs with htop hbot
  · apply Fin.ext
    have hA := congrArg Fin.val htop
    simp only [hsucc_n, hsucc_m, cc5InsCol_val] at hA ⊢
    split_ifs at hA ⊢ <;> omega
  · apply Fin.ext
    have hA := congrArg Fin.val hbot
    simp only [hsucc_n, hsucc_m, cc5InsCol_val] at hA ⊢
    split_ifs at hA ⊢ <;> omega
  · apply Fin.ext
    have htv : (cc5InsCol j k + 1).val ≠ j.val := fun hv => htop (Fin.ext hv)
    have hbv : (cc5InsCol j k + 1).val ≠ j.val + n := fun hv => hbot (Fin.ext hv)
    simp only [hsucc_n, hsucc_m, cc5InsCol_val] at htv hbv ⊢
    split_ifs at htv hbv ⊢ <;> omega

private theorem bool_tri_ineq (a b c : Bool) :
    (if a != c then 1 else 0) ≤ (if a != b then 1 else 0) + (if b != c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

private structure Fin8Set where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  deriving DecidableEq

private def Fin8Set.get (m : Fin8Set) (x : Fin 8) : Bool :=
  match x with
  | ⟨0, _⟩ => m.b0 | ⟨1, _⟩ => m.b1 | ⟨2, _⟩ => m.b2 | ⟨3, _⟩ => m.b3
  | ⟨4, _⟩ => m.b4 | ⟨5, _⟩ => m.b5 | ⟨6, _⟩ => m.b6 | ⟨7, _⟩ => m.b7

private def Fin8Set.mkFun (f : Fin 8 → Bool) : Fin8Set :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

private theorem Fin8Set.get_mkFun (f : Fin 8 → Bool) (x : Fin 8) :
    (Fin8Set.mkFun f).get x = f x := by
  fin_cases x <;> rfl

private def fin8Expand (a b : Fin 8) (m : Fin8Set) : Fin8Set :=
  Fin8Set.mkFun fun x =>
    if x == a || x == b then false
    else m.get x ||
      (x + 1 != a && x + 1 != b && m.get (x + 1)) ||
      (x + 7 != a && x + 7 != b && m.get (x + 7)) ||
      (x + 4 != a && x + 4 != b && m.get (x + 4))

private def fin8Reach (a b s : Fin 8) : Nat → Fin8Set
  | 0 => Fin8Set.mkFun fun x => (x == s) && (x != a) && (x != b)
  | k + 1 => fin8Expand a b (fin8Reach a b s k)

private theorem fin8Reach_complete :
    ∀ a b s y : Fin 8, s ≠ a → s ≠ b → y ≠ a → y ≠ b → (fin8Reach a b s 5).get y = true := by
  decide +kernel

private theorem fin8Reach_mem {a b s : Fin 8} (P : Fin 8 → Prop)
    (hs : s ≠ a ∧ s ≠ b ∧ P s)
    (h1 : ∀ x : Fin 8, x ≠ a → x ≠ b → x + 1 ≠ a → x + 1 ≠ b → P (x + 1) → P x)
    (h7 : ∀ x : Fin 8, x ≠ a → x ≠ b → x + 7 ≠ a → x + 7 ≠ b → P (x + 7) → P x)
    (h4 : ∀ x : Fin 8, x ≠ a → x ≠ b → x + 4 ≠ a → x + 4 ≠ b → P (x + 4) → P x)
    (k : Nat) : ∀ x : Fin 8, (fin8Reach a b s k).get x = true → x ≠ a ∧ x ≠ b ∧ P x := by
  induction k with
  | zero =>
    intro x hx
    rw [fin8Reach, Fin8Set.get_mkFun] at hx
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hx
    rcases hx with ⟨⟨rfl, hxa⟩, hxb⟩
    exact ⟨hxa, hxb, hs.2.2⟩
  | succ k ih =>
    intro x hx
    rw [fin8Reach, fin8Expand, Fin8Set.get_mkFun] at hx
    by_cases hab : (x == a || x == b) = true
    · simp [hab] at hx
    · simp only [hab, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
        bne_iff_ne] at hx
      have hne : x ≠ a ∧ x ≠ b := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hab
        exact hab
      refine ⟨hne.1, hne.2, ?_⟩
      rcases hx with ((h0 | ⟨⟨_, _⟩, hp⟩) | ⟨⟨_, _⟩, hp⟩) | ⟨⟨_, _⟩, hp⟩
      · exact (ih x h0).2.2
      · obtain ⟨ha1, hb1, hp1⟩ := ih (x + 1) hp
        exact h1 x hne.1 hne.2 ha1 hb1 hp1
      · obtain ⟨ha7, hb7, hp7⟩ := ih (x + 7) hp
        exact h7 x hne.1 hne.2 ha7 hb7 hp7
      · obtain ⟨ha4, hb4, hp4⟩ := ih (x + 4) hp
        exact h4 x hne.1 hne.2 ha4 hb4 hp4


private theorem cc5Vert_eq_of_val {n : Nat} {W : Fin (2 * n) → CC5Letter} {x y : CC5WordVertex W}
    (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) : x = y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  dsimp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk a) (Fin.ext h2)

private theorem cc5InsCol_adj_of_lift {n : Nat} (hn : 3 ≤ n) (j : Fin n)
    (W : Fin (2 * n) → CC5Letter) :
    letI : NeZero (n - 1) := ⟨by omega⟩
    letI : NeZero n := ⟨by omega⟩
    let W' : Fin (2 * (n - 1)) → CC5Letter := fun k => W (cc5InsCol j k)
    ∀ (u' v' : CC5WordVertex W'),
      (cc5WordGraph W).Adj ⟨cc5InsCol j u'.1, u'.2⟩ ⟨cc5InsCol j v'.1, v'.2⟩ →
      (cc5WordGraph W').Adj u' v' := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  intro W' u' v' hadj
  rw [cc5WordGraph_adj_iff] at hadj ⊢
  rcases hadj with ⟨hblk, hint⟩ | ⟨i, lane, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ | ⟨i, hx, hy⟩
  · left
    have h1 : u'.1 = v'.1 := cc5InsCol_injective (by omega) j hblk
    refine ⟨h1, ?_⟩
    rcases u' with ⟨u1, u2⟩; rcases v' with ⟨v1, v2⟩
    dsimp only at hblk h1 hint ⊢
    subst h1
    exact hint
  · right; left
    have hu1 : i = cc5InsCol j u'.1 := (congrArg Sigma.fst hx).symm
    have hv1 : i + 1 = cc5InsCol j v'.1 := (congrArg Sigma.fst hy).symm
    have hsuc_eq : cc5InsCol j u'.1 + 1 = cc5InsCol j v'.1 := by rw [← hu1, hv1]
    have hne_t : cc5InsCol j u'.1 + 1 ≠ ⟨j.val, by have := j.isLt; omega⟩ := by
      rw [hsuc_eq]; exact (cc5InsCol_ne_top_bot (by omega) j v'.1).1
    have hne_b : cc5InsCol j u'.1 + 1 ≠ ⟨j.val + n, by have := j.isLt; omega⟩ := by
      rw [hsuc_eq]; exact (cc5InsCol_ne_top_bot (by omega) j v'.1).2
    have hsucc := cc5InsCol_succ hn j u'.1
    dsimp only at hsucc
    rw [ite_eq_right hne_t, ite_eq_right hne_b] at hsucc
    have hv_eq : v'.1 = u'.1 + 1 := cc5InsCol_injective (by omega) j (by rw [hsucc, hsuc_eq])
    refine ⟨u'.1, lane, Or.inl ⟨?_, ?_⟩⟩
    · have h2 : u'.2.val = (cc5Right (W i) lane).val := congrArg (fun v => v.2.val) hx
      rw [hu1] at h2
      exact cc5Vert_eq_of_val rfl h2
    · have h3 : v'.2.val = (cc5Left (W (i + 1)) lane).val := congrArg (fun v => v.2.val) hy
      rw [hv1] at h3
      have h4 : (cc5Left (W (cc5InsCol j v'.1)) lane).val =
          (cc5Left (W (cc5InsCol j (u'.1 + 1))) lane).val := by rw [hv_eq]
      exact cc5Vert_eq_of_val hv_eq (h3.trans h4)
  · right; left
    have hv1 : i = cc5InsCol j v'.1 := (congrArg Sigma.fst hy).symm
    have hu1 : i + 1 = cc5InsCol j u'.1 := (congrArg Sigma.fst hx).symm
    have hsuc_eq : cc5InsCol j v'.1 + 1 = cc5InsCol j u'.1 := by rw [← hv1, hu1]
    have hne_t : cc5InsCol j v'.1 + 1 ≠ ⟨j.val, by have := j.isLt; omega⟩ := by
      rw [hsuc_eq]; exact (cc5InsCol_ne_top_bot (by omega) j u'.1).1
    have hne_b : cc5InsCol j v'.1 + 1 ≠ ⟨j.val + n, by have := j.isLt; omega⟩ := by
      rw [hsuc_eq]; exact (cc5InsCol_ne_top_bot (by omega) j u'.1).2
    have hsucc := cc5InsCol_succ hn j v'.1
    dsimp only at hsucc
    rw [ite_eq_right hne_t, ite_eq_right hne_b] at hsucc
    have hu_eq : u'.1 = v'.1 + 1 := cc5InsCol_injective (by omega) j (by rw [hsucc, hsuc_eq])
    refine ⟨v'.1, lane, Or.inr ⟨?_, ?_⟩⟩
    · have h2 : v'.2.val = (cc5Right (W i) lane).val := congrArg (fun v => v.2.val) hy
      rw [hv1] at h2
      exact cc5Vert_eq_of_val rfl h2
    · have h3 : u'.2.val = (cc5Left (W (i + 1)) lane).val := congrArg (fun v => v.2.val) hx
      rw [hu1] at h3
      have h4 : (cc5Left (W (cc5InsCol j u'.1)) lane).val =
          (cc5Left (W (cc5InsCol j (v'.1 + 1))) lane).val := by rw [hu_eq]
      exact cc5Vert_eq_of_val hu_eq (h3.trans h4)
  · right; right
    have hu1 : i = cc5InsCol j u'.1 := (congrArg Sigma.fst hx).symm
    have hv1 : cc5Opp i = cc5InsCol j v'.1 := (congrArg Sigma.fst hy).symm
    have hopp := cc5InsCol_opp (by omega : 2 ≤ n) j u'.1
    have hv_eq : v'.1 = cc5Opp u'.1 :=
      cc5InsCol_injective (by omega) j (by rw [← hv1, hu1, hopp])
    refine ⟨u'.1, ?_, ?_⟩
    · have h2 : u'.2.val = (cc5Diag (W i)).val := congrArg (fun v => v.2.val) hx
      rw [hu1] at h2
      exact cc5Vert_eq_of_val rfl h2
    · have h3 : v'.2.val = (cc5Diag (W (cc5Opp i))).val := congrArg (fun v => v.2.val) hy
      rw [hv1] at h3
      have h4 : (cc5Diag (W (cc5InsCol j v'.1))).val =
          (cc5Diag (W (cc5InsCol j (cc5Opp u'.1)))).val := by rw [hv_eq]
      exact cc5Vert_eq_of_val hv_eq (h3.trans h4)

private theorem cc5_sum_le_of_embed {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β)
    (g : α → Nat) (f : β → Nat) (h : ∀ a, g a = f (e a)) :
    ∑ a, g a ≤ ∑ b, f b := by
  calc ∑ a, g a = ∑ a, f (e a) := Finset.sum_congr rfl (fun a _ => h a)
    _ = ∑ b ∈ (Finset.univ : Finset α).map e, f b := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ b, f b := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem cc5_val_congr_decide {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (a b : Fin (2 * n)) (h : a = b) :
    decide ((⟨a, cc5Diag (W a)⟩ : CC5WordVertex W) ∈ S) =
      decide ((⟨b, cc5Diag (W b)⟩ : CC5WordVertex W) ∈ S) := by
  subst h; rfl


/-! ## 2b. Full, split and free blocks -/

/-- Block `i` of `D(W)` lies entirely inside `S`. -/
def cc5Full {n : Nat} (W : Fin (2 * n) → CC5Letter) (S : Finset (CC5WordVertex W))
    (i : Fin (2 * n)) : Prop :=
  ∀ v : Fin (cc5PoleSize (W i)), (⟨i, v⟩ : CC5WordVertex W) ∈ S

/-- Blocks of `D(W)` meeting both `S` and its complement. -/
def cc5Split {n : Nat} (W : Fin (2 * n) → CC5Letter) (S : Finset (CC5WordVertex W)) :
    Finset (Fin (2 * n)) :=
  univ.filter fun i => ∃ u v : Fin (cc5PoleSize (W i)),
    (⟨i, u⟩ : CC5WordVertex W) ∈ S ∧ (⟨i, v⟩ : CC5WordVertex W) ∉ S

theorem mem_cc5Split {n : Nat} (W : Fin (2 * n) → CC5Letter) (S : Finset (CC5WordVertex W))
    (i : Fin (2 * n)) :
    i ∈ cc5Split W S ↔ ∃ u v : Fin (cc5PoleSize (W i)),
      (⟨i, u⟩ : CC5WordVertex W) ∈ S ∧ (⟨i, v⟩ : CC5WordVertex W) ∉ S := by
  simp [cc5Split]

/-- A block is not split iff it lies inside `S` or inside its complement. -/
theorem cc5_not_split_iff {n : Nat} (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (i : Fin (2 * n)) :
    i ∉ cc5Split W S ↔ cc5Full W S i ∨
      (∀ v : Fin (cc5PoleSize (W i)), (⟨i, v⟩ : CC5WordVertex W) ∉ S) := by
  rw [mem_cc5Split]
  constructor
  · intro h
    by_cases hu : ∃ u : Fin (cc5PoleSize (W i)), (⟨i, u⟩ : CC5WordVertex W) ∈ S
    · obtain ⟨u, hu⟩ := hu
      refine Or.inl fun v => ?_
      by_contra hv
      exact h ⟨u, v, hu, hv⟩
    · exact Or.inr fun v hv => hu ⟨v, hv⟩
  · rintro (h | h) ⟨u, v, hu, hv⟩
    · exact hv (h v)
    · exact h u hu

/-- Inside a block that is not split, membership in `S` is constant. -/
theorem cc5_const_of_not_split {n : Nat} (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (i : Fin (2 * n)) (h : i ∉ cc5Split W S)
    (u v : Fin (cc5PoleSize (W i))) :
    (⟨i, u⟩ : CC5WordVertex W) ∈ S ↔ (⟨i, v⟩ : CC5WordVertex W) ∈ S := by
  rcases (cc5_not_split_iff W S i).mp h with h' | h'
  · exact ⟨fun _ => h' v, fun _ => h' u⟩
  · exact ⟨fun hu => absurd hu (h' u), fun hv => absurd hv (h' v)⟩

/-- Column of block `i`: blocks `i` and `i + n` lie in column `i mod n`. -/
def cc5Col {n : Nat} (i : Fin (2 * n)) : Fin n :=
  ⟨i.val % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

/-- Top block of column `j`. -/
def cc5Top {n : Nat} (j : Fin n) : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩

/-- Bottom (antipodal) block of column `j`. -/
def cc5Bot {n : Nat} (j : Fin n) : Fin (2 * n) := ⟨j.val + n, by have := j.isLt; omega⟩

theorem cc5Col_top {n : Nat} (j : Fin n) : cc5Col (cc5Top j) = j :=
  Fin.ext (Nat.mod_eq_of_lt j.isLt)

theorem cc5Col_bot {n : Nat} (j : Fin n) : cc5Col (cc5Bot j) = j :=
  Fin.ext (by
    show (j.val + n) % n = j.val
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])

/-! ## 2c. Split blocks have at least two cut edges, so at most two blocks split -/

theorem cc5_split_two_le {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (i : Fin (2 * n)) (hi : i ∈ cc5Split W S) :
    2 ≤ (SimpleGraph.edgeBoundary (cc5PoleGraph (W i)) (cc5BlockSlice W S i)).card := by
  obtain ⟨u, v, hu, hv⟩ := (mem_cc5Split W S i).mp hi
  let emb : Fin (cc5PoleSize (W i)) ↪ CC5WordVertex W :=
    ⟨fun w => ⟨i, w⟩, fun _ _ h => eq_of_heq (Sigma.ext_iff.mp h).2⟩
  have hconn : (cc5PoleGraph (W i)).Connected := by
    cases W i <;> [exact pGraph_connected; exact cGraph_connected]
  have hnb : (cc5PoleGraph (W i)).HasNoBridge := by
    cases W i <;> [exact pGraph_hasNoBridge; exact cGraph_hasNoBridge]
  rw [← Finset.card_map (cc5BlockEdgeEmbed W i)]
  refine SnarkBounds.smallCut_split_block_ge_two (cc5PoleGraph (W i)) emb hconn hnb S _
    ⟨u, v, hu, hv⟩ ?_
  intro x y hxy hx hy
  refine mem_map.mpr ⟨s(x, y), ?_, rfl⟩
  exact (SnarkBounds.pair_mem_boundary_iff_adj (cc5PoleGraph (W i)) (cc5BlockSlice W S i) x y).mpr
    ⟨hxy, Or.inl ⟨by rw [mem_cc5BlockSlice]; exact hx, by rw [mem_cc5BlockSlice]; exact hy⟩⟩

theorem cc5_split_sum_ge {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) :
    2 * (cc5Split W S).card ≤
      ∑ i : Fin (2 * n), (SimpleGraph.edgeBoundary (cc5PoleGraph (W i)) (cc5BlockSlice W S i)).card := by
  calc
    2 * (cc5Split W S).card = ∑ _i ∈ cc5Split W S, 2 := by simp [Finset.sum_const, Nat.mul_comm]
    _ ≤ ∑ i ∈ cc5Split W S, (SimpleGraph.edgeBoundary (cc5PoleGraph (W i)) (cc5BlockSlice W S i)).card :=
        Finset.sum_le_sum fun i hi => cc5_split_two_le W S i hi
    _ ≤ ∑ i : Fin (2 * n), (SimpleGraph.edgeBoundary (cc5PoleGraph (W i)) (cc5BlockSlice W S i)).card :=
        Finset.sum_le_sum_of_subset (subset_univ _)

theorem cc5_card_split_le_two {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W))
    (hcut : (SimpleGraph.edgeBoundary (cc5WordGraph W) S).card ≤ 4) :
    (cc5Split W S).card ≤ 2 := by
  have h1 := cc5_split_sum_ge W S
  have h2 := cc5_edgeBoundary_split W S
  omega

/-! ## 2d. Counting a free column -/

/-- A column `j` avoiding the at most `|split|` columns of split blocks and a forbidden set `A`. -/
theorem cc5_exists_free_col {n : Nat} (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (A : Finset (Fin n))
    (hA : ((cc5Split W S).image (cc5Col (n := n))).card + A.card < n) :
    ∃ j : Fin n, j ∉ A ∧ ∀ i ∈ cc5Split W S, cc5Col i ≠ j := by
  have hun : ((cc5Split W S).image (cc5Col (n := n)) ∪ A).card < (univ : Finset (Fin n)).card := by
    have := card_union_le ((cc5Split W S).image (cc5Col (n := n))) A
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hun
  exact ⟨j, fun h => hj (mem_union.mpr (Or.inr h)),
    fun i hi h => hj (mem_union.mpr (Or.inl (mem_image.mpr ⟨i, hi, h⟩)))⟩

theorem cc5_free_col_blocks {n : Nat} (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (j : Fin n) (hj : ∀ i ∈ cc5Split W S, cc5Col i ≠ j) :
    cc5Top j ∉ cc5Split W S ∧ cc5Bot j ∉ cc5Split W S :=
  ⟨fun h => hj _ h (cc5Col_top j), fun h => hj _ h (cc5Col_bot j)⟩

/-- Some block of the reduced word lies outside the split set (`n >= 4`). -/
theorem cc5_exists_outside_block {n : Nat} (hn : 4 ≤ n) (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (j : Fin n) (hsp : (cc5Split W S).card ≤ 2) :
    ∃ k : Fin (2 * (n - 1)), cc5InsCol j k ∉ cc5Split W S := by
  by_contra he
  push Not at he
  have hsub : (univ : Finset (Fin (2 * (n - 1)))).map
      ⟨cc5InsCol j, cc5InsCol_injective (by omega) j⟩ ⊆ cc5Split W S := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := mem_map.mp hi
    exact he k
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h1
  omega

/-! ## 2e. Column deletion `W -> W'` and transfer of cycles -/

/-- The circular word obtained by deleting the antipodal column `j`. -/
abbrev cc5DelWord {n : Nat} (W : Fin (2 * n) → CC5Letter) (j : Fin n) :
    Fin (2 * (n - 1)) → CC5Letter :=
  fun k => W (cc5InsCol j k)

/-- The vertices of `T` transported to the deleted word. -/
def cc5DelSet {n : Nat} (W : Fin (2 * n) → CC5Letter) (T : Finset (CC5WordVertex W))
    (j : Fin n) : Finset (CC5WordVertex (cc5DelWord W j)) :=
  univ.filter fun x => (⟨cc5InsCol j x.1, x.2⟩ : CC5WordVertex W) ∈ T

/-- A cycle-containing shore avoiding the blocks of column `j` lifts to the deleted word. -/
theorem cc5_del_cyclicShore {n : Nat} [NeZero n] [NeZero (n - 1)] (hn : 4 ≤ n)
    (W : Fin (2 * n) → CC5Letter) (j : Fin n) (T : Finset (CC5WordVertex W))
    (hT_free : ∀ x ∈ T, x.1 ≠ cc5Top j ∧ x.1 ≠ cc5Bot j)
    (hT : (cc5WordGraph W).cyclicShore T) :
    (cc5WordGraph (cc5DelWord W j)).cyclicShore (cc5DelSet W T j) := by
  have hbij : ∀ x ∈ T, ∃ u : CC5WordVertex (cc5DelWord W j),
      (⟨cc5InsCol j u.1, u.2⟩ : CC5WordVertex W) = x := by
    rintro ⟨i, v⟩ hx
    obtain ⟨k, rfl⟩ := cc5InsCol_surj (by omega : 2 ≤ n) j i (hT_free _ hx).1 (hT_free _ hx).2
    exact ⟨⟨k, v⟩, rfl⟩
  choose mapT hmapT using hbij
  have hmem : ∀ x (hx : x ∈ T), mapT x hx ∈ cc5DelSet W T j := by
    intro x hx
    simp only [cc5DelSet, mem_filter, mem_univ, true_and]
    rw [hmapT x hx]
    exact hx
  let f : (cc5WordGraph W).induce (T : Set (CC5WordVertex W)) →g
      (cc5WordGraph (cc5DelWord W j)).induce ((cc5DelSet W T j : Finset _) : Set _) :=
    { toFun := fun x => ⟨mapT x.1 x.2, hmem x.1 x.2⟩
      map_rel' := fun {x y} hxy => by
        show (cc5WordGraph (cc5DelWord W j)).Adj (mapT x.1 x.2) (mapT y.1 y.2)
        apply cc5InsCol_adj_of_lift (by omega : 3 ≤ n) j W
        rw [hmapT x.1 x.2, hmapT y.1 y.2]
        exact hxy }
  have hinj : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have h1 : mapT x hx = mapT y hy := congrArg Subtype.val hxy
    exact Subtype.ext ((hmapT x hx).symm.trans
      ((congrArg (fun u : CC5WordVertex (cc5DelWord W j) =>
        (⟨cc5InsCol j u.1, u.2⟩ : CC5WordVertex W)) h1).trans (hmapT y hy)))
  unfold SimpleGraph.cyclicShore SimpleGraph.IsAcyclic at hT
  push Not at hT
  obtain ⟨v0, p, hp⟩ := hT
  intro hacyc
  exact hacyc (p.map f) (hp.map hinj)

/-! ## 2f. Cut transfer under column deletion -/

theorem cc5_del_block_le {n : Nat} [NeZero n] (hn : 4 ≤ n) (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (j : Fin n) :
    (∑ k : Fin (2 * (n - 1)),
      (SimpleGraph.edgeBoundary (cc5PoleGraph (cc5DelWord W j k))
        (cc5BlockSlice (cc5DelWord W j) (cc5DelSet W S j) k)).card) ≤
    ∑ i : Fin (2 * n), (SimpleGraph.edgeBoundary (cc5PoleGraph (W i)) (cc5BlockSlice W S i)).card := by
  have hslice_eq : ∀ k : Fin (2 * (n - 1)),
      (SimpleGraph.edgeBoundary (cc5PoleGraph (cc5DelWord W j k))
        (cc5BlockSlice (cc5DelWord W j) (cc5DelSet W S j) k)).card =
        (SimpleGraph.edgeBoundary (cc5PoleGraph (W (cc5InsCol j k)))
          (cc5BlockSlice W S (cc5InsCol j k))).card := by
    intro k
    have hset : cc5BlockSlice (cc5DelWord W j) (cc5DelSet W S j) k =
        cc5BlockSlice W S (cc5InsCol j k) := by
      ext v
      simp [cc5BlockSlice, cc5DelSet, cc5DelWord]
    exact congrArg (fun t => (SimpleGraph.edgeBoundary (cc5PoleGraph (W (cc5InsCol j k))) t).card) hset
  simp_rw [hslice_eq]
  calc
    _ = ∑ i ∈ (univ : Finset (Fin (2 * (n - 1)))).map
          ⟨cc5InsCol j, cc5InsCol_injective (by omega) j⟩,
          (SimpleGraph.edgeBoundary (cc5PoleGraph (W i)) (cc5BlockSlice W S i)).card :=
        (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (subset_univ _)

theorem cc5_del_diag_le {n : Nat} [NeZero n] [NeZero (n - 1)] (hn : 4 ≤ n)
    (W : Fin (2 * n) → CC5Letter) (S : Finset (CC5WordVertex W)) (j : Fin n) :
    (∑ k : Fin (n - 1),
      let i : Fin (2 * (n - 1)) := ⟨k.val, by have := k.isLt; omega⟩
      if decide ((⟨i, cc5Diag (cc5DelWord W j i)⟩ : CC5WordVertex (cc5DelWord W j)) ∈
            cc5DelSet W S j) !=
         decide ((⟨cc5Opp i, cc5Diag (cc5DelWord W j (cc5Opp i))⟩ : CC5WordVertex (cc5DelWord W j)) ∈
            cc5DelSet W S j) then 1 else 0) ≤
    ∑ k : Fin n,
      let i : Fin (2 * n) := ⟨k.val, by have := k.isLt; omega⟩
      if decide ((⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ S) !=
         decide ((⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ S) then 1 else 0 := by
  let embD : Fin (n - 1) ↪ Fin n :=
    ⟨fun k => ⟨if k.val < j.val then k.val else k.val + 1, by
        have := k.isLt; have := j.isLt; split_ifs <;> omega⟩,
     fun k1 k2 h => by
      have hv := congrArg Fin.val h; dsimp only at hv; apply Fin.ext; split_ifs at hv <;> omega⟩
  have heq_diag : ∀ k : Fin (n - 1),
      (let i : Fin (2 * (n - 1)) := ⟨k.val, by have := k.isLt; omega⟩
       if decide ((⟨i, cc5Diag (cc5DelWord W j i)⟩ : CC5WordVertex (cc5DelWord W j)) ∈
             cc5DelSet W S j) !=
          decide ((⟨cc5Opp i, cc5Diag (cc5DelWord W j (cc5Opp i))⟩ : CC5WordVertex (cc5DelWord W j)) ∈
             cc5DelSet W S j) then 1 else 0) =
      (let i : Fin (2 * n) := ⟨(embD k).val, by have := (embD k).isLt; omega⟩
       if decide ((⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ S) !=
          decide ((⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ S) then 1 else 0) := by
    intro k
    have htop_col : cc5InsCol j ⟨k.val, by have := k.isLt; omega⟩ =
        ⟨(embD k).val, by have := (embD k).isLt; omega⟩ := by
      apply Fin.ext
      have hk : k.val < n - 1 := k.isLt
      rw [cc5InsCol_val, ite_eq_left hk]
      rfl
    have hopp_col := cc5InsCol_opp (by omega : 2 ≤ n) j ⟨k.val, by have := k.isLt; omega⟩
    rw [htop_col] at hopp_col
    have e1 := cc5_val_congr_decide W S _ _ htop_col
    have e2 := cc5_val_congr_decide W S _ _ hopp_col
    dsimp only
    simp only [cc5DelSet, cc5DelWord, mem_filter, mem_univ, true_and]
    rw [e1, e2]
  apply cc5_sum_le_of_embed embD
  intro k
  exact heq_diag k

/-- Indicator sums over a set with at most one index are at most the value. -/
theorem cc5_sum_ite_le {m : Nat} (P : Fin m → Prop) [DecidablePred P]
    (hP : ∀ a b, P a → P b → a = b) (v : Nat) :
    (∑ k : Fin m, if P k then v else 0) ≤ v := by
  have hc : (univ.filter P).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => hP a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  calc (univ.filter P).card * v ≤ 1 * v := Nat.mul_le_mul_right v hc
    _ = v := one_mul v

/-- Successor of a column-deleted index, when it lands on a top or bottom block of column `j`. -/
theorem cc5_del_succ {n : Nat} [NeZero n] [NeZero (n - 1)] (hn : 3 ≤ n) (j : Fin n) (k : Fin (2 * (n - 1))) :
    (cc5InsCol j k + 1 = cc5Top j → cc5InsCol j (k + 1) = cc5Top j + 1) ∧
    (cc5InsCol j k + 1 = cc5Bot j → cc5InsCol j (k + 1) = cc5Bot j + 1) ∧
    (cc5InsCol j k + 1 ≠ cc5Top j → cc5InsCol j k + 1 ≠ cc5Bot j →
      cc5InsCol j (k + 1) = cc5InsCol j k + 1) := by
  have hs := cc5InsCol_succ hn j k
  dsimp only at hs
  have htb : (cc5Top j : Fin (2 * n)) ≠ cc5Bot j := fun h => by
    have hv : j.val = j.val + n := congrArg Fin.val h
    omega
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · have h' : cc5InsCol j k + 1 = (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * n)) := h
    rw [ite_eq_left h'] at hs
    exact hs
  · have h' : cc5InsCol j k + 1 = (⟨j.val + n, by have := j.isLt; omega⟩ : Fin (2 * n)) := h
    have hne : cc5InsCol j k + 1 ≠ (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * n)) :=
      fun h'' => htb (h''.symm.trans h)
    rw [ite_eq_right hne, ite_eq_left h'] at hs
    exact hs
  · have h1' : cc5InsCol j k + 1 ≠ (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * n)) := h1
    have h2' : cc5InsCol j k + 1 ≠ (⟨j.val + n, by have := j.isLt; omega⟩ : Fin (2 * n)) := h2
    rw [ite_eq_right h1', ite_eq_right h2'] at hs
    exact hs

theorem cc5_del_junc_le {n : Nat} [NeZero n] [NeZero (n - 1)] (hn : 4 ≤ n) (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (j : Fin n)
    (hfree : cc5Top j ∉ cc5Split W S ∧ cc5Bot j ∉ cc5Split W S) :
    (∑ k : Fin (2 * (n - 1)), ∑ lane : Fin 2,
      if decide ((⟨k, cc5Right (cc5DelWord W j k) lane⟩ : CC5WordVertex (cc5DelWord W j)) ∈
            cc5DelSet W S j) !=
         decide ((⟨k + 1, cc5Left (cc5DelWord W j (k + 1)) lane⟩ : CC5WordVertex (cc5DelWord W j)) ∈
            cc5DelSet W S j) then 1 else 0) ≤
    ∑ i : Fin (2 * n), ∑ lane : Fin 2,
      if decide ((⟨i, cc5Right (W i) lane⟩ : CC5WordVertex W) ∈ S) !=
         decide ((⟨i + 1, cc5Left (W (i + 1)) lane⟩ : CC5WordVertex W) ∈ S) then 1 else 0 := by
  let Lm : Fin (2 * n) → Fin 2 → Bool := fun a lane =>
    decide ((⟨a, cc5Left (W a) lane⟩ : CC5WordVertex W) ∈ S)
  let Rm : Fin (2 * n) → Fin 2 → Bool := fun a lane =>
    decide ((⟨a, cc5Right (W a) lane⟩ : CC5WordVertex W) ∈ S)
  let g : Fin (2 * n) → Nat := fun i =>
    ∑ lane : Fin 2, if (Rm i lane != Lm (i + 1) lane) then 1 else 0
  let f : Fin (2 * (n - 1)) → Nat := fun k =>
    ∑ lane : Fin 2, if (Rm (cc5InsCol j k) lane != Lm (cc5InsCol j (k + 1)) lane) then 1 else 0
  have htb : (cc5Top j : Fin (2 * n)) ≠ cc5Bot j := fun h => by
    have hv : j.val = j.val + n := congrArg Fin.val h
    omega
  have hconst_t : ∀ lane : Fin 2, Lm (cc5Top j) lane = Rm (cc5Top j) lane := fun lane =>
    decide_eq_decide.mpr (cc5_const_of_not_split W S (cc5Top j) hfree.1 _ _)
  have hconst_b : ∀ lane : Fin 2, Lm (cc5Bot j) lane = Rm (cc5Bot j) lane := fun lane =>
    decide_eq_decide.mpr (cc5_const_of_not_split W S (cc5Bot j) hfree.2 _ _)
  have e1 : ∀ (k : Fin (2 * (n - 1))) (lane : Fin 2),
      decide ((⟨k, cc5Right (cc5DelWord W j k) lane⟩ : CC5WordVertex (cc5DelWord W j)) ∈
        cc5DelSet W S j) = Rm (cc5InsCol j k) lane := fun k lane =>
    decide_eq_decide.mpr (by simp [cc5DelSet])
  have e2 : ∀ (k : Fin (2 * (n - 1))) (lane : Fin 2),
      decide ((⟨k + 1, cc5Left (cc5DelWord W j (k + 1)) lane⟩ : CC5WordVertex (cc5DelWord W j)) ∈
        cc5DelSet W S j) = Lm (cc5InsCol j (k + 1)) lane := fun k lane =>
    decide_eq_decide.mpr (by simp [cc5DelSet])
  have hsum_eq : (∑ k : Fin (2 * (n - 1)), ∑ lane : Fin 2,
      if decide ((⟨k, cc5Right (cc5DelWord W j k) lane⟩ : CC5WordVertex (cc5DelWord W j)) ∈
            cc5DelSet W S j) !=
         decide ((⟨k + 1, cc5Left (cc5DelWord W j (k + 1)) lane⟩ : CC5WordVertex (cc5DelWord W j)) ∈
            cc5DelSet W S j) then 1 else 0) = ∑ k, f k := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun lane _ => ?_
    rw [e1, e2]
  have hterm : ∀ k : Fin (2 * (n - 1)), f k ≤
      g (cc5InsCol j k) + (if cc5InsCol j k + 1 = cc5Top j then g (cc5Top j) else 0) +
        (if cc5InsCol j k + 1 = cc5Bot j then g (cc5Bot j) else 0) := by
    intro k
    obtain ⟨hT, hB, hN⟩ := cc5_del_succ (by omega : 3 ≤ n) j k
    by_cases h1 : cc5InsCol j k + 1 = cc5Top j
    · have hb : cc5InsCol j k + 1 ≠ cc5Bot j := fun h => htb (h1.symm.trans h)
      rw [ite_eq_left h1, ite_eq_right hb, add_zero]
      simp only [f, g]
      rw [hT h1, h1]
      simp only [hconst_t]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun lane _ => bool_tri_ineq _ _ _
    · by_cases h2 : cc5InsCol j k + 1 = cc5Bot j
      · rw [ite_eq_right h1, ite_eq_left h2]
        simp only [f, g]
        rw [hB h2, h2]
        simp only [hconst_b, add_zero]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun lane _ => bool_tri_ineq _ _ _
      · rw [ite_eq_right h1, ite_eq_right h2]
        simp only [f, g, add_zero]
        rw [hN h1 h2]
  have hT_sum := cc5_sum_ite_le (fun k : Fin (2 * (n - 1)) => cc5InsCol j k + 1 = cc5Top j)
    (fun a b ha hb => cc5InsCol_injective (by omega) j (add_right_cancel (ha.trans hb.symm)))
    (g (cc5Top j))
  have hB_sum := cc5_sum_ite_le (fun k : Fin (2 * (n - 1)) => cc5InsCol j k + 1 = cc5Bot j)
    (fun a b ha hb => cc5InsCol_injective (by omega) j (add_right_cancel (ha.trans hb.symm)))
    (g (cc5Bot j))
  have hsplit_sum : (∑ k : Fin (2 * (n - 1)), (g (cc5InsCol j k) +
      (if cc5InsCol j k + 1 = cc5Top j then g (cc5Top j) else 0) +
        (if cc5InsCol j k + 1 = cc5Bot j then g (cc5Bot j) else 0))) =
      (∑ k : Fin (2 * (n - 1)), g (cc5InsCol j k)) +
        (∑ k : Fin (2 * (n - 1)), (if cc5InsCol j k + 1 = cc5Top j then g (cc5Top j) else 0)) +
        (∑ k : Fin (2 * (n - 1)), (if cc5InsCol j k + 1 = cc5Bot j then g (cc5Bot j) else 0)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have himg : (∑ k : Fin (2 * (n - 1)), g (cc5InsCol j k)) =
      ∑ i ∈ univ.image (cc5InsCol j), g i :=
    (Finset.sum_image (fun a _ b _ h => cc5InsCol_injective (by omega) j h)).symm
  have ht_nin : cc5Top j ∉ univ.image (cc5InsCol j) := by
    intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    exact (cc5InsCol_ne_top_bot (by omega) j k).1 hk
  have hb_nin : cc5Bot j ∉ univ.image (cc5InsCol j) := by
    intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    exact (cc5InsCol_ne_top_bot (by omega) j k).2 hk
  have hbn : cc5Bot j ∉ insert (cc5Top j) (univ.image (cc5InsCol j)) := by
    rw [Finset.mem_insert]
    exact fun h => h.elim (fun h' => htb h'.symm) hb_nin
  have hfull : ∑ i ∈ insert (cc5Bot j) (insert (cc5Top j) (univ.image (cc5InsCol j))), g i ≤
      ∑ i : Fin (2 * n), g i := Finset.sum_le_sum_of_subset (subset_univ _)
  rw [Finset.sum_insert hbn, Finset.sum_insert ht_nin] at hfull
  have hmain : ∑ k, f k ≤ ∑ i : Fin (2 * n), g i := by
    calc ∑ k, f k ≤ ∑ k : Fin (2 * (n - 1)), (g (cc5InsCol j k) +
          (if cc5InsCol j k + 1 = cc5Top j then g (cc5Top j) else 0) +
            (if cc5InsCol j k + 1 = cc5Bot j then g (cc5Bot j) else 0)) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ ≤ _ := by omega
  exact hsum_eq.trans_le hmain

theorem cc5_del_cut_le {n : Nat} [NeZero n] [NeZero (n - 1)] (hn : 4 ≤ n)
    (W : Fin (2 * n) → CC5Letter) (S : Finset (CC5WordVertex W)) (j : Fin n)
    (hfree : cc5Top j ∉ cc5Split W S ∧ cc5Bot j ∉ cc5Split W S) :
    (SimpleGraph.edgeBoundary (cc5WordGraph (cc5DelWord W j)) (cc5DelSet W S j)).card ≤
      (SimpleGraph.edgeBoundary (cc5WordGraph W) S).card := by
  rw [cc5_edgeBoundary_split (cc5DelWord W j) (cc5DelSet W S j), cc5_edgeBoundary_split W S]
  have h1 := cc5_del_block_le hn W S j
  have h2 := cc5_del_junc_le hn W S j hfree
  have h3 := cc5_del_diag_le hn W S j
  omega

/-- A nonempty-free cycle-containing shore is nonempty (local copy of `cc5_nonempty_of_cyclicShore`). -/
theorem cc5_nonempty_of_cyclicShore {V : Type*} (G : SimpleGraph V) (X : Finset V)
    (h : G.cyclicShore X) : X.Nonempty := by
  rcases X.eq_empty_or_nonempty with hX | hX
  · exfalso
    apply h
    intro v _ _
    exact absurd v.2 (by simp [hX])
  · exact hX

/-! ## 2g. Reduction for one side, and for two intact sides -/

theorem cc5_reduce_side {n : Nat} [NeZero n] [NeZero (n - 1)] (hn : 4 ≤ n)
    (W : Fin (2 * n) → CC5Letter) (S : Finset (CC5WordVertex W))
    (hlift : (cc5WordGraph W).cyclicShore S)
    (hfree : ∀ i : Fin (2 * n), ¬ cc5Full W S i)
    (hcut : (SimpleGraph.edgeBoundary (cc5WordGraph W) S).card ≤ 4) :
    ∃ (W' : Fin (2 * (n - 1)) → CC5Letter) (S' : Finset (CC5WordVertex W')),
      (cc5WordGraph W').IsCyclicCut S' ∧
        (SimpleGraph.edgeBoundary (cc5WordGraph W') S').card ≤ 4 := by
  have hsp := cc5_card_split_le_two W S hcut
  have himg : ((cc5Split W S).image (cc5Col (n := n))).card ≤ 2 :=
    (Finset.card_image_le).trans hsp
  obtain ⟨j, _, hj⟩ := cc5_exists_free_col W S (∅ : Finset (Fin n))
    (by rw [Finset.card_empty]; omega)
  have hfT := cc5_free_col_blocks W S j hj
  have hnot : ∀ i : Fin (2 * n), i ∉ cc5Split W S →
      ∀ v : Fin (cc5PoleSize (W i)), (⟨i, v⟩ : CC5WordVertex W) ∉ S := by
    intro i hi v hv
    rcases (cc5_not_split_iff W S i).mp hi with h | h
    · exact hfree i h
    · exact h v hv
  have hT_free : ∀ x ∈ S, x.1 ≠ cc5Top j ∧ x.1 ≠ cc5Bot j := by
    intro x hx
    obtain ⟨i, v⟩ := x
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hi : i = cc5Top j := h
      subst hi
      exact (hnot _ hfT.1 v hx).elim
    · have hi : i = cc5Bot j := h
      subst hi
      exact (hnot _ hfT.2 v hx).elim
  have hsp := cc5_card_split_le_two W S hcut
  have himg : ((cc5Split W S).image (cc5Col (n := n))).card ≤ 2 :=
    (Finset.card_image_le).trans hsp
  obtain ⟨j, _, hj⟩ := cc5_exists_free_col W S (∅ : Finset (Fin n))
    (by rw [Finset.card_empty]; omega)
  have hfT := cc5_free_col_blocks W S j hj
  have hnot : ∀ i : Fin (2 * n), i ∉ cc5Split W S →
      ∀ v : Fin (cc5PoleSize (W i)), (⟨i, v⟩ : CC5WordVertex W) ∉ S := by
    intro i hi v hv
    rcases (cc5_not_split_iff W S i).mp hi with h | h
    · exact hfree i h
    · exact h v hv
  have hT_free : ∀ x ∈ S, x.1 ≠ cc5Top j ∧ x.1 ≠ cc5Bot j := by
    intro x hx
    obtain ⟨i, v⟩ := x
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hi : i = cc5Top j := h
      subst hi
      exact (hnot _ hfT.1 v hx).elim
    · have hi : i = cc5Bot j := h
      subst hi
      exact (hnot _ hfT.2 v hx).elim
  have hlift' := cc5_del_cyclicShore hn W j S hT_free hlift
  obtain ⟨k, hk⟩ := cc5_exists_outside_block hn W S j hsp
  have hkout : ∀ v : Fin (cc5PoleSize (W (cc5InsCol j k))),
      (⟨cc5InsCol j k, v⟩ : CC5WordVertex W) ∉ S :=
    ((cc5_not_split_iff W S (cc5InsCol j k)).mp hk).resolve_left (hfree _)
  have hC : ∀ v : Fin (cc5PoleSize (cc5DelWord W j k)),
      (⟨k, v⟩ : CC5WordVertex (cc5DelWord W j)) ∈ univ \ cc5DelSet W S j := by
    intro v
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
    simp only [cc5DelSet, mem_filter, mem_univ, true_and] at h
    exact hkout v h
  have hcycC := cc5_cyclicShore_of_block_subset (cc5DelWord W j) (univ \ cc5DelSet W S j) k hC
  exact ⟨cc5DelWord W j, cc5DelSet W S j,
    ⟨cc5_nonempty_of_cyclicShore _ _ hlift', cc5_nonempty_of_cyclicShore _ _ hcycC,
      hlift', hcycC⟩,
    (cc5_del_cut_le hn W S j hfT).trans hcut⟩

theorem cc5_reduce_both {n : Nat} [NeZero n] [NeZero (n - 1)] (hn : 4 ≤ n)
    (W : Fin (2 * n) → CC5Letter) (S : Finset (CC5WordVertex W)) (iS iC : Fin (2 * n))
    (hiS : cc5Full W S iS) (hiC : ∀ v : Fin (cc5PoleSize (W iC)), (⟨iC, v⟩ : CC5WordVertex W) ∉ S)
    (hcut : (SimpleGraph.edgeBoundary (cc5WordGraph W) S).card ≤ 4)
    (hA : ((cc5Split W S).image (cc5Col (n := n))).card + 2 < n) :
    ∃ (W' : Fin (2 * (n - 1)) → CC5Letter) (S' : Finset (CC5WordVertex W')),
      (cc5WordGraph W').IsCyclicCut S' ∧
        (SimpleGraph.edgeBoundary (cc5WordGraph W') S').card ≤ 4 := by
  have hcard2 : ({cc5Col iS, cc5Col iC} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  obtain ⟨j, hjA, hj⟩ := cc5_exists_free_col W S {cc5Col iS, cc5Col iC} (by omega)
  have hjS : cc5Col iS ≠ j := fun h => hjA (by simp [h])
  have hjC : cc5Col iC ≠ j := fun h => hjA (by simp [h])
  have hfT := cc5_free_col_blocks W S j hj
  have hS_ne : iS ≠ cc5Top j ∧ iS ≠ cc5Bot j :=
    ⟨fun h => hjS (by rw [h]; exact cc5Col_top j), fun h => hjS (by rw [h]; exact cc5Col_bot j)⟩
  have hC_ne : iC ≠ cc5Top j ∧ iC ≠ cc5Bot j :=
    ⟨fun h => hjC (by rw [h]; exact cc5Col_top j), fun h => hjC (by rw [h]; exact cc5Col_bot j)⟩
  obtain ⟨kS, hkS⟩ := cc5InsCol_surj (by omega : 2 ≤ n) j iS hS_ne.1 hS_ne.2
  obtain ⟨kC, hkC⟩ := cc5InsCol_surj (by omega : 2 ≤ n) j iC hC_ne.1 hC_ne.2
  subst hkS
  subst hkC
  have hS_sub : ∀ v : Fin (cc5PoleSize (cc5DelWord W j kS)),
      (⟨kS, v⟩ : CC5WordVertex (cc5DelWord W j)) ∈ cc5DelSet W S j := by
    intro v
    simp only [cc5DelSet, mem_filter, mem_univ, true_and]
    exact hiS v
  have hC_sub : ∀ v : Fin (cc5PoleSize (cc5DelWord W j kC)),
      (⟨kC, v⟩ : CC5WordVertex (cc5DelWord W j)) ∈ univ \ cc5DelSet W S j := by
    intro v
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
    simp only [cc5DelSet, mem_filter, mem_univ, true_and] at h
    exact hiC v h
  have hcycS := cc5_cyclicShore_of_block_subset (cc5DelWord W j) (cc5DelSet W S j) kS hS_sub
  have hcycC := cc5_cyclicShore_of_block_subset (cc5DelWord W j) (univ \ cc5DelSet W S j) kC hC_sub
  exact ⟨cc5DelWord W j, cc5DelSet W S j,
    ⟨cc5_nonempty_of_cyclicShore _ _ hcycS, cc5_nonempty_of_cyclicShore _ _ hcycC,
      hcycS, hcycC⟩,
    (cc5_del_cut_le hn W S j hfT).trans hcut⟩

/-- Four split-free blocks of `D(W)` with `n = 4` and two split blocks force a contradiction. -/
theorem cc5_four_contra {n : Nat} [NeZero n] (hn4 : n = 4) (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (h4 : (SimpleGraph.edgeBoundary (cc5WordGraph W) S).card ≤ 4)
    (hsp2 : (cc5Split W S).card = 2) (iS iC : Fin (2 * n))
    (hiS : cc5Full W S iS) (hiC : ∀ v : Fin (cc5PoleSize (W iC)), (⟨iC, v⟩ : CC5WordVertex W) ∉ S) :
    False := by
  have hsum := cc5_split_sum_ge W S
  have hedge := cc5_edgeBoundary_split W S
  have hj_zero : (∑ i : Fin (2 * n), ∑ lane : Fin 2,
      if decide ((⟨i, cc5Right (W i) lane⟩ : CC5WordVertex W) ∈ S) !=
         decide ((⟨i + 1, cc5Left (W (i + 1)) lane⟩ : CC5WordVertex W) ∈ S) then 1 else 0) = 0 := by
    omega
  have hd_zero : (∑ j : Fin n,
      let i : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
      if decide ((⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ S) !=
         decide ((⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ S) then 1 else 0) = 0 := by
    omega
  have hj_step : ∀ i : Fin (2 * n), i ∉ cc5Split W S → i + 1 ∉ cc5Split W S →
      (cc5Full W S (i + 1) → cc5Full W S i) ∧ (cc5Full W S i → cc5Full W S (i + 1)) := by
    intro i hi1 hi2
    have hsum0 := Finset.sum_eq_zero_iff.mp hj_zero i (mem_univ i)
    have hlane0 := Finset.sum_eq_zero_iff.mp hsum0 (0 : Fin 2) (mem_univ _)
    have hneq : decide ((⟨i, cc5Right (W i) 0⟩ : CC5WordVertex W) ∈ S) =
        decide ((⟨i + 1, cc5Left (W (i + 1)) 0⟩ : CC5WordVertex W) ∈ S) := by
      by_contra h
      simp [h] at hlane0
    have hiff : ((⟨i, cc5Right (W i) 0⟩ : CC5WordVertex W) ∈ S) ↔
        ((⟨i + 1, cc5Left (W (i + 1)) 0⟩ : CC5WordVertex W) ∈ S) :=
      decide_eq_decide.mp hneq
    constructor
    · intro hs
      have hs0 : (⟨i + 1, cc5Left (W (i + 1)) 0⟩ : CC5WordVertex W) ∈ S := hs _
      have hr0 := hiff.mpr hs0
      rcases (cc5_not_split_iff W S i).mp hi1 with h | h
      · exact h
      · exact absurd hr0 (h _)
    · intro hs
      have hr0 : (⟨i, cc5Right (W i) 0⟩ : CC5WordVertex W) ∈ S := hs _
      have hs0 := hiff.mp hr0
      rcases (cc5_not_split_iff W S (i + 1)).mp hi2 with h | h
      · exact h
      · exact absurd hs0 (h _)
  have hd_eq : ∀ i : Fin (2 * n),
      (⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ S ↔
      (⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ S := by
    intro i
    by_cases hlt : i.val < n
    · have h0 := Finset.sum_eq_zero_iff.mp hd_zero ⟨i.val, hlt⟩ (mem_univ _)
      dsimp only at h0
      have hi_eq : (⟨(⟨i.val, hlt⟩ : Fin n).val, by omega⟩ : Fin (2 * n)) = i := Fin.ext rfl
      rw [hi_eq] at h0
      have heq : decide ((⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ S) =
          decide ((⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ S) := by
        by_contra h
        simp [h] at h0
      exact decide_eq_decide.mp heq
    · have hopp_lt : (cc5Opp i).val < n := by
        rw [cc5Opp_val]; split_ifs; omega
      have h0 := Finset.sum_eq_zero_iff.mp hd_zero ⟨(cc5Opp i).val, hopp_lt⟩ (mem_univ _)
      dsimp only at h0
      have hi_eq : (⟨(⟨(cc5Opp i).val, hopp_lt⟩ : Fin n).val, by omega⟩ : Fin (2 * n)) =
          cc5Opp i := Fin.ext rfl
      rw [hi_eq, cc5Opp_opp] at h0
      have heq : decide ((⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ S) =
          decide ((⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ S) := by
        by_contra h
        simp [h] at h0
      exact (decide_eq_decide.mp heq).symm
  have hd_step : ∀ i : Fin (2 * n), i ∉ cc5Split W S → cc5Full W S (cc5Opp i) → cc5Full W S i := by
    intro i hi hs
    have hdiag : (⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ S := (hd_eq i).mpr (hs _)
    rcases (cc5_not_split_iff W S i).mp hi with h | h
    · exact h
    · exact absurd hdiag (h _)
  let cast4 : Fin 8 → Fin (2 * n) := fun x => ⟨x.val, by omega⟩
  let uncast4 : Fin (2 * n) → Fin 8 := fun i => ⟨i.val, by have := i.isLt; omega⟩
  have hcu : ∀ i : Fin (2 * n), cast4 (uncast4 i) = i := fun _ => Fin.ext rfl
  have huc : ∀ x : Fin 8, uncast4 (cast4 x) = x := fun _ => Fin.ext rfl
  have huc_inj : Function.Injective uncast4 := fun i1 i2 h => by
    rw [← hcu i1, ← hcu i2, h]
  let emb8 : Fin (2 * n) ↪ Fin 8 := ⟨uncast4, huc_inj⟩
  have hB8_card : ((cc5Split W S).map emb8).card = 2 := by rw [Finset.card_map]; exact hsp2
  obtain ⟨a, b, _, hB8⟩ := Finset.card_eq_two.mp hB8_card
  have hcast_not : ∀ x : Fin 8, cast4 x ∉ cc5Split W S ↔ x ≠ a ∧ x ≠ b := by
    intro x
    have hmem : cast4 x ∈ cc5Split W S ↔ x ∈ (cc5Split W S).map emb8 := by
      simp only [mem_map, emb8, Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨cast4 x, h, huc x⟩
      · rintro ⟨i, hi, rfl⟩; rw [hcu i]; exact hi
    rw [hmem, hB8]
    simp [mem_insert, mem_singleton, not_or]
  have h2n : 2 * n = 8 := by omega
  have h18 : (1 : Fin 8).val = 1 := rfl
  have h48 : (4 : Fin 8).val = 4 := rfl
  have h1n : (1 : Fin (2 * n)).val = 1 := Nat.mod_eq_of_lt (show 1 < 2 * n by omega)
  have he_succ : ∀ x : Fin 8, cast4 (x + 1) = cast4 x + 1 := by
    intro x
    apply Fin.ext
    have h1mod : 1 % (2 * n) = 1 := Nat.mod_eq_of_lt (by omega)
    show (x.val + 1 % 8) % 8 = (x.val + 1 % (2 * n)) % (2 * n)
    rw [h1mod, h2n]
  have he_7_1 : ∀ x : Fin 8, cast4 (x + 7) + 1 = cast4 x := by
    intro x
    rw [← he_succ, add_assoc]
    have h80 : (7 + 1 : Fin 8) = 0 := rfl
    rw [h80, add_zero]
  have he_4 : ∀ x : Fin 8, cast4 (x + 4) = cc5Opp (cast4 x) := by
    intro x
    apply Fin.ext
    rw [cc5Opp_val]
    have hx := x.isLt
    have hcx : (cast4 x).val = x.val := rfl
    show (x.val + (4 : Fin 8).val) % 8 = _
    rw [h48, hcx]
    split_ifs <;> omega
  have hiS_ns : iS ∉ cc5Split W S := (cc5_not_split_iff W S iS).mpr (Or.inl hiS)
  have hiC_ns : iC ∉ cc5Split W S := (cc5_not_split_iff W S iC).mpr (Or.inr hiC)
  have hiS_eq : cast4 (emb8 iS) = iS := Fin.ext rfl
  have hiC_eq : cast4 (emb8 iC) = iC := Fin.ext rfl
  have hs_mem : emb8 iS ≠ a ∧ emb8 iS ≠ b ∧ cc5Full W S (cast4 (emb8 iS)) := by
    obtain ⟨h1, h2⟩ := (hcast_not (emb8 iS)).mp (by rw [hiS_eq]; exact hiS_ns)
    exact ⟨h1, h2, by rw [hiS_eq]; exact hiS⟩
  have hy_ne : emb8 iC ≠ a ∧ emb8 iC ≠ b :=
    (hcast_not (emb8 iC)).mp (by rw [hiC_eq]; exact hiC_ns)
  have hreach := fin8Reach_complete a b (emb8 iS) (emb8 iC) hs_mem.1 hs_mem.2.1 hy_ne.1 hy_ne.2
  have hyS := (fin8Reach_mem (fun x => cc5Full W S (cast4 x)) hs_mem
    (fun x ha hb ha1 hb1 hp => (hj_step (cast4 x) ((hcast_not x).mpr ⟨ha, hb⟩)
      (by rw [← he_succ]; exact (hcast_not (x + 1)).mpr ⟨ha1, hb1⟩)).1 (by rw [← he_succ]; exact hp))
    (fun x ha hb ha7 hb7 hp => by
      have := (hj_step (cast4 (x + 7)) ((hcast_not (x + 7)).mpr ⟨ha7, hb7⟩)
        (by rw [he_7_1]; exact (hcast_not x).mpr ⟨ha, hb⟩)).2 hp
      rwa [he_7_1] at this)
    (fun x ha hb _ _ hp => hd_step (cast4 x) ((hcast_not x).mpr ⟨ha, hb⟩)
      (by rw [← he_4]; exact hp))
    5 (emb8 iC) hreach).2.2
  have hyC : cc5Full W S iC := by rw [← hiC_eq]; exact hyS
  exact hiC ⟨0, by cases W iC <;> decide⟩ (hyC ⟨0, by cases W iC <;> decide⟩)

theorem cc5_reduce_cut {n : Nat} [NeZero n] (hn : 4 ≤ n) (W : Fin (2 * n) → CC5Letter)
    (S : Finset (CC5WordVertex W)) (hcyc : (cc5WordGraph W).IsCyclicCut S)
    (h4 : (SimpleGraph.edgeBoundary (cc5WordGraph W) S).card ≤ 4) :
    letI : NeZero (n - 1) := ⟨by omega⟩
    ∃ (W' : Fin (2 * (n - 1)) → CC5Letter) (S' : Finset (CC5WordVertex W')),
      (cc5WordGraph W').IsCyclicCut S' ∧
        (SimpleGraph.edgeBoundary (cc5WordGraph W') S').card ≤ 4 := by
  have : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨_, _, hcycS, hcycC⟩ := hcyc
  by_cases hE : ∃ i : Fin (2 * n), cc5Full W S i
  · by_cases hF : ∃ i : Fin (2 * n), ∀ v : Fin (cc5PoleSize (W i)), (⟨i, v⟩ : CC5WordVertex W) ∉ S
    · obtain ⟨iS, hiS⟩ := hE
      obtain ⟨iC, hiC⟩ := hF
      by_cases hsmall : ((cc5Split W S).image (cc5Col (n := n))).card + 2 < n
      · exact cc5_reduce_both hn W S iS iC hiS hiC h4 hsmall
      · have himg : ((cc5Split W S).image (cc5Col (n := n))).card ≤ (cc5Split W S).card :=
          Finset.card_image_le
        have hsp := cc5_card_split_le_two W S h4
        have hsp2 : (cc5Split W S).card = 2 := by omega
        have hn4 : n = 4 := by omega
        exact (cc5_four_contra hn4 W S h4 hsp2 iS iC hiS hiC).elim
    · push Not at hF
      refine cc5_reduce_side hn W (univ \ S) hcycC ?_ ?_
      · intro i h
        obtain ⟨v, hv⟩ := hF i
        exact (mem_sdiff.mp (h v)).2 hv
      · rw [SimpleGraph.edgeBoundary_compl]
        exact h4
  · push Not at hE
    exact cc5_reduce_side hn W S hcycS hE h4


/-! ## 3. Cyclic 5-edge-connectivity and girth 5 for all `n >= 3` -/

/-- Every circular word graph `D(W)` of length `2 * n >= 6` (`3 <= n`) is
cyclically `5`-edge-connected. -/
theorem cc5_cyclicallyAtLeast_five {n : Nat} (hn : 3 ≤ n) (W : Fin (2 * n) → CC5Letter) :
    letI : NeZero n := ⟨by omega⟩
    (cc5WordGraph W).CyclicallyAtLeast 5 := by
  have hrec : ∀ k : Nat, ∀ W0 : Fin (2 * (k + 3)) → CC5Letter,
      letI : NeZero (k + 3) := ⟨by omega⟩
      (cc5WordGraph W0).CyclicallyAtLeast 5 := by
    intro k
    induction k with
    | zero =>
      intro W0
      exact cc5_len6_cyclicallyAtLeast_five checkClosedPair3_ok checkTripleRing3_ok W0
    | succ m ih =>
      intro W0 S hS
      by_contra! h4
      have hm' : 4 ≤ m + 1 + 3 := by omega
      obtain ⟨W', S', hcyc', hle'⟩ := cc5_reduce_cut hm' W0 S hS (by omega)
      have hge5 := ih W' S' hcyc'
      have heq_sub : m + 1 + 3 - 1 = m + 3 := by omega
      omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hrec k W

/-- Every circular word graph `D(W)` of length `2 * n >= 6` (`3 <= n`) has
cyclic edge-connectivity equal to `5`. -/
theorem cc5_cyclicallyExactly_five {n : Nat} (hn : 3 ≤ n) (W : Fin (2 * n) → CC5Letter) :
    letI : NeZero n := ⟨by omega⟩
    (cc5WordGraph W).CyclicallyExactly 5 := by
  have : NeZero n := ⟨by omega⟩
  refine SnarkBounds.cyclicallyExactly_of_lower_of_witness (cc5WordGraph W) 5
    (cc5_cyclicallyAtLeast_five hn W) (univ.filter fun x : CC5WordVertex W => x.1 = 0) ?_ ?_
  · let X0 : Finset (CC5WordVertex W) := univ.filter fun x => x.1 = 0
    have h0 : ∀ v, (⟨0, v⟩ : CC5WordVertex W) ∈ X0 := fun v => by simp [X0]
    have h1 : ∀ v, (⟨1, v⟩ : CC5WordVertex W) ∈ univ \ X0 := by
      intro v; simp [X0]
    exact ⟨⟨⟨0, ⟨0, by cases W 0 <;> decide⟩⟩, h0 _⟩,
      ⟨⟨1, ⟨0, by cases W 1 <;> decide⟩⟩, h1 _⟩,
      cc5_cyclicShore_of_block_subset W X0 0 h0,
      cc5_cyclicShore_of_block_subset W (univ \ X0) 1 h1⟩
  · let X0 : Finset (CC5WordVertex W) := univ.filter fun x => x.1 = 0
    rw [cc5_edgeBoundary_split W X0]
    have h_int : ∑ i : Fin (2 * n),
        (SimpleGraph.edgeBoundary (cc5PoleGraph (W i)) (cc5BlockSlice W X0 i)).card = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = 0
      · subst hi
        have hu : cc5BlockSlice W X0 0 = univ := by ext v; simp [cc5BlockSlice, X0]
        rw [hu, Finset.card_eq_zero]
        ext e
        induction e using Sym2.ind with | _ a b =>
        simp [SnarkBounds.pair_mem_boundary_iff_adj]
      · have he : cc5BlockSlice W X0 i = ∅ := by ext v; simp [cc5BlockSlice, X0, hi]
        rw [he, Finset.card_eq_zero]
        ext e
        induction e using Sym2.ind with | _ a b =>
        simp [SnarkBounds.pair_mem_boundary_iff_adj]
    have hj_term : ∀ i : Fin (2 * n),
        (∑ lane : Fin 2,
          if decide ((⟨i, cc5Right (W i) lane⟩ : CC5WordVertex W) ∈ X0) !=
             decide ((⟨i + 1, cc5Left (W (i + 1)) lane⟩ : CC5WordVertex W) ∈ X0) then 1 else 0) =
        if i = 0 ∨ i + 1 = 0 then 2 else 0 := by
      intro i
      by_cases h0 : i = 0
      · subst h0
        have hs : (0 : Fin (2 * n)) + 1 ≠ 0 := cc5Succ_ne_self 0
        simp [X0]
      · by_cases h1 : i + 1 = 0
        · simp [X0, h0, h1]
        · simp [X0, h0, h1]
    have hm1 : (-1 : Fin (2 * n)) + 1 = 0 := neg_add_cancel 1
    have h0_ne_m1 : (0 : Fin (2 * n)) ≠ -1 := by
      intro h
      have h1ne : (1 : Fin (2 * n)) ≠ 0 := fun h' => by
        have h1v : (1 : Fin (2 * n)).val = 1 := Nat.mod_eq_of_lt (show 1 < 2 * n by omega)
        have h0v : (0 : Fin (2 * n)).val = 0 := Nat.zero_mod _
        have := congrArg Fin.val h'
        rw [h1v, h0v] at this
        exact absurd this (by norm_num)
      exact h1ne (neg_eq_zero.mp h.symm)
    have hj_sum : (∑ i : Fin (2 * n), ∑ lane : Fin 2,
        if decide ((⟨i, cc5Right (W i) lane⟩ : CC5WordVertex W) ∈ X0) !=
           decide ((⟨i + 1, cc5Left (W (i + 1)) lane⟩ : CC5WordVertex W) ∈ X0) then 1 else 0) = 4 := by
      simp_rw [hj_term]
      have huniq : ∀ i : Fin (2 * n), (i = 0 ∨ i + 1 = 0) ↔ i = 0 ∨ i = -1 := by
        intro i; constructor <;> rintro (rfl | h)
        · left; rfl
        · right; exact eq_neg_of_add_eq_zero_left h
        · left; rfl
        · right; simp [h]
      simp_rw [huniq]
      rw [← Finset.sum_filter (s := univ) (p := fun i : Fin (2 * n) => i = 0 ∨ i = -1)]
      have hfilt : (univ.filter fun i : Fin (2 * n) => i = 0 ∨ i = -1) = {0, -1} := by
        ext i; simp
      rw [hfilt, Finset.sum_pair h0_ne_m1]
    have hd_sum : (∑ j : Fin n,
        let i : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
        if decide ((⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ X0) !=
           decide ((⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ X0) then 1 else 0) = 1 := by
      have hj0 : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ →
          (let i : Fin (2 * n) := ⟨j.val, by have := j.isLt; omega⟩
           if decide ((⟨i, cc5Diag (W i)⟩ : CC5WordVertex W) ∈ X0) !=
              decide ((⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ : CC5WordVertex W) ∈ X0) then 1 else 0) = 0 := by
        intro j hj
        have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have hi0 : (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * n)) ≠ 0 := fun h =>
          hjv (congrArg Fin.val h)
        have hopp0 : cc5Opp (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * n)) ≠ 0 := by
          intro h
          have hv := congrArg Fin.val h
          have h0v : (0 : Fin (2 * n)).val = 0 := Nat.zero_mod _
          rw [cc5Opp_val, h0v] at hv
          have := j.isLt
          dsimp only at hv
          split_ifs at hv; omega
        have hj0' : j ≠ 0 := fun h => hj (Fin.ext (by simp [h]))
        simp [X0, hopp0, hj0']
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => hj0 j hj) (by simp)]
      have hi0 : (⟨(⟨0, by omega⟩ : Fin n).val, by omega⟩ : Fin (2 * n)) = 0 := Fin.ext rfl
      have hopp0 : cc5Opp (0 : Fin (2 * n)) ≠ 0 := cc5Opp_ne_self 0
      simp [X0, hopp0]
    rw [h_int, hj_sum, hd_sum]

/-- Every circular word graph `D(W)` of length `2 * n >= 6` (`3 <= n`) has girth `5`. -/
theorem cc5_girth_five {n : Nat} (hn : 3 ≤ n) (W : Fin (2 * n) → CC5Letter) :
    letI : NeZero n := ⟨by omega⟩
    (cc5WordGraph W).girth = 5 := by
  have : NeZero n := ⟨by omega⟩
  have hca := cc5_cyclicallyAtLeast_five hn W
  have hex_block : ∀ X : Finset (CC5WordVertex W), X.card ≤ 4 →
      ∃ i : Fin (2 * n), ∀ v : Fin (cc5PoleSize (W i)), (⟨i, v⟩ : CC5WordVertex W) ∉ X := by
    intro X hX
    by_contra h
    push Not at h
    choose f hf using h
    have hinj : Function.Injective (fun i : Fin (2 * n) => (⟨i, f i⟩ : CC5WordVertex W)) := by
      intro i1 i2 heq
      exact congrArg Sigma.fst heq
    have hcard : (univ : Finset (Fin (2 * n))).card ≤ X.card := by
      rw [← Finset.card_map ⟨fun i => (⟨i, f i⟩ : CC5WordVertex W), hinj⟩]
      exact Finset.card_le_card (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_map.mp hx; exact hf i)
    simp at hcard
    omega
  have h3 : ∀ a b c : CC5WordVertex W,
      ¬ ((cc5WordGraph W).Adj a b ∧ (cc5WordGraph W).Adj b c ∧ (cc5WordGraph W).Adj c a) := by
    rintro a b c ⟨hab, hbc, hca'⟩
    have hne_ab : a ≠ b := hab.ne
    have hne_bc : b ≠ c := hbc.ne
    have hne_ca : c ≠ a := hca'.ne
    let X : Finset (CC5WordVertex W) := {a, b, c}
    have hX3 : X.card = 3 := by
      rw [card_insert_of_notMem (by simp [hne_ab, hne_ca.symm]),
          card_insert_of_notMem (by simp [hne_bc]), card_singleton]
    have hX4 : X.card ≤ 4 := by omega
    obtain ⟨i0, hi0⟩ := hex_block X hX4
    have hsub_compl : ∀ v, (⟨i0, v⟩ : CC5WordVertex W) ∈ univ \ X := by
      intro v; simp [hi0 v]
    have hcyc_compl := cc5_cyclicShore_of_block_subset W (univ \ X) i0 hsub_compl
    let va : (X : Set (CC5WordVertex W)) := ⟨a, by simp [X]⟩
    let vb : (X : Set (CC5WordVertex W)) := ⟨b, by simp [X]⟩
    let vc : (X : Set (CC5WordVertex W)) := ⟨c, by simp [X]⟩
    let w3 : ((cc5WordGraph W).induce (X : Set _)).Walk va va :=
      Walk.cons (v := vb) (show ((cc5WordGraph W).induce (X : Set _)).Adj va vb from hab)
        (Walk.cons (v := vc) (show ((cc5WordGraph W).induce (X : Set _)).Adj vb vc from hbc)
          (Walk.cons (show ((cc5WordGraph W).induce (X : Set _)).Adj vc va from hca') Walk.nil))
    have hw3 : w3.IsCycle := by
      refine ⟨⟨⟨by simp [w3, va, vb, vc, hne_ab, hne_bc, hne_ca, hne_ab.symm, hne_ca.symm]⟩,
        by simp [w3]⟩, ?_⟩
      simp [w3, va, vb, vc, hne_bc, hne_ca, hne_ab.symm]
    have hcut : (cc5WordGraph W).IsCyclicCut X :=
      ⟨⟨a, by simp [X]⟩, ⟨⟨i0, ⟨0, by cases W i0 <;> decide⟩⟩, hsub_compl _⟩,
        SnarkBounds.cyclicShore_of_induced_cycle _ X w3 hw3, hcyc_compl⟩
    have h5 := hca X hcut
    have hdeg := SnarkBounds.cubic_degree_sum (cc5WordGraph W) (cc5WordGraph_cubic W) X
    have he_ab : s(a, b) ∈ SimpleGraph.internalEdges (cc5WordGraph W) X := by
      simp [SimpleGraph.internalEdges, SimpleGraph.mem_edgeFinset, hab, X]
    have he_bc : s(b, c) ∈ SimpleGraph.internalEdges (cc5WordGraph W) X := by
      simp [SimpleGraph.internalEdges, SimpleGraph.mem_edgeFinset, hbc, X]
    have he_ca : s(c, a) ∈ SimpleGraph.internalEdges (cc5WordGraph W) X := by
      simp [SimpleGraph.internalEdges, SimpleGraph.mem_edgeFinset, hca', X]
    have hne_e1 : s(a, b) ≠ s(b, c) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne_ab h1
      · exact hne_ca h1.symm
    have hne_e2 : s(a, b) ≠ s(c, a) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne_ca h1.symm
      · exact hne_bc h2
    have hne_e3 : s(b, c) ≠ s(c, a) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne_bc h1
      · exact hne_ab h1.symm
    have h3int : ({s(a, b), s(b, c), s(c, a)} : Finset _).card ≤
        (SimpleGraph.internalEdges (cc5WordGraph W) X).card := by
      refine Finset.card_le_card ?_
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have hcard3 : ({s(a, b), s(b, c), s(c, a)} : Finset _).card = 3 := by
      rw [card_insert_of_notMem (by simp [hne_e1, hne_e2]),
          card_insert_of_notMem (by simp [hne_e3]), card_singleton]
    omega
  have h4 : ∀ a b c d : CC5WordVertex W, a ≠ c → b ≠ d →
      ¬ ((cc5WordGraph W).Adj a b ∧ (cc5WordGraph W).Adj b c ∧
        (cc5WordGraph W).Adj c d ∧ (cc5WordGraph W).Adj d a) := by
    rintro a b c d hac hbd ⟨hab, hbc, hcd, hda⟩
    have hne_ab : a ≠ b := hab.ne
    have hne_bc : b ≠ c := hbc.ne
    have hne_cd : c ≠ d := hcd.ne
    have hne_da : d ≠ a := hda.ne
    let X : Finset (CC5WordVertex W) := {a, b, c, d}
    have hX4 : X.card = 4 := by
      rw [card_insert_of_notMem (by simp [hne_ab, hac, hne_da.symm]),
          card_insert_of_notMem (by simp [hne_bc, hbd]),
          card_insert_of_notMem (by simp [hne_cd]), card_singleton]
    obtain ⟨i0, hi0⟩ := hex_block X (by omega)
    have hsub_compl : ∀ v, (⟨i0, v⟩ : CC5WordVertex W) ∈ univ \ X := by
      intro v; simp [hi0 v]
    have hcyc_compl := cc5_cyclicShore_of_block_subset W (univ \ X) i0 hsub_compl
    let va : (X : Set (CC5WordVertex W)) := ⟨a, by simp [X]⟩
    let vb : (X : Set (CC5WordVertex W)) := ⟨b, by simp [X]⟩
    let vc : (X : Set (CC5WordVertex W)) := ⟨c, by simp [X]⟩
    let vd : (X : Set (CC5WordVertex W)) := ⟨d, by simp [X]⟩
    let w4 : ((cc5WordGraph W).induce (X : Set _)).Walk va va :=
      Walk.cons (v := vb) (show ((cc5WordGraph W).induce (X : Set _)).Adj va vb from hab)
        (Walk.cons (v := vc) (show ((cc5WordGraph W).induce (X : Set _)).Adj vb vc from hbc)
          (Walk.cons (v := vd) (show ((cc5WordGraph W).induce (X : Set _)).Adj vc vd from hcd)
            (Walk.cons (show ((cc5WordGraph W).induce (X : Set _)).Adj vd va from hda) Walk.nil)))
    have hw4 : w4.IsCycle := by
      refine ⟨⟨⟨by simp [w4, va, vb, vc, vd, hne_ab, hne_bc, hne_cd, hne_da, hac, hbd,
        hne_ab.symm, hne_da.symm, hac.symm]⟩,
        by simp [w4]⟩, ?_⟩
      simp [w4, va, vb, vc, vd, hne_bc, hne_cd, hne_da, hbd,
        hne_ab.symm, hac.symm]
    have hcut : (cc5WordGraph W).IsCyclicCut X :=
      ⟨⟨a, by simp [X]⟩, ⟨⟨i0, ⟨0, by cases W i0 <;> decide⟩⟩, hsub_compl _⟩,
        SnarkBounds.cyclicShore_of_induced_cycle _ X w4 hw4, hcyc_compl⟩
    have h5 := hca X hcut
    have hdeg := SnarkBounds.cubic_degree_sum (cc5WordGraph W) (cc5WordGraph_cubic W) X
    have he_ab : s(a, b) ∈ SimpleGraph.internalEdges (cc5WordGraph W) X := by
      simp [SimpleGraph.internalEdges, SimpleGraph.mem_edgeFinset, hab, X]
    have he_bc : s(b, c) ∈ SimpleGraph.internalEdges (cc5WordGraph W) X := by
      simp [SimpleGraph.internalEdges, SimpleGraph.mem_edgeFinset, hbc, X]
    have he_cd : s(c, d) ∈ SimpleGraph.internalEdges (cc5WordGraph W) X := by
      simp [SimpleGraph.internalEdges, SimpleGraph.mem_edgeFinset, hcd, X]
    have he_da : s(d, a) ∈ SimpleGraph.internalEdges (cc5WordGraph W) X := by
      simp [SimpleGraph.internalEdges, SimpleGraph.mem_edgeFinset, hda, X]
    have hne12 : s(a, b) ≠ s(b, c) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne_ab h1
      · exact hac h1
    have hne13 : s(a, b) ≠ s(c, d) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hac h1
      · exact hne_da h1.symm
    have hne14 : s(a, b) ≠ s(d, a) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne_da h1.symm
      · exact hbd h2
    have hne23 : s(b, c) ≠ s(c, d) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne_bc h1
      · exact hbd h1
    have hne24 : s(b, c) ≠ s(d, a) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbd h1
      · exact hne_ab h1.symm
    have hne34 : s(c, d) ≠ s(d, a) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne_cd h1
      · exact hac h1.symm
    have h4int : ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset _).card ≤
        (SimpleGraph.internalEdges (cc5WordGraph W) X).card := by
      refine Finset.card_le_card ?_
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset _).card = 4 := by
      rw [card_insert_of_notMem (by simp [hne12, hne13, hne14]),
          card_insert_of_notMem (by simp [hne23, hne24]),
          card_insert_of_notMem (by simp [hne34]), card_singleton]
    omega
  obtain ⟨v, w5, hw5, hlen5⟩ := cc5_exists_cycle5 W
  exact SnarkBounds.girth_eq_five_of_cycle (cc5WordGraph W) h3 h4 w5 hw5 hlen5

end SnarkBounds.DefectRatio