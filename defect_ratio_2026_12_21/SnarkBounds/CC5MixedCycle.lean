module

@[expose] public section

/-!
# Closed walks in a budget-four column automaton (abstract layer)

Generic list lemmas behind the mixed cut automaton of `thm:cc5interval`.
A column word is a list of states `Q`; the path cost of a linear list is the
sum of the transition costs of consecutive pairs, and a cyclic word of
columns is read as the closed list `w ++ take 1 w`.

Two background states `B` (the empty-type states) and `O` (the full-type
states) are assumed to have zero mutual cost, and every excursion from `B`
through non-background states of cost at most four is assumed to have
weight at most two (`Background.exc`). The arc fields say that a walk from
`B` to `O` (or from `O` to `B`) through non-background states costs at least
four. The finite checks establishing these fields are in
`SnarkBounds.CC5MixedAutomaton`.
-/

namespace SnarkBounds
namespace CC5MixedCycle

variable {Q : Type}

/-- Path cost of a linear list of states. -/
def pc (cost : Q → Q → Nat) : List Q → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: l => cost a b + pc cost (b :: l)

/-- Cyclic cost of a list read as a closed walk. -/
def cyc (cost : Q → Q → Nat) (w : List Q) : Nat := pc cost (w ++ w.take 1)

/-- Weight of a list. -/
def sumW (ω : Q → Nat) (l : List Q) : Nat := (l.map ω).sum

theorem pc_cons_cons (cost : Q → Q → Nat) (a b : Q) (l : List Q) :
    pc cost (a :: b :: l) = cost a b + pc cost (b :: l) := rfl

/-- Splitting the path cost at an interior vertex. -/
theorem pc_append_cons (cost : Q → Q → Nat) (x : List Q) (a : Q) (l : List Q) :
    pc cost (x ++ a :: l) = pc cost (x ++ [a]) + pc cost (a :: l) := by
  induction x with
  | nil => simp [pc]
  | cons c x ih =>
    cases x with
    | nil => simp [pc]
    | cons d x' =>
      simp only [List.cons_append] at ih ⊢
      rw [pc_cons_cons, pc_cons_cons, ih]
      omega

/-- Prefix monotonicity of the path cost. -/
theorem pc_le_append (cost : Q → Q → Nat) (x : List Q) (a : Q) (l : List Q) :
    pc cost (a :: l) ≤ pc cost (x ++ a :: l) := by
  rw [pc_append_cons cost x a l]
  omega

/-- Rotating a closed word preserves its cyclic cost. -/
theorem cyc_rotate (cost : Q → Q → Nat) (s t : List Q) (b : Q) :
    cyc cost (s ++ b :: t) = cyc cost (b :: t ++ s) := by
  cases s with
  | nil => simp
  | cons a s' =>
    have hw : (a :: s' ++ b :: t).take 1 = [a] := rfl
    have hr : (b :: t ++ a :: s').take 1 = [b] := rfl
    unfold cyc
    rw [hw, hr]
    have e1 : (a :: s' ++ b :: t) ++ [a] = (a :: s') ++ b :: (t ++ [a]) := by simp
    have e2 : (b :: t ++ a :: s') ++ [b] = (b :: t) ++ a :: (s' ++ [b]) := by simp
    have e3 : (b :: t) ++ [a] = b :: (t ++ [a]) := by simp
    rw [e1, e2, pc_append_cons cost (a :: s') b (t ++ [a]),
      pc_append_cons cost (b :: t) a (s' ++ [b]), e3]
    have e4 : (a :: s') ++ [b] = a :: (s' ++ [b]) := by simp
    rw [e4]
    omega

theorem sumW_rotate (ω : Q → Nat) (s t : List Q) (b : Q) :
    sumW ω (s ++ b :: t) = sumW ω (b :: t ++ s) := by
  simp only [sumW, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega


/-! ### Splitting lists at a predicate -/

theorem exists_split_first (P : Q → Prop) :
    ∀ (l : List Q), (∃ x ∈ l, P x) →
      ∃ m d r, l = m ++ d :: r ∧ P d ∧ ∀ x ∈ m, ¬ P x
  | [], h => by
    obtain ⟨x, hx, _⟩ := h
    cases hx
  | a :: l, h => by
    by_cases ha : P a
    · exact ⟨[], a, l, rfl, ha, fun x hx => absurd hx (List.not_mem_nil)⟩
    · obtain ⟨x, hx, hPx⟩ := h
      have hxl : ∃ x ∈ l, P x := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hPx ha
        · exact ⟨x, hx', hPx⟩
      obtain ⟨m, d, r, hsplit, hd, hm⟩ := exists_split_first P l hxl
      refine ⟨a :: m, d, r, ?_, hd, ?_⟩
      · rw [hsplit]; rfl
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx''
        · exact ha
        · exact hm x hx''

theorem exists_split_last (P : Q → Prop) :
    ∀ (l : List Q), (∃ x ∈ l, P x) →
      ∃ s u t, l = s ++ u :: t ∧ P u ∧ ∀ x ∈ t, ¬ P x
  | [], h => by
    obtain ⟨x, hx, _⟩ := h
    cases hx
  | a :: l, h => by
    by_cases hl : ∃ x ∈ l, P x
    · obtain ⟨s, u, t, hsplit, hu, ht⟩ := exists_split_last P l hl
      exact ⟨a :: s, u, t, by rw [hsplit]; rfl, hu, ht⟩
    · obtain ⟨x, hx, hPx⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨[], x, l, rfl, hPx, fun y hy => fun hPy => hl ⟨y, hy, hPy⟩⟩
      · exact absurd ⟨x, hx', hPx⟩ hl

/-! ### Background data -/

/-- Background data for one homogeneous state type `B` against the other
`O`. `Good` restricts to the states occurring in admissible cycles. -/
structure Background (cost : Q → Q → Nat) (ω : Q → Nat) (Good B O : Q → Prop) : Prop where
  disj : ∀ x, B x → ¬ O x
  bb_zero : ∀ a b, B a → B b → cost a b = 0
  ω_zero : ∀ a, B a → ω a = 0
  pos : ∀ a b, Good b → ¬ B b → ¬ O b → 1 ≤ cost a b
  exc : ∀ (m : List Q) (b c : Q), B b → B c → m ≠ [] →
    (∀ x ∈ m, Good x ∧ ¬ B x ∧ ¬ O x) → pc cost (b :: (m ++ [c])) ≤ 4 →
    3 ≤ pc cost (b :: (m ++ [c])) ∧ sumW ω m ≤ 2
  arc_BO : ∀ (m : List Q) (b c : Q), B b → O c → (∀ x ∈ m, Good x ∧ ¬ B x ∧ ¬ O x) →
    4 ≤ pc cost (b :: (m ++ [c]))
  arc_OB : ∀ (m : List Q) (b c : Q), O b → B c → (∀ x ∈ m, Good x ∧ ¬ B x ∧ ¬ O x) →
    4 ≤ pc cost (b :: (m ++ [c]))

/-- Excursion lemma: a closed `B`-list of cost at most four, without `O`,
has weight at most two, and weight zero when its cost is at most two. -/
theorem closed_B_aux (cost : Q → Q → Nat) (ω : Q → Nat) (Good B O : Q → Prop)
    (hB : Background cost ω Good B O) :
    ∀ (n : Nat) (b : Q) (r : List Q), (b :: r).length ≤ n → B b →
      (∀ x ∈ b :: r, Good x ∧ ¬ O x) →
      (∃ e, B e ∧ (b :: r).getLast? = some e) →
      (pc cost (b :: r) ≤ 4 → sumW ω (b :: r) ≤ 2) ∧
        (pc cost (b :: r) ≤ 2 → sumW ω (b :: r) = 0)
  | 0, b, r, hlen, _, _, _ => by
    simp at hlen
  | n + 1, b, [], _, hb, _, _ => by
    refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
      simp [sumW, hB.ω_zero b hb]
  | n + 1, b, c :: r', hlen, hb, hgood, hend => by
    by_cases hc : B c
    · have hcost := hB.bb_zero b c hb hc
      have hω := hB.ω_zero b hb
      have ih := closed_B_aux cost ω Good B O hB n c r' (by simp at hlen ⊢; omega) hc
        (fun x hx => hgood x (by simp [hx]))
        (by
          obtain ⟨e, he, hl⟩ := hend
          exact ⟨e, he, by simpa [List.getLast?_cons_cons] using hl⟩)
      have hpc : pc cost (b :: c :: r') = pc cost (c :: r') := by
        rw [pc_cons_cons, hcost, Nat.zero_add]
      have hsw : sumW ω (b :: c :: r') = sumW ω (c :: r') := by
        simp [sumW, hω]
      rw [hpc, hsw]
      exact ih
    · -- `c` is not in `B`: cut out the first excursion.
      obtain ⟨e, he, hl⟩ := hend
      have hex : ∃ x ∈ c :: r', B x := by
        obtain ⟨y, hy⟩ := List.getLast?_eq_some_iff.mp hl
        cases y with
        | nil => simp at hy
        | cons y1 ys =>
          simp only [List.cons_append] at hy
          have hcr : c :: r' = ys ++ [e] := (List.cons.inj hy).2
          exact ⟨e, by rw [hcr]; simp, he⟩
      obtain ⟨m, d, r'', hsplit, hd, hm⟩ := exists_split_first B (c :: r') hex
      have hm_ne : m ≠ [] := by
        rintro rfl
        simp only [List.nil_append, List.cons.injEq] at hsplit
        exact hc (hsplit.1 ▸ hd)
      have hsplitL : b :: c :: r' = (b :: m) ++ d :: r'' := by
        simp [hsplit]
      have hpc : pc cost (b :: c :: r') = pc cost (b :: (m ++ [d])) + pc cost (d :: r'') := by
        have hx : (b :: m) ++ [d] = b :: (m ++ [d]) := by simp
        rw [hsplitL, pc_append_cons, hx]
      have hω := hB.ω_zero b hb
      have hωd := hB.ω_zero d hd
      have hsw : sumW ω (b :: c :: r') = sumW ω m + sumW ω (d :: r'') := by
        rw [hsplitL]
        simp [sumW, hω, hωd]
      have hgood' : ∀ x ∈ d :: r'', Good x ∧ ¬ O x := by
        intro x hx
        apply hgood x
        rw [hsplitL]
        simp [hx]
      have hgm : ∀ x ∈ m, Good x ∧ ¬ B x ∧ ¬ O x := by
        intro x hx
        have hx' := hgood x (by rw [hsplitL]; simp [hx])
        exact ⟨hx'.1, hm x hx, hx'.2⟩
      have hlen' : (d :: r'').length ≤ n := by
        have h1 := congrArg List.length hsplitL
        have hm1 : 1 ≤ m.length := List.length_pos_iff.mpr hm_ne
        simp only [List.length_append, List.length_cons] at h1 hlen ⊢
        omega
      have hend' : ∃ e', B e' ∧ (d :: r'').getLast? = some e' := by
        refine ⟨e, he, ?_⟩
        have hl' := hl
        rw [hsplitL, List.getLast?_append] at hl'
        obtain ⟨y, hy⟩ : ∃ y, (d :: r'').getLast? = some y := by
          rcases h : (d :: r'').getLast? with _ | y
          · exact absurd h (by simp)
          · exact ⟨y, rfl⟩
        rw [hy] at hl' ⊢
        simpa using hl'
      have ih := closed_B_aux cost ω Good B O hB n d r'' hlen' hd hgood' hend'
      have key : pc cost (b :: c :: r') ≤ 4 →
          3 ≤ pc cost (b :: (m ++ [d])) ∧ sumW ω m ≤ 2 := fun h4 =>
        hB.exc m b d hb hd hm_ne hgm (by omega)
      constructor
      · intro h4
        obtain ⟨h3, hwm⟩ := key h4
        have hzero : sumW ω (d :: r'') = 0 := ih.2 (by omega)
        rw [hsw, hzero]
        omega
      · intro h2
        exfalso
        obtain ⟨h3, _⟩ := key (by omega)
        omega


/-- A `B`-to-`B` closed list through an `O`-state costs at least eight. -/
theorem two_arc (cost : Q → Q → Nat) (ω : Q → Nat) (Good B O : Q → Prop)
    (hB : Background cost ω Good B O) (b : Q) (r : List Q) (hb : B b)
    (hGood : ∀ x ∈ b :: r, Good x) (hcl : (b :: r).getLast? = some b)
    (hO : ∃ o ∈ b :: r, O o) : 8 ≤ pc cost (b :: r) := by
  obtain ⟨m1, o1, r1, hsplit1, ho1, hm1⟩ := exists_split_first O (b :: r) hO
  have hm1ne : m1 ≠ [] := by
    rintro rfl
    simp only [List.nil_append, List.cons.injEq] at hsplit1
    exact hB.disj b hb (by rw [hsplit1.1]; exact ho1)
  obtain ⟨m1', hm1eq⟩ : ∃ m1', m1 = b :: m1' := by
    cases m1 with
    | nil => exact absurd rfl hm1ne
    | cons a m1' =>
      simp only [List.cons_append, List.cons.injEq] at hsplit1
      exact ⟨m1', by rw [← hsplit1.1]⟩
  have hbm1 : b ∈ m1 := by rw [hm1eq]; simp
  obtain ⟨s, u, t, hst, hu, hnt⟩ := exists_split_last B m1 ⟨b, hbm1, hb⟩
  have hGm : ∀ x ∈ m1, x ∈ b :: r := fun x hx => by
    rw [hsplit1]; simp [hx]
  have htGood : ∀ x ∈ t, Good x ∧ ¬ B x ∧ ¬ O x := fun x hx =>
    ⟨hGood x (hGm x (by rw [hst]; simp [hx])), hnt x hx,
      hm1 x (by rw [hst]; simp [hx])⟩
  have arc1 : 4 ≤ pc cost (u :: t ++ [o1]) := hB.arc_BO t u o1 hu ho1 htGood
  -- the suffix after the first `O` ends with the closing `b`
  have hlist : b :: r = (s ++ u :: t) ++ o1 :: r1 := by
    rw [hsplit1, hst]
  obtain ⟨q, o2, r2, hR2, ho2, hnO2⟩ :=
    exists_split_last O (o1 :: r1) ⟨o1, by simp, ho1⟩
  have hlR : (o1 :: r1).getLast? = some b := by
    have h := hcl
    rw [hlist, List.getLast?_append] at h
    cases hh : (o1 :: r1).getLast? with
    | none => exact absurd hh (by simp)
    | some y => simpa [hh] using h
  rw [hR2] at hlR
  have hr2ne : r2 ≠ [] := by
    rintro rfl
    simp at hlR
    exact hB.disj b hb (by rw [← hlR]; exact ho2)
  obtain ⟨y, r2', hr2eq⟩ : ∃ y r2', r2 = y :: r2' := by
    cases r2 with
    | nil => exact absurd rfl hr2ne
    | cons y r2' => exact ⟨y, r2', rfl⟩
  rw [hr2eq] at hlR hnO2
  simp only [List.getLast?_append, List.getLast?_cons_cons] at hlR
  have hbr2 : b ∈ y :: r2' := by
    rw [hr2eq] at hr2ne
    cases hh : (y :: r2').getLast? with
    | none => exact absurd hh (by simp)
    | some z =>
      simp [hh] at hlR
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hh
      rw [hys]
      simp [← hlR]
  obtain ⟨t2, v, t3, hr2split, hv, hnt2⟩ := exists_split_first B (y :: r2') ⟨b, hbr2, hb⟩
  have ht2Good : ∀ x ∈ t2, Good x ∧ ¬ B x ∧ ¬ O x := by
    intro x hx
    have hxr2 : x ∈ y :: r2' := by rw [← hr2eq, hr2eq]; rw [hr2split]; simp [hx]
    have hxo : x ∈ o1 :: r1 := by rw [hR2]; simp [hr2eq ▸ hxr2]
    have hxr : x ∈ b :: r := by
      rw [hlist]
      exact List.mem_append.mpr (Or.inr hxo)
    refine ⟨hGood x hxr, hnt2 x hx, hnO2 x hxr2⟩
  have arc2 : 4 ≤ pc cost (o2 :: t2 ++ [v]) := hB.arc_OB t2 o2 v ho2 hv ht2Good
  have e1 : pc cost (b :: r) = pc cost ((s ++ u :: t) ++ [o1]) + pc cost (o1 :: r1) := by
    rw [hlist, pc_append_cons]
  have e2 : pc cost (u :: t ++ [o1]) ≤ pc cost ((s ++ u :: t) ++ [o1]) := by
    have := pc_le_append cost s u (t ++ [o1])
    simpa using this
  have e3 : pc cost (o2 :: (t2 ++ v :: t3)) ≤ pc cost (o1 :: r1) := by
    rw [hR2, hr2eq, hr2split]
    exact pc_le_append cost q o2 (t2 ++ v :: t3)
  have e4 : pc cost (o2 :: (t2 ++ v :: t3)) = pc cost (o2 :: t2 ++ [v]) + pc cost (v :: t3) := by
    have h : o2 :: (t2 ++ v :: t3) = (o2 :: t2) ++ v :: t3 := by simp
    rw [h, pc_append_cons]
  omega


/-- Cost lower bound by counting: every entered state costs at least one. -/
theorem count_le_pc (cost : Q → Q → Nat) (P : Q → Prop)
    (hpos : ∀ a b, P b → 1 ≤ cost a b) :
    ∀ (l : List Q) (a : Q), (∀ x ∈ l, P x) → l.length ≤ pc cost (a :: l)
  | [], _, _ => by simp
  | c :: l, a, h => by
    have ih := count_le_pc cost P hpos l c (fun x hx => h x (by simp [hx]))
    have h1 := hpos a c (h c (by simp))
    rw [pc_cons_cons]
    simp only [List.length_cons]
    omega

/-- A closed `B`-word with no `O`-state and cost at most four has small weight. -/
theorem one_sided (cost : Q → Q → Nat) (ω : Q → Nat) (Good B O : Q → Prop)
    (hB : Background cost ω Good B O) (w : List Q) (hGood : ∀ x ∈ w, Good x)
    (hcc : cyc cost w ≤ 4) (hBw : ∃ b ∈ w, B b) (hOw : ∀ x ∈ w, ¬ O x) :
    sumW ω w ≤ 2 := by
  obtain ⟨b, hbw, hb⟩ := hBw
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hbw
  have hrot := cyc_rotate cost s t b
  have hsw := sumW_rotate ω s t b
  have hcyc : cyc cost (b :: t ++ s) = pc cost (b :: (t ++ s ++ [b])) := by
    unfold cyc
    have h1 : (b :: t ++ s).take 1 = [b] := rfl
    rw [h1]
    simp
  have hmem : ∀ x ∈ b :: (t ++ s ++ [b]), x ∈ s ++ b :: t := by
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    grind
  have hK := (closed_B_aux cost ω Good B O hB _ b (t ++ s ++ [b]) (Nat.le_refl _) hb
    (fun x hx => ⟨hGood x (hmem x hx), hOw x (hmem x hx)⟩)
    ⟨b, hb, List.getLast?_eq_some_iff.mpr ⟨b :: (t ++ s), by simp⟩⟩).1
    (by rw [← hcyc, ← hrot]; exact hcc)
  have hωb := hB.ω_zero b hb
  have hsum : sumW ω (b :: (t ++ s ++ [b])) = sumW ω (s ++ b :: t) := by
    rw [hsw]
    simp only [sumW, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      List.map_nil, List.sum_nil] at hK ⊢
    omega
  omega

/-- Dichotomy for a closed word of length at least five and cost at most four:
the two background types cannot both occur, and each excludes the other's
weight bound. -/
theorem closed_word_dichotomy (cost : Q → Q → Nat) (ω ω' : Q → Nat)
    (Good B O : Q → Prop)
    (hB : Background cost ω Good B O) (hO : Background cost ω' Good O B)
    (w : List Q) (hGood : ∀ x ∈ w, Good x) (hlen : 5 ≤ w.length)
    (hcc : cyc cost w ≤ 4) :
    ((∃ b ∈ w, B b) ∧ ∀ x ∈ w, ¬ O x) ∧ sumW ω w ≤ 2 ∨
      ((∃ o ∈ w, O o) ∧ ∀ x ∈ w, ¬ B x) ∧ sumW ω' w ≤ 2 := by
  by_cases hb : ∃ b ∈ w, B b
  · by_cases ho : ∃ o ∈ w, O o
    · exfalso
      obtain ⟨b, hbw, hbB⟩ := hb
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hbw
      have hrot := cyc_rotate cost s t b
      have hcyc : cyc cost (b :: t ++ s) = pc cost (b :: (t ++ s ++ [b])) := by
        unfold cyc
        have h1 : (b :: t ++ s).take 1 = [b] := rfl
        rw [h1]
        simp
      have hmem : ∀ x ∈ b :: (t ++ s ++ [b]), x ∈ s ++ b :: t := by
        intro x hx
        simp only [List.mem_cons, List.mem_append] at hx ⊢
        grind
      have hmem' : ∀ x ∈ s ++ b :: t, x ∈ b :: (t ++ s ++ [b]) := by
        intro x hx
        simp only [List.mem_cons, List.mem_append] at hx ⊢
        grind
      obtain ⟨o, how, hoO⟩ := ho
      have h8 := two_arc cost ω Good B O hB b (t ++ s ++ [b]) hbB
        (fun x hx => hGood x (hmem x hx))
        (List.getLast?_eq_some_iff.mpr ⟨b :: (t ++ s), by simp⟩)
        ⟨o, hmem' o how, hoO⟩
      have hc4 : pc cost (b :: (t ++ s ++ [b])) ≤ 4 := by
        rw [← hcyc, ← hrot]
        exact hcc
      omega
    · left
      refine ⟨⟨by simpa using hb, fun x hx => fun hOx => ho ⟨x, hx, hOx⟩⟩, ?_⟩
      exact one_sided cost ω Good B O hB w hGood hcc hb (fun x hx => fun hOx => ho ⟨x, hx, hOx⟩)
  · by_cases ho : ∃ o ∈ w, O o
    · right
      refine ⟨⟨ho, fun x hx hBx => hb ⟨x, hx, hBx⟩⟩, ?_⟩
      exact one_sided cost ω' Good O B hO w hGood hcc ho (fun x hx hBx => hb ⟨x, hx, hBx⟩)
    · exfalso
      have hP : ∀ a c, (Good c ∧ ¬ B c ∧ ¬ O c) → 1 ≤ cost a c :=
        fun a c hc => hB.pos a c hc.1 hc.2.1 hc.2.2
      obtain ⟨w0, w'', rfl⟩ : ∃ w0 w'', w = w0 :: w'' := by
        cases w with
        | nil => simp at hlen
        | cons a w'' => exact ⟨a, w'', rfl⟩
      have hcyc : cyc cost (w0 :: w'') = pc cost (w0 :: (w'' ++ [w0])) := by
        unfold cyc
        have h1 : (w0 :: w'').take 1 = [w0] := rfl
        rw [h1]
        simp
      have hall : ∀ x ∈ w'' ++ [w0], Good x ∧ ¬ B x ∧ ¬ O x := by
        intro x hx
        have hxw : x ∈ w0 :: w'' := by
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact List.mem_cons_of_mem _ hx
          · exact List.mem_cons_self
        exact ⟨hGood x hxw, fun hBx => hb ⟨x, hxw, hBx⟩, fun hOx => ho ⟨x, hxw, hOx⟩⟩
      have hc := count_le_pc cost (fun c => Good c ∧ ¬ B c ∧ ¬ O c) hP (w'' ++ [w0]) w0 hall
      rw [← hcyc] at hc
      simp only [List.length_append, List.length_cons, List.length_nil] at hc hlen
      omega

end CC5MixedCycle
end SnarkBounds
