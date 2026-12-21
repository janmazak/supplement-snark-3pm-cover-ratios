module

public import SnarkBounds.AlternatingWordConnectivity
public import SnarkBounds.FourPoleClosure

@[expose] public section


namespace SnarkBounds

/-- Forget the ordinary vertex of a `T` or `B` column and project its pole
vertices back to `Fin 9`. The arbitrary values on ordinary and `R` vertices
are never used; this function supplies a left inverse for the pole embedding. -/
def poleColumnProjection : (k : ColumnKind) → ColumnVertex k → Fin 9
  | .T, Sum.inl u => u
  | .T, Sum.inr _ => 0
  | .B, Sum.inl u => u
  | .B, Sum.inr _ => 0
  | .R, _ => 0

lemma poleColumnProjection_poleColumnVertex
    (k : ColumnKind) (hk : k ≠ .R) (u : Fin 9) :
    poleColumnProjection k (poleColumnVertex k hk u) = u := by
  cases k with
  | T => rfl
  | B => rfl
  | R => exact (hk rfl).elim

/-- Embed the internal Petersen 3-pole of one non-`R` column. -/
def poleColumnEmbedding {n : Nat} (W : Fin n → ColumnKind)
    (i : Fin n) (hi : W i ≠ .R) : Fin 9 ↪ WordVertex W where
  toFun := fun u => ⟨i, poleColumnVertex (W i) hi u⟩
  inj' := by
    intro u v h
    have h' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hp := congrArg (poleColumnProjection (W i)) h'
    simpa [poleColumnProjection_poleColumnVertex] using hp

/-- Internal pole adjacency maps into the circular word graph. -/
def poleColumnHom {n : Nat} [NeZero n] (W : Fin n → ColumnKind)
    (i : Fin n) (hi : W i ≠ .R) : petersenThreePole →g circularWordGraph W where
  toFun := poleColumnEmbedding W i hi
  map_rel' := by
    intro u v huv
    unfold circularWordGraph
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun heq => huv.ne ((poleColumnEmbedding W i hi).injective heq), ?_⟩
    left
    left
    refine ⟨i, poleColumnVertex (W i) hi u, poleColumnVertex (W i) hi v, ?_, rfl, rfl⟩
    have hedge : s(u, v) ∈ poleEdges.toFinset := by
      have h := (SimpleGraph.fromRel_adj _ _ _).mp huv
      simpa [Sym2.eq_swap] using h.2
    generalize hk : W i = k at hi ⊢
    cases k with
    | T => exact Or.inl hedge
    | B => exact Or.inl hedge
    | R => exact (hi rfl).elim

/-- The internal Petersen 5-cycle transported to one pole column. -/
noncomputable def poleColumnCycle5 {n : Nat} [NeZero n]
    (W : Fin n → ColumnKind) (i : Fin n) (hi : W i ≠ .R) :
    (circularWordGraph W).Walk (poleColumnEmbedding W i hi 0)
      (poleColumnEmbedding W i hi 0) :=
  petersenThreePoleCycle5.map (poleColumnHom W i hi)

lemma poleColumnCycle5_isCycle {n : Nat} [NeZero n]
    (W : Fin n → ColumnKind) (i : Fin n) (hi : W i ≠ .R) :
    (poleColumnCycle5 W i hi).IsCycle := by
  exact petersenThreePoleCycle5_isCycle.map (poleColumnEmbedding W i hi).injective

lemma poleColumnCycle5_length {n : Nat} [NeZero n]
    (W : Fin n → ColumnKind) (i : Fin n) (hi : W i ≠ .R) :
    (poleColumnCycle5 W i hi).length = 5 := by
  simp [poleColumnCycle5, petersenThreePoleCycle5, SimpleGraph.Walk.map,
    SimpleGraph.Walk.length]

/-- The easy witness half of the alternating-word girth theorem. -/
theorem alternatingWordGraph_girth_le_five (n : Nat) (hn : 0 < n) :
    (alternatingWordGraph n hn).girth ≤ 5 := by
  let : NeZero (2 * n) := ⟨by omega⟩
  let i : Fin (2 * n) := ⟨0, by omega⟩
  have hi : alternatingWord n i ≠ .R := by simp [alternatingWord, i]
  change (circularWordGraph (alternatingWord n)).girth ≤ 5
  exact (girth_le_cycle_length (poleColumnCycle5 (alternatingWord n) i hi)
    (poleColumnCycle5_isCycle (alternatingWord n) i hi)).trans_eq
      (poleColumnCycle5_length (alternatingWord n) i hi)

lemma columnInternalRelRaw_no_triangle {n : Nat} {W : Fin n -> ColumnKind} {i : Fin n}
    (hT : W i = .T ∨ W i = .B)
    (a b c : ColumnVertex (W i)) :
    a = b ∨ b = c ∨ c = a ∨
    ¬ (columnInternalRelRaw (W i) a b ∧ columnInternalRelRaw (W i) b c ∧
        columnInternalRelRaw (W i) c a) := by
  revert a b c
  rcases hT with h | h
  · rw [h]; decide +kernel
  · rw [h]; decide +kernel

lemma columnInternalRelRaw_no_four_cycle {n : Nat} {W : Fin n -> ColumnKind} {i : Fin n}
    (hT : W i = .T ∨ W i = .B)
    (a b c d : ColumnVertex (W i)) :
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d ∨
    ¬ (columnInternalRelRaw (W i) a b ∧ columnInternalRelRaw (W i) b c ∧
        columnInternalRelRaw (W i) c d ∧ columnInternalRelRaw (W i) d a) := by
  revert a b c d
  rcases hT with h | h
  · rw [h]; decide +kernel
  · rw [h]; decide +kernel

lemma wordRailRel_columns_ne {n : Nat} [NeZero n] {W : Fin n → ColumnKind}
    (h2 : 2 ≤ n) {x y : WordVertex W} (h : wordRailRel W x y) : x.1 ≠ y.1 := by
  intro hcon
  obtain ⟨i, r, hxy⟩ := h
  rcases hxy with hxy | hxy
  · have h1 : x.1 = i := congrArg Sigma.fst hxy.1
    have h3 : y.1 = finNextOf n i := congrArg Sigma.fst hxy.2
    exact (finNextOf_ne_self n (by omega) i) (h3.symm.trans (hcon.symm.trans h1))
  · have h1 : x.1 = finNextOf n i := congrArg Sigma.fst hxy.1
    have h3 : y.1 = i := congrArg Sigma.fst hxy.2
    exact (finNextOf_ne_self n (by omega) i) (h1.symm.trans (hcon.trans h3))

lemma circularWordGraph_loopless {n : Nat} [NeZero n] {W : Fin n → ColumnKind}
    (x : WordVertex W) : ¬ (circularWordGraph W).Adj x x := by
  unfold circularWordGraph
  rw [SimpleGraph.fromRel_adj]
  exact fun h => h.1 rfl

lemma circularWordGraph_adj_internal_of_same_col {n : Nat} [NeZero n] {W : Fin n → ColumnKind}
    (h2 : 2 ≤ n) {x y : WordVertex W} (hcol : x.1 = y.1)
    (hadj : (circularWordGraph W).Adj x y) :
    wordColumnInternalRel W x y := by
  unfold circularWordGraph at hadj
  rw [SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with (h | h) | (h | h)
  · exact h
  · exact absurd hcol (wordRailRel_columns_ne h2 h)
  · exact wordColumnInternalRel_symm W y x h
  · exact absurd hcol.symm (wordRailRel_columns_ne h2 h)


/-- Local part of the alternating-word girth proof: a cycle supported in a
single column is a cycle of the Petersen 3-pole with its rung vertex, hence
has length at least five. -/
theorem alternatingWordCycle_length_local
    (n : Nat) (hn : 0 < n)
    (v : WordVertex (alternatingWord n))
    (p : (alternatingWordGraph n hn).Walk v v) (hp : p.IsCycle)
    (hlocal : (walkVisitedBlocks (fun z : WordVertex (alternatingWord n) => z.1) p).card <= 1) :
    5 <= p.length := by
  by_contra hlt
  push Not at hlt
  let : NeZero (2 * n) := ⟨by omega⟩
  have hT : alternatingWord n v.1 = .T ∨ alternatingWord n v.1 = .B := by
    dsimp [alternatingWord]; split <;> simp
  have hvB : v.1 ∈ walkVisitedBlocks (fun z : WordVertex (alternatingWord n) => z.1) p := by
    simp only [walkVisitedBlocks, Finset.mem_image]
    exact ⟨v, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p), rfl⟩
  have hBsub : (walkVisitedBlocks (fun z : WordVertex (alternatingWord n) => z.1) p) ⊆ {v.1} := by
    intro j hj
    by_contra hjne
    have hne : v.1 ≠ j := fun h => hjne (Finset.mem_singleton.mpr h.symm)
    have hpair : ({v.1, j} : Finset (Fin (2 * n))) ⊆
        walkVisitedBlocks (fun z : WordVertex (alternatingWord n) => z.1) p := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hvB
      · exact hj
    have hc := Finset.card_le_card hpair
    have hpairs : ({v.1, j} : Finset (Fin (2 * n))).card = 2 := Finset.card_pair hne
    rw [hpairs] at hc
    have hBc : (walkVisitedBlocks (fun z : WordVertex (alternatingWord n) => z.1) p).card <= 1 :=
      hlocal
    omega
  have hcol : ∀ w ∈ p.support, w.1 = v.1 := by
    intro w hw
    have hw' : w.1 ∈ walkVisitedBlocks (fun z : WordVertex (alternatingWord n) => z.1) p := by
      simp only [walkVisitedBlocks, Finset.mem_image]
      exact ⟨w, List.mem_toFinset.mpr hw, rfl⟩
    simpa using hBsub hw'
  have hint : ∀ ⦃a b : WordVertex (alternatingWord n)⦄,
      (alternatingWordGraph n hn).Adj a b → a ∈ p.support → b ∈ p.support →
      wordColumnInternalRel (alternatingWord n) a b := by
    intro a b hab hasp hbsp
    exact circularWordGraph_adj_internal_of_same_col (by omega)
      (by rw [hcol a hasp, hcol b hbsp]) hab
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ x _ h1 p1 =>
    cases p1 with
    | nil =>
        exact circularWordGraph_loopless v h1
    | @cons _ y _ h2 p2 =>
      cases p2 with
      | nil =>
          have hnod := hp.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
            List.nodup_cons, List.mem_cons, List.not_mem_nil,
            Sym2.eq_swap] at hnod
          exact hnod.1 (Or.inl trivial)
      | @cons _ z _ h3 p3 =>
        cases p3 with
        | nil =>
            have hsup : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).support = [v, x, y, v] := by
              simp [SimpleGraph.Walk.support_cons]
            have hnod : (x :: y :: [v]).Nodup := hp.support_nodup
            have hxs : x ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).support := by
              rw [hsup]; simp
            have hys : y ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).support := by
              rw [hsup]; simp
            have hvs : v ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).support := by
              rw [hsup]; simp
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
              not_or] at hnod
            have hxy : x ≠ y := hnod.1.1
            have hxv : x ≠ v := hnod.1.2.1
            have hyv : y ≠ v := hnod.2.1.1
            obtain ⟨i1, a1, a2, hrel1, hv1, hx1⟩ := hint h1 hvs hxs
            obtain ⟨i2, b1, b2, hrel2, hx2, hy2⟩ := hint h2 hxs hys
            obtain ⟨i3, c1, c2, hrel3, hy3, hv3⟩ := hint h3 hys hvs
            subst hv1
            subst hx1
            subst hy2
            rw [Sigma.mk.injEq] at hx2
            have hi2 : i1 = i2 := hx2.1
            subst hi2
            have hb1 : a2 = b1 := eq_of_heq hx2.2
            subst hb1
            rw [Sigma.mk.injEq] at hy3
            have hi3 : i1 = i3 := hy3.1
            subst hi3
            have hc1 : b2 = c1 := eq_of_heq hy3.2
            subst hc1
            rw [Sigma.mk.injEq] at hv3
            have hc2 : a1 = c2 := eq_of_heq hv3.2
            subst hc2
            rcases columnInternalRelRaw_no_triangle hT a1 a2 b2 with heq | heq | heq | hrel
            · exact hxv (by rw [heq])
            · exact hxy (by rw [heq])
            · exact hyv (by rw [heq])
            · exact hrel ⟨hrel1, hrel2, hrel3⟩
        | @cons _ w _ h4 p4 =>
          cases p4 with
          | nil =>
              have hsup : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                  (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                    SimpleGraph.Walk.nil)))).support = [v, x, y, z, v] := by
                simp [SimpleGraph.Walk.support_cons]
              have hnod : (x :: y :: z :: [v]).Nodup := hp.support_nodup
              have hxs : x ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                  (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                    SimpleGraph.Walk.nil)))).support := by
                rw [hsup]; simp
              have hys : y ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                  (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                    SimpleGraph.Walk.nil)))).support := by
                rw [hsup]; simp
              have hzs : z ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                  (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                    SimpleGraph.Walk.nil)))).support := by
                rw [hsup]; simp
              have hvs : v ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                  (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4
                    SimpleGraph.Walk.nil)))).support := by
                rw [hsup]; simp
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
                not_or] at hnod
              have hxy : x ≠ y := hnod.1.1
              have hxz : x ≠ z := hnod.1.2.1
              have hxv : x ≠ v := hnod.1.2.2.1
              have hyz : y ≠ z := hnod.2.1.1
              have hyv : y ≠ v := hnod.2.1.2.1
              have hzv : z ≠ v := hnod.2.2.1.1
              obtain ⟨i1, a1, a2, hrel1, hv1, hx1⟩ := hint h1 hvs hxs
              obtain ⟨i2, b1, b2, hrel2, hx2, hy2⟩ := hint h2 hxs hys
              obtain ⟨i3, c1, c2, hrel3, hy3, hz3⟩ := hint h3 hys hzs
              obtain ⟨i4, d1, d2, hrel4, hz4, hv4⟩ := hint h4 hzs hvs
              subst hv1
              subst hx1
              subst hy2
              subst hz3
              rw [Sigma.mk.injEq] at hx2
              have hi2 : i1 = i2 := hx2.1
              subst hi2
              have hb1 : a2 = b1 := eq_of_heq hx2.2
              subst hb1
              rw [Sigma.mk.injEq] at hy3
              have hi3 : i1 = i3 := hy3.1
              subst hi3
              have hc1 : b2 = c1 := eq_of_heq hy3.2
              subst hc1
              rw [Sigma.mk.injEq] at hz4
              have hi4 : i1 = i4 := hz4.1
              subst hi4
              have hd1 : c2 = d1 := eq_of_heq hz4.2
              subst hd1
              rw [Sigma.mk.injEq] at hv4
              have hd2 : a1 = d2 := eq_of_heq hv4.2
              subst hd2
              rcases columnInternalRelRaw_no_four_cycle hT a1 a2 b2 c2 with heq | heq | heq | heq | heq | heq | hrel
              · exact hxv (by rw [heq])
              · exact hyv (by rw [heq])
              · exact hzv (by rw [heq])
              · exact hxy (by rw [heq])
              · exact hxz (by rw [heq])
              · exact hyz (by rw [heq])
              · exact hrel ⟨hrel1, hrel2, hrel3, hrel4⟩
          | cons _ _ =>
              simp only [SimpleGraph.Walk.length_cons] at hlt
              omega

/-! ### Junction case development -/

open SimpleGraph

lemma wordAdj_column_eq_or_rail {n : Nat} [NeZero n] {W : Fin n → ColumnKind}
    {a b : WordVertex W} (h : (circularWordGraph W).Adj a b) :
    a.1 = b.1 ∨ wordRailRel W a b := by
  unfold circularWordGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with (hi | hr) | (hi | hr)
  · obtain ⟨i, u, v, _, hx, hy⟩ := hi
    left
    rw [hx, hy]
  · exact Or.inr hr
  · obtain ⟨i, u, v, _, hx, hy⟩ := hi
    left
    rw [hx, hy]
  · exact Or.inr (wordRailRel_symm W _ _ hr)

lemma finNextOf_inj {n : Nat} [NeZero n] {i j : Fin n}
    (h : finNextOf n i = finNextOf n j) : i = j := by
  apply Fin.ext
  have hv : (i.val + 1) % n = (j.val + 1) % n := by
    have hv0 := congrArg Fin.val h
    dsimp [finNextOf] at hv0
    exact hv0
  have hn : 0 < n := NeZero.pos n
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge (i.val + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hv
    rcases Nat.lt_or_ge (j.val + 1) n with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at hv
      omega
    · have hj1 : j.val + 1 = n := by omega
      rw [hj1, Nat.mod_self] at hv
      omega
  · have hi1 : i.val + 1 = n := by omega
    rw [hi1, Nat.mod_self] at hv
    rcases Nat.lt_or_ge (j.val + 1) n with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at hv
      omega
    · have hj1 : j.val + 1 = n := by omega
      rw [hj1, Nat.mod_self] at hv
      omega

lemma forwardRail_T_shape {r : Fin 2} {u : ColumnVertex .T}
    (h : u = forwardRail .T r) :
    u = Sum.inl (poleTerminal 1) ∨ u = Sum.inl (poleTerminal 2) ∨ u = Sum.inr () := by
  subst h
  fin_cases r <;> simp [forwardRail, poleTerminal]

lemma backwardRail_T_shape {r : Fin 2} {u : ColumnVertex .T}
    (h : u = backwardRail .T r) :
    u = Sum.inl (poleTerminal 1) ∨ u = Sum.inl (poleTerminal 2) ∨ u = Sum.inr () := by
  subst h
  fin_cases r <;> simp [backwardRail, poleTerminal]

lemma forwardRail_B_shape {r : Fin 2} {u : ColumnVertex .B}
    (h : u = forwardRail .B r) :
    u = Sum.inl (poleTerminal 1) ∨ u = Sum.inl (poleTerminal 2) ∨ u = Sum.inr () := by
  subst h
  fin_cases r <;> simp [forwardRail, poleTerminal]

lemma backwardRail_B_shape {r : Fin 2} {u : ColumnVertex .B}
    (h : u = backwardRail .B r) :
    u = Sum.inl (poleTerminal 1) ∨ u = Sum.inl (poleTerminal 2) ∨ u = Sum.inr () := by
  subst h
  fin_cases r <;> simp [backwardRail, poleTerminal]

lemma forwardRail_T_inj {r r' : Fin 2} (h : forwardRail .T r = forwardRail .T r') :
    r = r' := by
  fin_cases r <;> fin_cases r' <;> simp [forwardRail] at h ⊢

lemma backwardRail_T_inj {r r' : Fin 2} (h : backwardRail .T r = backwardRail .T r') :
    r = r' := by
  fin_cases r <;> fin_cases r' <;> simp [backwardRail] at h ⊢

lemma forwardRail_B_inj {r r' : Fin 2} (h : forwardRail .B r = forwardRail .B r') :
    r = r' := by
  fin_cases r <;> fin_cases r' <;> simp [forwardRail] at h ⊢

lemma backwardRail_B_inj {r r' : Fin 2} (h : backwardRail .B r = backwardRail .B r') :
    r = r' := by
  fin_cases r <;> fin_cases r' <;> simp [backwardRail] at h ⊢

lemma backward_eq_forward_T {r r' : Fin 2} (h : backwardRail .T r = forwardRail .T r') :
    r = 1 ∧ r' = 1 := by
  revert r r'
  decide +kernel

lemma backward_eq_forward_B {r r' : Fin 2} (h : backwardRail .B r = forwardRail .B r') :
    r = 0 ∧ r' = 0 := by
  revert r r'
  decide +kernel

/-- Columns of the alternating word are `T` or `B`. -/
lemma alternatingWord_T_or_B (n : Nat) (i : Fin (2 * n)) :
    alternatingWord n i = .T ∨ alternatingWord n i = .B := by
  dsimp [alternatingWord]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma alternatingWord_even {n : Nat} {i : Fin (2 * n)} (h : i.val % 2 = 0) :
    alternatingWord n i = .T := by
  dsimp [alternatingWord]
  rw [ite_eq_left h]

lemma alternatingWord_odd {n : Nat} {i : Fin (2 * n)} (h : i.val % 2 ≠ 0) :
    alternatingWord n i = .B := by
  dsimp [alternatingWord]
  rw [ite_eq_right h]

lemma finNextOf_val_parity {n : Nat} [NeZero (2 * n)] (i : Fin (2 * n)) :
    (finNextOf (2 * n) i).val % 2 = (i.val + 1) % 2 := by
  dsimp [finNextOf]
  rw [Nat.mod_mod_of_dvd _ (by omega : 2 ∣ 2 * n)]

def altIsBot {n : Nat} (x : WordVertex (alternatingWord n)) : Prop :=
  HEq x.2 (Sum.inr () : Fin 9 ⊕ Unit)

def altIsTerminal {n : Nat} (x : WordVertex (alternatingWord n)) : Prop :=
  HEq x.2 (Sum.inl (poleTerminal 1) : Fin 9 ⊕ Unit) ∨
    HEq x.2 (Sum.inl (poleTerminal 2) : Fin 9 ⊕ Unit)

/-- The two endpoints of one rail: exactly one is the bottom vertex and the
other is a pole terminal. -/
lemma altRail_pair_shapes {n : Nat} [NeZero (2 * n)] {i : Fin (2 * n)} {r : Fin 2} :
    (altIsBot ⟨i, forwardRail (alternatingWord n i) r⟩ ∧
        altIsTerminal ⟨finNextOf (2 * n) i,
          backwardRail (alternatingWord n (finNextOf (2 * n) i)) r⟩) ∨
    (altIsTerminal ⟨i, forwardRail (alternatingWord n i) r⟩ ∧
        altIsBot ⟨finNextOf (2 * n) i,
          backwardRail (alternatingWord n (finNextOf (2 * n) i)) r⟩) := by
  dsimp only [altIsBot, altIsTerminal]
  by_cases hpar : i.val % 2 = 0
  · have hT : alternatingWord n i = .T := alternatingWord_even hpar
    have hparN : (finNextOf (2 * n) i).val % 2 ≠ 0 := by
      rw [finNextOf_val_parity]; omega
    have hB : alternatingWord n (finNextOf (2 * n) i) = .B := alternatingWord_odd hparN
    rw [hT, hB]
    fin_cases r
    · exact Or.inr ⟨Or.inl (HEq.refl _), HEq.refl _⟩
    · exact Or.inl ⟨HEq.refl _, Or.inl (HEq.refl _)⟩
  · have hB : alternatingWord n i = .B := alternatingWord_odd hpar
    have hparN : (finNextOf (2 * n) i).val % 2 = 0 := by
      rw [finNextOf_val_parity]; omega
    have hT : alternatingWord n (finNextOf (2 * n) i) = .T := alternatingWord_even hparN
    rw [hB, hT]
    fin_cases r
    · exact Or.inl ⟨HEq.refl _, Or.inr (HEq.refl _)⟩
    · exact Or.inr ⟨Or.inr (HEq.refl _), HEq.refl _⟩

lemma altRail_shape [NeZero (2 * n)] {a b : WordVertex (alternatingWord n)}
    (h : wordRailRel (alternatingWord n) a b) :
    (altIsBot a ∧ altIsTerminal b) ∨ (altIsTerminal a ∧ altIsBot b) := by
  obtain ⟨i, r, hcase⟩ := h
  rcases hcase with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · rw [ha, hb]
    exact altRail_pair_shapes
  · rw [ha, hb]
    rcases altRail_pair_shapes (i := i) (r := r) with H | H
    · exact Or.inr ⟨H.2, H.1⟩
    · exact Or.inl ⟨H.2, H.1⟩

lemma altBot_not_terminal {n : Nat} {x : WordVertex (alternatingWord n)}
    (hb : altIsBot x) (ht : altIsTerminal x) : False := by
  rcases ht with ht | ht
  · exact absurd (eq_of_heq (show HEq (Sum.inr () : Fin 9 ⊕ Unit)
        (Sum.inl (poleTerminal 1) : Fin 9 ⊕ Unit) from HEq.trans (HEq.symm hb) ht)) (by simp)
  · exact absurd (eq_of_heq (show HEq (Sum.inr () : Fin 9 ⊕ Unit)
        (Sum.inl (poleTerminal 2) : Fin 9 ⊕ Unit) from HEq.trans (HEq.symm hb) ht)) (by simp)

lemma altRail_not_both_bot [NeZero (2 * n)] {a b : WordVertex (alternatingWord n)}
    (h : wordRailRel (alternatingWord n) a b) : ¬ (altIsBot a ∧ altIsBot b) := by
  rcases altRail_shape h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rintro ⟨hc1, hc2⟩
    exact altBot_not_terminal hc2 h2
  · rintro ⟨hc1, hc2⟩
    exact altBot_not_terminal hc1 h1

lemma altRail_end_shape [NeZero (2 * n)] {a b : WordVertex (alternatingWord n)}
    (h : wordRailRel (alternatingWord n) a b) : altIsBot a ∨ altIsTerminal a := by
  rcases altRail_shape h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h1
  · exact Or.inr h1

/-- Two distinct rail edges meeting at one vertex meet at a bottom vertex. -/
lemma altRail_share [NeZero (2 * n)] {a b c : WordVertex (alternatingWord n)}
    (h1 : wordRailRel (alternatingWord n) a b)
    (h2 : wordRailRel (alternatingWord n) b c) :
    a = c ∨ altIsBot b := by
  obtain ⟨i, r, hc1⟩ := h1
  obtain ⟨j, r', hc2⟩ := h2
  rcases hc1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
    rcases hc2 with ⟨hb2, hc2⟩ | ⟨hb2, hc2⟩
  · -- b = backward end of column finNextOf i = forward end of column j
    have heq : (⟨finNextOf (2 * n) i,
          backwardRail (alternatingWord n (finNextOf (2 * n) i)) r⟩ :
        WordVertex (alternatingWord n)) =
        ⟨j, forwardRail (alternatingWord n j) r'⟩ := hb1.symm.trans hb2
    have hfst : finNextOf (2 * n) i = j := congrArg Sigma.fst heq
    have hsnd : HEq (backwardRail (alternatingWord n (finNextOf (2 * n) i)) r)
        (forwardRail (alternatingWord n j) r') := (Sigma.mk.inj_iff.mp heq).2
    rw [hfst] at hsnd
    have hval : backwardRail (alternatingWord n j) r =
        forwardRail (alternatingWord n j) r' := eq_of_heq hsnd
    by_cases hpar : j.val % 2 = 0
    · have hT : alternatingWord n j = .T := alternatingWord_even hpar
      rw [hT] at hval
      obtain ⟨hr, _⟩ := backward_eq_forward_T hval
      right
      rw [hb1]
      show HEq (backwardRail (alternatingWord n (finNextOf (2 * n) i)) r)
        (Sum.inr () : Fin 9 ⊕ Unit)
      rw [hfst, hT, hr]
      exact HEq.refl _
    · have hB : alternatingWord n j = .B := alternatingWord_odd hpar
      rw [hB] at hval
      obtain ⟨hr, _⟩ := backward_eq_forward_B hval
      right
      rw [hb1]
      show HEq (backwardRail (alternatingWord n (finNextOf (2 * n) i)) r)
        (Sum.inr () : Fin 9 ⊕ Unit)
      rw [hfst, hB, hr]
      exact HEq.refl _
  · -- b = backward end of columns finNextOf i and finNextOf j
    have heq : (⟨finNextOf (2 * n) i,
          backwardRail (alternatingWord n (finNextOf (2 * n) i)) r⟩ :
        WordVertex (alternatingWord n)) =
        ⟨finNextOf (2 * n) j,
          backwardRail (alternatingWord n (finNextOf (2 * n) j)) r'⟩ := hb1.symm.trans hb2
    have hfst : finNextOf (2 * n) i = finNextOf (2 * n) j := congrArg Sigma.fst heq
    have hij : i = j := finNextOf_inj hfst
    rw [hij] at heq
    have hsnd : HEq (backwardRail (alternatingWord n (finNextOf (2 * n) j)) r)
        (backwardRail (alternatingWord n (finNextOf (2 * n) j)) r') :=
      (Sigma.mk.inj_iff.mp heq).2
    have hval : backwardRail (alternatingWord n (finNextOf (2 * n) j)) r =
        backwardRail (alternatingWord n (finNextOf (2 * n) j)) r' := eq_of_heq hsnd
    by_cases hpar : j.val % 2 = 0
    · have hpN : (finNextOf (2 * n) j).val % 2 ≠ 0 := by
        rw [finNextOf_val_parity]; omega
      have hB : alternatingWord n (finNextOf (2 * n) j) = .B := alternatingWord_odd hpN
      rw [hB] at hval
      have hrr : r = r' := backwardRail_B_inj hval
      left
      rw [ha1, hc2, hij, hrr]
    · have hpN : (finNextOf (2 * n) j).val % 2 = 0 := by
        rw [finNextOf_val_parity]; omega
      have hT : alternatingWord n (finNextOf (2 * n) j) = .T := alternatingWord_even hpN
      rw [hT] at hval
      have hrr : r = r' := backwardRail_T_inj hval
      left
      rw [ha1, hc2, hij, hrr]
  · -- b = forward end of columns i and j
    have heq : (⟨i, forwardRail (alternatingWord n i) r⟩ :
        WordVertex (alternatingWord n)) =
        ⟨j, forwardRail (alternatingWord n j) r'⟩ := hb1.symm.trans hb2
    have hfst : i = j := congrArg Sigma.fst heq
    have hsnd : HEq (forwardRail (alternatingWord n i) r)
        (forwardRail (alternatingWord n j) r') := (Sigma.mk.inj_iff.mp heq).2
    rw [hfst] at hsnd
    have hval : forwardRail (alternatingWord n j) r =
        forwardRail (alternatingWord n j) r' := eq_of_heq hsnd
    by_cases hpar : j.val % 2 = 0
    · have hT : alternatingWord n j = .T := alternatingWord_even hpar
      rw [hT] at hval
      have hrr : r = r' := forwardRail_T_inj hval
      left
      rw [ha1, hc2, hfst, hrr]
    · have hB : alternatingWord n j = .B := alternatingWord_odd hpar
      rw [hB] at hval
      have hrr : r = r' := forwardRail_B_inj hval
      left
      rw [ha1, hc2, hfst, hrr]
  · -- b = forward end of column i = backward end of column finNextOf j
    have heq : (⟨i, forwardRail (alternatingWord n i) r⟩ :
        WordVertex (alternatingWord n)) =
        ⟨finNextOf (2 * n) j,
          backwardRail (alternatingWord n (finNextOf (2 * n) j)) r'⟩ := hb1.symm.trans hb2
    have hfst : i = finNextOf (2 * n) j := congrArg Sigma.fst heq
    have hsnd : HEq (forwardRail (alternatingWord n i) r)
        (backwardRail (alternatingWord n (finNextOf (2 * n) j)) r') :=
      (Sigma.mk.inj_iff.mp heq).2
    rw [hfst] at hsnd
    have hval : forwardRail (alternatingWord n (finNextOf (2 * n) j)) r =
        backwardRail (alternatingWord n (finNextOf (2 * n) j)) r' := eq_of_heq hsnd
    by_cases hpar : j.val % 2 = 0
    · have hpN : (finNextOf (2 * n) j).val % 2 ≠ 0 := by
        rw [finNextOf_val_parity]; omega
      have hB : alternatingWord n (finNextOf (2 * n) j) = .B := alternatingWord_odd hpN
      rw [hB] at hval
      obtain ⟨_, hr⟩ := backward_eq_forward_B hval.symm
      right
      rw [hb1]
      show HEq (forwardRail (alternatingWord n i) r) (Sum.inr () : Fin 9 ⊕ Unit)
      rw [hfst, hB, hr]
      exact HEq.refl _
    · have hpN : (finNextOf (2 * n) j).val % 2 = 0 := by
        rw [finNextOf_val_parity]; omega
      have hT : alternatingWord n (finNextOf (2 * n) j) = .T := alternatingWord_even hpN
      rw [hT] at hval
      obtain ⟨_, hr⟩ := backward_eq_forward_T hval.symm
      right
      rw [hb1]
      show HEq (forwardRail (alternatingWord n i) r) (Sum.inr () : Fin 9 ⊕ Unit)
      rw [hfst, hT, hr]
      exact HEq.refl _

/-- No internal edge of the alternating word joins two rail-endpoint
vertices of one column. -/
lemma altNoInternal_of_shapes {n : Nat} (hn : 0 < n)
    {x y : WordVertex (alternatingWord n)}
    (hcol : x.1 = y.1) (hadj : (alternatingWordGraph n hn).Adj x y)
    (hx : altIsBot x ∨ altIsTerminal x) (hy : altIsBot y ∨ altIsTerminal y) :
    False := by
  let : NeZero (2 * n) := ⟨by omega⟩
  have h2 : 2 ≤ 2 * n := by omega
  have hint : wordColumnInternalRel (alternatingWord n) x y :=
    circularWordGraph_adj_internal_of_same_col h2 hcol hadj
  obtain ⟨i, u, w, hrel, hxu, hyw⟩ := hint
  rw [hxu] at hx
  rw [hyw] at hy
  have hx' : HEq u (Sum.inr () : Fin 9 ⊕ Unit) ∨
      HEq u (Sum.inl (poleTerminal 1) : Fin 9 ⊕ Unit) ∨
      HEq u (Sum.inl (poleTerminal 2) : Fin 9 ⊕ Unit) := by
    rcases hx with h | h
    · exact Or.inl h
    · rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hy' : HEq w (Sum.inr () : Fin 9 ⊕ Unit) ∨
      HEq w (Sum.inl (poleTerminal 1) : Fin 9 ⊕ Unit) ∨
      HEq w (Sum.inl (poleTerminal 2) : Fin 9 ⊕ Unit) := by
    rcases hy with h | h
    · exact Or.inl h
    · rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  clear hx hy hxu hyw
  have hkind : alternatingWord n i = .T ∨ alternatingWord n i = .B :=
    alternatingWord_T_or_B n i
  revert hy'
  revert hx'
  revert hrel
  revert w
  revert u
  rcases hkind with hkT | hkB
  · rw [hkT]
    intro u w hrel hx' hy'
    rcases hx' with hu | hu | hu <;> rcases hy' with hv | hv | hv <;>
      (have hue : u = _ := eq_of_heq hu; rw [hue] at hrel;
        have hve : w = _ := eq_of_heq hv; rw [hve] at hrel;
        exact absurd hrel (by decide +kernel))
  · rw [hkB]
    intro u w hrel hx' hy'
    rcases hx' with hu | hu | hu <;> rcases hy' with hv | hv | hv <;>
      (have hue : u = _ := eq_of_heq hu; rw [hue] at hrel;
        have hve : w = _ := eq_of_heq hv; rw [hve] at hrel;
        exact absurd hrel (by decide +kernel))

/-- Two distinct pole terminals have no common internal neighbor (any pair
of column kinds). -/
lemma altNoTwoTerminalInternal_TT {u1 u2 : ColumnVertex .T} {t1 t2 : Fin 9}
    (ht1 : t1 = poleTerminal 1 ∨ t1 = poleTerminal 2)
    (ht2 : t2 = poleTerminal 1 ∨ t2 = poleTerminal 2) (htne : t1 ≠ t2)
    (h1 : columnInternalRelRaw .T u1 (Sum.inl t1))
    (h2 : columnInternalRelRaw .T u2 (Sum.inl t2)) (hue : u1 = u2) : False := by
  rw [← hue] at h2
  revert hue h2 h1 htne ht2 ht1 t2 t1 u2 u1
  decide +kernel

lemma altNoTwoTerminalInternal_TB {u1 : ColumnVertex .T} {u2 : ColumnVertex .B}
    {t1 t2 : Fin 9}
    (ht1 : t1 = poleTerminal 1 ∨ t1 = poleTerminal 2)
    (ht2 : t2 = poleTerminal 1 ∨ t2 = poleTerminal 2) (htne : t1 ≠ t2)
    (h1 : columnInternalRelRaw .T u1 (Sum.inl t1))
    (h2 : columnInternalRelRaw .B u2 (Sum.inl t2)) (hue : u1 = u2) : False := by
  rw [← hue] at h2
  revert hue h2 h1 htne ht2 ht1 t2 t1 u2 u1
  decide +kernel

lemma altNoTwoTerminalInternal_BT {u1 : ColumnVertex .B} {u2 : ColumnVertex .T}
    {t1 t2 : Fin 9}
    (ht1 : t1 = poleTerminal 1 ∨ t1 = poleTerminal 2)
    (ht2 : t2 = poleTerminal 1 ∨ t2 = poleTerminal 2) (htne : t1 ≠ t2)
    (h1 : columnInternalRelRaw .B u1 (Sum.inl t1))
    (h2 : columnInternalRelRaw .T u2 (Sum.inl t2)) (hue : u1 = u2) : False := by
  rw [← hue] at h2
  revert hue h2 h1 htne ht2 ht1 t2 t1 u2 u1
  decide +kernel

lemma altNoTwoTerminalInternal_BB {u1 u2 : ColumnVertex .B} {t1 t2 : Fin 9}
    (ht1 : t1 = poleTerminal 1 ∨ t1 = poleTerminal 2)
    (ht2 : t2 = poleTerminal 1 ∨ t2 = poleTerminal 2) (htne : t1 ≠ t2)
    (h1 : columnInternalRelRaw .B u1 (Sum.inl t1))
    (h2 : columnInternalRelRaw .B u2 (Sum.inl t2)) (hue : u1 = u2) : False := by
  rw [← hue] at h2
  revert hue h2 h1 htne ht2 ht1 t2 t1 u2 u1
  decide +kernel

/-- No vertex of one column is internally adjacent to two distinct pole
terminal vertices of that column. -/
lemma altNoCommonNeighbor_of_terminals {n : Nat} (hn : 0 < n)
    {x y w : WordVertex (alternatingWord n)}
    (hxy : x.1 = y.1) (hwx : w.1 = x.1)
    (hx : altIsTerminal x) (hy : altIsTerminal y) (hne : x ≠ y)
    (hadjx : (alternatingWordGraph n hn).Adj w x)
    (hadjy : (alternatingWordGraph n hn).Adj w y) :
    False := by
  let : NeZero (2 * n) := ⟨by omega⟩
  have h2 : 2 ≤ 2 * n := by omega
  have hint1 : wordColumnInternalRel (alternatingWord n) w x :=
    circularWordGraph_adj_internal_of_same_col h2 hwx hadjx
  have hint2 : wordColumnInternalRel (alternatingWord n) w y :=
    circularWordGraph_adj_internal_of_same_col h2 (hwx.trans hxy) hadjy
  obtain ⟨i1, u1, a1, hrel1, hwu1, hxa1⟩ := hint1
  obtain ⟨i2, u2, a2, hrel2, hwu2, hya2⟩ := hint2
  rw [hxa1] at hx
  rw [hya2] at hy
  have hx' : HEq a1 (Sum.inl (poleTerminal 1) : Fin 9 ⊕ Unit) ∨
      HEq a1 (Sum.inl (poleTerminal 2) : Fin 9 ⊕ Unit) := by
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hy' : HEq a2 (Sum.inl (poleTerminal 1) : Fin 9 ⊕ Unit) ∨
      HEq a2 (Sum.inl (poleTerminal 2) : Fin 9 ⊕ Unit) := by
    rcases hy with h | h
    · exact Or.inl h
    · exact Or.inr h
  clear hx hy
  have hwEq : (⟨i1, u1⟩ : WordVertex (alternatingWord n)) = ⟨i2, u2⟩ :=
    hwu1.symm.trans hwu2
  have hi12 : i1 = i2 := congrArg Sigma.fst hwEq
  have huu : HEq u1 u2 := (Sigma.mk.inj_iff.mp hwEq).2
  have hx1 : x.1 = i1 := by rw [hxa1]
  have hy1 : y.1 = i2 := by rw [hya2]
  have hxa12 : HEq x.2 a1 := by rw [hxa1]
  have hya12 : HEq y.2 a2 := by rw [hya2]
  clear hwEq hwu1 hwu2 hxa1 hya2
  have hkind1 : alternatingWord n i1 = .T ∨ alternatingWord n i1 = .B :=
    alternatingWord_T_or_B n i1
  have hkind2 : alternatingWord n i2 = .T ∨ alternatingWord n i2 = .B :=
    alternatingWord_T_or_B n i2
  revert hy'
  revert hrel2
  revert hya12
  revert a2
  revert hx'
  revert hrel1
  revert hxa12
  revert a1
  revert huu
  revert u2
  revert u1
  rcases hkind1 with hkT1 | hkB1
  · rcases hkind2 with hkT2 | hkB2
    · rw [hkT1, hkT2]
      intro u1 u2 huu a1 hxa12 hrel1 hx' a2 hya12 hrel2 hy'
      rcases hx' with hxa | hxa
      · rcases hy' with hya | hya
        · exfalso
          apply hne
          have haa : a1 = a2 := (eq_of_heq hxa).trans (eq_of_heq hya).symm
          refine Sigma.ext (hx1.trans (hi12.trans hy1.symm)) ?_
          rw [haa] at hxa12
          exact hxa12.trans hya12.symm
        · exfalso
          have hue : u1 = u2 := eq_of_heq huu
          have e1 : a1 = Sum.inl (poleTerminal 1) := eq_of_heq hxa
          have e2 : a2 = Sum.inl (poleTerminal 2) := eq_of_heq hya
          rw [e1] at hrel1
          rw [e2] at hrel2
          clear huu
          rw [← hue] at hrel2
          subst hue
          revert u1
          decide +kernel
      · rcases hy' with hya | hya
        · exfalso
          have hue : u1 = u2 := eq_of_heq huu
          have e1 : a1 = Sum.inl (poleTerminal 2) := eq_of_heq hxa
          have e2 : a2 = Sum.inl (poleTerminal 1) := eq_of_heq hya
          rw [e1] at hrel1
          rw [e2] at hrel2
          clear huu
          rw [← hue] at hrel2
          subst hue
          revert u1
          decide +kernel
        · exfalso
          apply hne
          have haa : a1 = a2 := (eq_of_heq hxa).trans (eq_of_heq hya).symm
          refine Sigma.ext (hx1.trans (hi12.trans hy1.symm)) ?_
          rw [haa] at hxa12
          exact hxa12.trans hya12.symm
    · rw [hkT1, hkB2]
      intro u1 u2 huu a1 hxa12 hrel1 hx' a2 hya12 hrel2 hy'
      rcases hx' with hxa | hxa
      · rcases hy' with hya | hya
        · exfalso
          apply hne
          have haa : a1 = a2 := (eq_of_heq hxa).trans (eq_of_heq hya).symm
          refine Sigma.ext (hx1.trans (hi12.trans hy1.symm)) ?_
          rw [haa] at hxa12
          exact hxa12.trans hya12.symm
        · exfalso
          have hue : u1 = u2 := eq_of_heq huu
          have e1 : a1 = Sum.inl (poleTerminal 1) := eq_of_heq hxa
          have e2 : a2 = Sum.inl (poleTerminal 2) := eq_of_heq hya
          rw [e1] at hrel1
          rw [e2] at hrel2
          clear huu
          rw [← hue] at hrel2
          subst hue
          revert u1
          decide +kernel
      · rcases hy' with hya | hya
        · exfalso
          have hue : u1 = u2 := eq_of_heq huu
          have e1 : a1 = Sum.inl (poleTerminal 2) := eq_of_heq hxa
          have e2 : a2 = Sum.inl (poleTerminal 1) := eq_of_heq hya
          rw [e1] at hrel1
          rw [e2] at hrel2
          clear huu
          rw [← hue] at hrel2
          subst hue
          revert u1
          decide +kernel
        · exfalso
          apply hne
          have haa : a1 = a2 := (eq_of_heq hxa).trans (eq_of_heq hya).symm
          refine Sigma.ext (hx1.trans (hi12.trans hy1.symm)) ?_
          rw [haa] at hxa12
          exact hxa12.trans hya12.symm
  · rcases hkind2 with hkT2 | hkB2
    · rw [hkB1, hkT2]
      intro u1 u2 huu a1 hxa12 hrel1 hx' a2 hya12 hrel2 hy'
      rcases hx' with hxa | hxa
      · rcases hy' with hya | hya
        · exfalso
          apply hne
          have haa : a1 = a2 := (eq_of_heq hxa).trans (eq_of_heq hya).symm
          refine Sigma.ext (hx1.trans (hi12.trans hy1.symm)) ?_
          rw [haa] at hxa12
          exact hxa12.trans hya12.symm
        · exfalso
          have hue : u1 = u2 := eq_of_heq huu
          have e1 : a1 = Sum.inl (poleTerminal 1) := eq_of_heq hxa
          have e2 : a2 = Sum.inl (poleTerminal 2) := eq_of_heq hya
          rw [e1] at hrel1
          rw [e2] at hrel2
          clear huu
          rw [← hue] at hrel2
          subst hue
          revert u1
          decide +kernel
      · rcases hy' with hya | hya
        · exfalso
          have hue : u1 = u2 := eq_of_heq huu
          have e1 : a1 = Sum.inl (poleTerminal 2) := eq_of_heq hxa
          have e2 : a2 = Sum.inl (poleTerminal 1) := eq_of_heq hya
          rw [e1] at hrel1
          rw [e2] at hrel2
          clear huu
          rw [← hue] at hrel2
          subst hue
          revert u1
          decide +kernel
        · exfalso
          apply hne
          have haa : a1 = a2 := (eq_of_heq hxa).trans (eq_of_heq hya).symm
          refine Sigma.ext (hx1.trans (hi12.trans hy1.symm)) ?_
          rw [haa] at hxa12
          exact hxa12.trans hya12.symm
    · rw [hkB1, hkB2]
      intro u1 u2 huu a1 hxa12 hrel1 hx' a2 hya12 hrel2 hy'
      rcases hx' with hxa | hxa
      · rcases hy' with hya | hya
        · exfalso
          apply hne
          have haa : a1 = a2 := (eq_of_heq hxa).trans (eq_of_heq hya).symm
          refine Sigma.ext (hx1.trans (hi12.trans hy1.symm)) ?_
          rw [haa] at hxa12
          exact hxa12.trans hya12.symm
        · exfalso
          have hue : u1 = u2 := eq_of_heq huu
          have e1 : a1 = Sum.inl (poleTerminal 1) := eq_of_heq hxa
          have e2 : a2 = Sum.inl (poleTerminal 2) := eq_of_heq hya
          rw [e1] at hrel1
          rw [e2] at hrel2
          clear huu
          rw [← hue] at hrel2
          subst hue
          revert u1
          decide +kernel
      · rcases hy' with hya | hya
        · exfalso
          have hue : u1 = u2 := eq_of_heq huu
          have e1 : a1 = Sum.inl (poleTerminal 2) := eq_of_heq hxa
          have e2 : a2 = Sum.inl (poleTerminal 1) := eq_of_heq hya
          rw [e1] at hrel1
          rw [e2] at hrel2
          clear huu
          rw [← hue] at hrel2
          subst hue
          revert u1
          decide +kernel
        · exfalso
          apply hne
          have haa : a1 = a2 := (eq_of_heq hxa).trans (eq_of_heq hya).symm
          refine Sigma.ext (hx1.trans (hi12.trans hy1.symm)) ?_
          rw [haa] at hxa12
          exact hxa12.trans hya12.symm

/-- One-column cycles contribute at most one visited block. -/
lemma altOneColumnCard {n : Nat} (hn : 0 < n) (v : WordVertex (alternatingWord n))
    (p : (alternatingWordGraph n hn).Walk v v)
    (hcol : ∀ w ∈ p.support, w.1 = v.1) :
    (walkVisitedBlocks (fun z : WordVertex (alternatingWord n) => z.1) p).card ≤ 1 := by
  have hsub : walkVisitedBlocks (fun z : WordVertex (alternatingWord n) => z.1) p ⊆ {v.1} := by
    intro j hj
    simp only [walkVisitedBlocks, Finset.mem_image] at hj
    obtain ⟨w, hw, rfl⟩ := hj
    simp only [Finset.mem_singleton]
    exact hcol w (List.mem_toFinset.mp hw)
  have := Finset.card_le_card hsub
  simpa using this

/-- Length-three cycles of the alternating word visiting at least two columns
do not exist. -/
theorem altCycle3_not_twoColumns {n : Nat} (hn : 0 < n)
    (v : WordVertex (alternatingWord n))
    (p : (alternatingWordGraph n hn).Walk v v) (hp : p.IsCycle)
    (hlen3 : p.length = 3)
    (hjunc : 2 ≤ (walkVisitedBlocks
      (fun z : WordVertex (alternatingWord n) => z.1) p).card) : False := by
  let : NeZero (2 * n) := ⟨by omega⟩
  have h2 : 2 ≤ 2 * n := by omega
  obtain ⟨v1, v2, h1, h2, h3, rfl⟩ := matchWalk3 p hlen3
  have hnodup := hp.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hnodup
  have hne12 : v1 ≠ v2 := hnodup.1.1
  have hne1v : v1 ≠ v := hnodup.1.2.1
  have hne2v : v2 ≠ v := hnodup.2.1.1
  have d1 := wordAdj_column_eq_or_rail h1
  have d2 := wordAdj_column_eq_or_rail h2
  have d3 := wordAdj_column_eq_or_rail h3
  have hallcol (heq1 : v.1 = v1.1) (heq2 : v1.1 = v2.1) :
      ∀ w ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
        (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).support, w.1 = v.1 := by
    intro w hw
    have hsup : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).support
        = [v, v1, v2, v] := by simp [Walk.support_cons, Walk.support_nil]
    rw [hsup] at hw
    simp only [List.mem_cons, List.not_mem_nil] at hw
    rcases hw with rfl | rfl | rfl | rfl | h5
    · rfl
    · exact heq1.symm
    · exact (heq2.symm).trans (heq1.symm)
    · rfl
    · exact h5.elim
  have hcontra (hA : v.1 = v1.1) (hB : v2.1 = v.1) : False := by
    have hc := altOneColumnCard hn v _ (hallcol hA (hA.symm.trans hB.symm))
    exact absurd hjunc (by omega)
  rcases d1 with heq1 | hr1 <;> rcases d2 with heq2 | hr2 <;> rcases d3 with heq3 | hr3
  · exact hcontra heq1 (heq2.symm.trans heq1.symm)
  · exact hcontra heq1 (heq2.symm.trans heq1.symm)
  · exact hcontra heq1 heq3
  · -- rail v1--v2, rail v2--v, same column v--v1
    rcases altRail_share hr2 hr3 with hcc | hbot
    · exact absurd hcc hne1v
    · have hnv1 : ¬ altIsBot v1 := fun hb => altRail_not_both_bot hr2 ⟨hb, hbot⟩
      have htv1 : altIsTerminal v1 := (altRail_end_shape hr2).resolve_left hnv1
      have hnv : ¬ altIsBot v := fun hb => altRail_not_both_bot hr3 ⟨hbot, hb⟩
      have htv : altIsTerminal v :=
        (altRail_end_shape (wordRailRel_symm _ _ _ hr3)).resolve_left hnv
      exact altNoInternal_of_shapes hn heq1 h1 (Or.inr htv) (Or.inr htv1)
  · exact hcontra (heq3.symm.trans heq2.symm) heq3
  · -- rail v--v1, same column v1--v2, rail v2--v
    rcases altRail_share hr3 hr1 with hcc | hbot
    · exact absurd hcc.symm hne12
    · have hnv1 : ¬ altIsBot v1 := fun hb => altRail_not_both_bot hr1 ⟨hbot, hb⟩
      have htv1 : altIsTerminal v1 :=
        (altRail_end_shape (wordRailRel_symm _ _ _ hr1)).resolve_left hnv1
      have hnv2 : ¬ altIsBot v2 := fun hb => altRail_not_both_bot hr3 ⟨hb, hbot⟩
      have htv2 : altIsTerminal v2 := (altRail_end_shape hr3).resolve_left hnv2
      exact altNoInternal_of_shapes hn heq2 h2 (Or.inr htv1) (Or.inr htv2)
  · -- rail v--v1, rail v1--v2, same column v2--v
    rcases altRail_share hr1 hr2 with hcc | hbot
    · exact absurd hcc hne2v.symm
    · have hnv : ¬ altIsBot v := fun hb => altRail_not_both_bot hr1 ⟨hb, hbot⟩
      have htv : altIsTerminal v := (altRail_end_shape hr1).resolve_left hnv
      have hnv2 : ¬ altIsBot v2 := fun hb => altRail_not_both_bot hr2 ⟨hbot, hb⟩
      have htv2 : altIsTerminal v2 :=
        (altRail_end_shape (wordRailRel_symm _ _ _ hr2)).resolve_left hnv2
      exact altNoInternal_of_shapes hn heq3 h3 (Or.inr htv2) (Or.inr htv)
  · -- all three rails
    rcases altRail_share hr1 hr2 with hcc | hbot1
    · exact absurd hcc hne2v.symm
    · rcases altRail_share hr2 hr3 with hcc | hbot2
      · exact absurd hcc hne1v
      · rcases altRail_share hr3 hr1 with hcc | hbotV
        · exact absurd hcc hne12.symm
        · exact altRail_not_both_bot hr1 ⟨hbotV, hbot1⟩

/-- Length-four cycles of the alternating word visiting at least two columns
do not exist. -/
theorem altCycle4_not_twoColumns {n : Nat} (hn : 0 < n)
    (v : WordVertex (alternatingWord n))
    (p : (alternatingWordGraph n hn).Walk v v) (hp : p.IsCycle)
    (hlen4 : p.length = 4)
    (hjunc : 2 <=
      (walkVisitedBlocks (fun z : WordVertex (alternatingWord n) => z.1) p).card) : False := by
  let : NeZero (2 * n) := ⟨by omega⟩
  have hn2 : 2 ≤ 2 * n := by omega
  obtain ⟨v1, v2, v3, h1, h2, h3, h4, rfl⟩ := matchWalk4 p hlen4
  have hnodup := hp.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hnodup
  have hne12 : v1 ≠ v2 := hnodup.1.1
  have hne13 : v1 ≠ v3 := hnodup.1.2.1
  have hne1v : v1 ≠ v := hnodup.1.2.2.1
  have hne23 : v2 ≠ v3 := hnodup.2.1.1
  have hne2v : v2 ≠ v := hnodup.2.1.2.1
  have hne3v : v3 ≠ v := hnodup.2.2.1.1
  have d1 := wordAdj_column_eq_or_rail h1
  have d2 := wordAdj_column_eq_or_rail h2
  have d3 := wordAdj_column_eq_or_rail h3
  have d4 := wordAdj_column_eq_or_rail h4
  have hallcol (hA : v.1 = v1.1) (hB : v1.1 = v2.1) (hC : v2.1 = v3.1) :
      ∀ w ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3
        (Walk.cons h4 Walk.nil)))).support, w.1 = v.1 := by
    intro w hw
    have hsup : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3
        (Walk.cons h4 Walk.nil)))).support = [v, v1, v2, v3, v] := by
      simp [Walk.support_cons, Walk.support_nil]
    rw [hsup] at hw
    simp only [List.mem_cons, List.not_mem_nil] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | h6
    · rfl
    · exact hA.symm
    · exact (hB.symm).trans (hA.symm)
    · exact (hC.symm).trans ((hB.symm).trans (hA.symm))
    · rfl
    · exact h6.elim
  have hcontra (hA : v.1 = v1.1) (hB : v1.1 = v2.1) (hC : v2.1 = v3.1) : False := by
    have hc := altOneColumnCard hn v _ (hallcol hA hB hC)
    exact absurd hjunc (by omega)
  rcases d1 with heq1 | hr1 <;> rcases d2 with heq2 | hr2 <;>
    rcases d3 with heq3 | hr3 <;> rcases d4 with heq4 | hr4
  · -- 1. same, same, same, same
    exact hcontra heq1 heq2 heq3
  · -- 2. same, same, same, rail4
    have hcol : v3.1 = v.1 := heq3.symm.trans (heq2.symm.trans heq1.symm)
    exact (wordRailRel_columns_ne hn2 hr4) hcol
  · -- 3. same, same, rail3, same
    have hcol : v2.1 = v3.1 := (heq2.symm.trans heq1.symm).trans heq4.symm
    exact (wordRailRel_columns_ne hn2 hr3) hcol
  · -- 4. same, same, rail3, rail4
    rcases altRail_share hr3 hr4 with hcc | hbot3
    · exact absurd hcc hne2v
    · have hnv : ¬ altIsBot v := fun hb => altRail_not_both_bot hr4 ⟨hbot3, hb⟩
      have htv : altIsTerminal v :=
        (altRail_end_shape (wordRailRel_symm _ _ _ hr4)).resolve_left hnv
      have hnv2 : ¬ altIsBot v2 := fun hb => altRail_not_both_bot hr3 ⟨hb, hbot3⟩
      have htv2 : altIsTerminal v2 :=
        (altRail_end_shape hr3).resolve_left hnv2
      exact altNoCommonNeighbor_of_terminals hn (heq1.trans heq2) heq1.symm
        htv htv2 hne2v.symm h1.symm h2
  · -- 5. same, rail2, same, same
    have hcol : v1.1 = v2.1 := heq1.symm.trans (heq4.symm.trans heq3.symm)
    exact (wordRailRel_columns_ne hn2 hr2) hcol
  · -- 6. same, rail2, same, rail4
    have htv1 : altIsBot v1 ∨ altIsTerminal v1 := altRail_end_shape hr2
    have htv : altIsBot v ∨ altIsTerminal v :=
      altRail_end_shape (wordRailRel_symm _ _ _ hr4)
    exact altNoInternal_of_shapes hn heq1.symm h1.symm htv1 htv
  · -- 7. same, rail2, rail3, same
    rcases altRail_share hr2 hr3 with hcc | hbot2
    · exact absurd hcc hne13
    · have hnv1 : ¬ altIsBot v1 := fun hb => altRail_not_both_bot hr2 ⟨hb, hbot2⟩
      have htv1 : altIsTerminal v1 :=
        (altRail_end_shape hr2).resolve_left hnv1
      have hnv3 : ¬ altIsBot v3 := fun hb => altRail_not_both_bot hr3 ⟨hbot2, hb⟩
      have htv3 : altIsTerminal v3 :=
        (altRail_end_shape (wordRailRel_symm _ _ _ hr3)).resolve_left hnv3
      exact altNoCommonNeighbor_of_terminals hn (heq1.symm.trans heq4.symm) heq1
        htv1 htv3 hne13 h1 h4.symm
  · -- 8. same, rail2, rail3, rail4
    rcases altRail_share hr2 hr3 with hcc | hbot2
    · exact absurd hcc hne13
    · rcases altRail_share hr3 hr4 with hcc | hbot3
      · exact absurd hcc hne2v
      · exact altRail_not_both_bot hr3 ⟨hbot2, hbot3⟩
  · -- 9. rail1, same, same, same
    have hcol : v.1 = v1.1 := heq4.symm.trans (heq3.symm.trans heq2.symm)
    exact (wordRailRel_columns_ne hn2 hr1) hcol
  · -- 10. rail1, same, same, rail4
    rcases altRail_share hr4 hr1 with hcc | hbotV
    · exact absurd hcc hne13.symm
    · have hnv3 : ¬ altIsBot v3 := fun hb => altRail_not_both_bot hr4 ⟨hb, hbotV⟩
      have htv3 : altIsTerminal v3 :=
        (altRail_end_shape hr4).resolve_left hnv3
      have hnv1 : ¬ altIsBot v1 := fun hb => altRail_not_both_bot hr1 ⟨hbotV, hb⟩
      have htv1 : altIsTerminal v1 :=
        (altRail_end_shape (wordRailRel_symm _ _ _ hr1)).resolve_left hnv1
      exact altNoCommonNeighbor_of_terminals hn (heq2.trans heq3) heq2.symm
        htv1 htv3 hne13 h2.symm h3
  · -- 11. rail1, same, rail3, same
    have htv1 : altIsBot v1 ∨ altIsTerminal v1 :=
      altRail_end_shape (wordRailRel_symm _ _ _ hr1)
    have htv2 : altIsBot v2 ∨ altIsTerminal v2 :=
      altRail_end_shape hr3
    exact altNoInternal_of_shapes hn heq2 h2 htv1 htv2
  · -- 12. rail1, same, rail3, rail4
    rcases altRail_share hr3 hr4 with hcc | hbot3
    · exact absurd hcc hne2v
    · rcases altRail_share hr4 hr1 with hcc | hbotV
      · exact absurd hcc hne13.symm
      · exact altRail_not_both_bot hr4 ⟨hbot3, hbotV⟩
  · -- 13. rail1, rail2, same, same
    rcases altRail_share hr1 hr2 with hcc | hbot1
    · exact absurd hcc hne2v.symm
    · have hnv : ¬ altIsBot v := fun hb => altRail_not_both_bot hr1 ⟨hb, hbot1⟩
      have htv : altIsTerminal v :=
        (altRail_end_shape hr1).resolve_left hnv
      have hnv2 : ¬ altIsBot v2 := fun hb => altRail_not_both_bot hr2 ⟨hbot1, hb⟩
      have htv2 : altIsTerminal v2 :=
        (altRail_end_shape (wordRailRel_symm _ _ _ hr2)).resolve_left hnv2
      exact altNoCommonNeighbor_of_terminals hn (heq4.symm.trans heq3.symm) heq4
        htv htv2 hne2v.symm h4 h3.symm
  · -- 14. rail1, rail2, same, rail4
    rcases altRail_share hr1 hr2 with hcc | hbot1
    · exact absurd hcc hne2v.symm
    · rcases altRail_share hr4 hr1 with hcc | hbotV
      · exact absurd hcc hne13.symm
      · exact altRail_not_both_bot hr1 ⟨hbotV, hbot1⟩
  · -- 15. rail1, rail2, rail3, same
    rcases altRail_share hr1 hr2 with hcc | hbot1
    · exact absurd hcc hne2v.symm
    · rcases altRail_share hr2 hr3 with hcc | hbot2
      · exact absurd hcc hne13
      · exact altRail_not_both_bot hr2 ⟨hbot1, hbot2⟩
  · -- 16. rail1, rail2, rail3, rail4
    rcases altRail_share hr1 hr2 with hcc | hbot1
    · exact absurd hcc hne2v.symm
    · rcases altRail_share hr2 hr3 with hcc | hbot2
      · exact absurd hcc hne13
      · exact altRail_not_both_bot hr2 ⟨hbot1, hbot2⟩

/-- Junction part of the alternating-word girth proof: after immediate
repeated columns are cancelled, a cycle using a rail has either at least two
terminal-to-terminal pole segments or projects to a base ladder cycle.
Terminal distance three excludes total length below five. -/
theorem alternatingWordCycle_length_junction
    (n : Nat) (hn : 0 < n)
    (v : WordVertex (alternatingWord n))
    (p : (alternatingWordGraph n hn).Walk v v) (hp : p.IsCycle)
    (hjunction : 2 <=
      (walkVisitedBlocks (fun z : WordVertex (alternatingWord n) => z.1) p).card) :
    5 <= p.length := by
  by_contra hlt
  push Not at hlt
  have h3 := hp.three_le_length
  interval_cases h : p.length
  · exact altCycle3_not_twoColumns hn v p hp h hjunction
  · exact altCycle4_not_twoColumns hn v p hp h hjunction

theorem alternatingWordGraph_girth_lower (n : Nat) (hn : 0 < n) :
    5 ≤ (alternatingWordGraph n hn).girth := by
  apply girth_lower_of_cycle_lengths 5
  · intro hacyclic
    let : NeZero (2 * n) := ⟨by omega⟩
    let i : Fin (2 * n) := ⟨0, by omega⟩
    have hi : alternatingWord n i ≠ .R := by simp [alternatingWord, i]
    exact hacyclic (poleColumnCycle5 (alternatingWord n) i hi)
      (poleColumnCycle5_isCycle (alternatingWord n) i hi)
  · intro v p hp
    apply cycle_length_lower_of_visitedBlocks
      (fun z : WordVertex (alternatingWord n) => z.1) p 5
    · exact alternatingWordCycle_length_local n hn v p hp
    · exact alternatingWordCycle_length_junction n hn v p hp

theorem alternatingWordGraph_girth (n : Nat) (hn : 0 < n) :
    (alternatingWordGraph n hn).girth = 5 :=
  Nat.le_antisymm (alternatingWordGraph_girth_le_five n hn)
    (alternatingWordGraph_girth_lower n hn)


end SnarkBounds
