module

public import SnarkBounds.DefectRatio.CC6BlockTransfer
public import SnarkBounds.DefectRatio.CC6LongGirth

@[expose] public section

/-!
# Block isomorphisms, connectivity and girth of `cc6WordGraph` (`sec:cc6`, tasks G3-G5)

For a nonempty word `W`, the circular graph `cc6WordGraph W` has blocks
`(cc6SmallCutComposition W).blockGraph i`, each isomorphic to a pole
`cc6PoleGraph (W (cc6ToWord i))`. For `2 <= k` the block index of a vertex
`x` is `x.1 : Fin k`, and the junction edges are `cc6GJ W i l`.
-/

namespace SnarkBounds.DefectRatio

open SimpleGraph

variable {k : Nat}

/-! ## Index helpers -/

theorem cc6ToWord_toBlock [NeZero k] (j : Fin k) : cc6ToWord (cc6ToBlock j) = j := by
  apply Fin.ext
  simp [cc6ToWord, cc6ToBlock]

theorem cc6ToWord_succ [NeZero k] (i : Fin ((k - 1) + 1)) :
    cc6ToWord (i + 1) = cc6ToWord i + 1 := by
  apply Fin.ext
  simp [cc6ToWord, Fin.val_add]
  congr 1
  exact Nat.sub_add_cancel (NeZero.pos k)

theorem fin_succ_ne [NeZero k] (hk : 2 ≤ k) (i : Fin k) : i + 1 ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  have h1 : (1 : Fin k).val = 1 := Nat.mod_eq_of_lt (show 1 < k by omega)
  rw [Fin.val_add, h1] at hv
  rcases Nat.lt_or_ge (i.val + 1) k with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have heq : i.val + 1 = k := by omega
    rw [heq, Nat.mod_self] at hv
    omega

/-! ## Pole and fibre facts -/

theorem cc6Left_inj (L : CC6Letter) : Function.Injective (cc6Left L) := by
  intro a b h
  cases L <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

theorem cc6Right_inj (L : CC6Letter) : Function.Injective (cc6Right L) := by
  intro a b h
  cases L <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

theorem cc6Left_ne_cc6Right (L : CC6Letter) (a b : Fin 3) :
    cc6Left L a ≠ cc6Right L b := by
  cases L <;> fin_cases a <;> fin_cases b <;> decide

/-- Junction edge at lane `l` leaving block `i`. -/
def cc6GJ [NeZero k] (W : Fin k → CC6Letter) (i : Fin k) (l : Fin 3) : Sym2 (CC6WordVertex W) :=
  s(⟨i, cc6Right (W i) l⟩, ⟨i + 1, cc6Left (W (i + 1)) l⟩)

/-- The pole coordinate of a vertex lying in the fibre `j`. -/
def cc6Fib (W : Fin k → CC6Letter) {j : Fin k} (x : CC6WordVertex W) (hx : x.1 = j) :
    Fin (cc6PoleSize (W j)) :=
  hx ▸ x.2

theorem cc6_eq_sig_of_fib (W : Fin k → CC6Letter) {j : Fin k} (x : CC6WordVertex W)
    (hx : x.1 = j) : x = ⟨j, cc6Fib W x hx⟩ := by
  rcases x with ⟨a, u⟩
  dsimp only at hx
  subst hx
  rfl

theorem cc6_sig_inj_left (W : Fin k → CC6Letter) (d d' : Fin k) (l l' : Fin 3)
    (h : (⟨d, cc6Left (W d) l⟩ : CC6WordVertex W) = ⟨d', cc6Left (W d') l'⟩) :
    d = d' ∧ l = l' := by
  obtain ⟨rfl, hH⟩ := Sigma.mk.inj_iff.mp h
  exact ⟨rfl, cc6Left_inj _ (eq_of_heq hH)⟩

theorem cc6_sig_inj_right (W : Fin k → CC6Letter) (d d' : Fin k) (l l' : Fin 3)
    (h : (⟨d, cc6Right (W d) l⟩ : CC6WordVertex W) = ⟨d', cc6Right (W d') l'⟩) :
    d = d' ∧ l = l' := by
  obtain ⟨rfl, hH⟩ := Sigma.mk.inj_iff.mp h
  exact ⟨rfl, cc6Right_inj _ (eq_of_heq hH)⟩

theorem cc6_sig_ne_left_right (W : Fin k → CC6Letter) (d c : Fin k) (l l' : Fin 3) :
    (⟨d, cc6Left (W d) l⟩ : CC6WordVertex W) ≠ ⟨c, cc6Right (W c) l'⟩ := by
  intro h
  obtain ⟨hdc, hH⟩ := Sigma.mk.inj_iff.mp h
  subst hdc
  exact cc6Left_ne_cc6Right (W d) l l' (eq_of_heq hH)

/-- Two vertices of the fibres `c` and `d = c` cannot be a right and a left
terminal joined by a pole edge. -/
theorem cc6_RL_absurd (W : Fin k → CC6Letter) (c c' d : Fin k) (hc : c' = c) (hd : d = c)
    (l1 l2 : Fin 3) (u v : Fin (cc6PoleSize (W c)))
    (hu : HEq (cc6Right (W c') l1) u) (hv : HEq (cc6Left (W d) l2) v) :
    ¬ (cc6PoleGraph (W c)).Adj u v := by
  subst hc
  subst hd
  intro h
  have hu' := eq_of_heq hu
  have hv' := eq_of_heq hv
  subst hu'
  subst hv'
  exact cc6CutPoleNotAdjLR (W d) l2 l1 h.symm

/-! ## Junction edges in word coordinates -/

theorem junctionEdge_eq_cc6GJ [NeZero k] (W : Fin k → CC6Letter) (p : Fin ((k - 1) + 1) × Fin 3) :
    (cc6SmallCutComposition W).junctionEdge p = cc6GJ W (cc6ToWord p.1) p.2 := by
  show s((⟨cc6ToWord p.1, cc6Right (W (cc6ToWord p.1)) p.2⟩ : CC6WordVertex W),
    (⟨cc6ToWord (p.1 + 1), cc6Left (W (cc6ToWord (p.1 + 1))) p.2⟩ : CC6WordVertex W)) = _
  rw [cc6ToWord_succ]
  rfl

theorem junction_range_eq_cc6GJ [NeZero k] (W : Fin k → CC6Letter) :
    Set.range (cc6SmallCutComposition W).junctionEdge = {e | ∃ i l, cc6GJ W i l = e} := by
  ext e
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨cc6ToWord p.1, p.2, (junctionEdge_eq_cc6GJ W p).symm⟩
  · rintro ⟨i, l, rfl⟩
    refine ⟨(cc6ToBlock i, l), ?_⟩
    rw [junctionEdge_eq_cc6GJ, cc6ToWord_toBlock]

/-- Edges inside one fibre are the pole edges, for every `k` (the seam edges of
`k = 1` are deleted and are not pole edges). -/
theorem fiber_adj_iff [NeZero k] (W : Fin k → CC6Letter) (j : Fin k) (u v : Fin (cc6PoleSize (W j))) :
    ((cc6WordGraph W).deleteEdges {e | ∃ i l, cc6GJ W i l = e}).Adj ⟨j, u⟩ ⟨j, v⟩ ↔
      (cc6PoleGraph (W j)).Adj u v := by
  rw [SimpleGraph.deleteEdges_adj, cc6WordGraph_adj_iff]
  constructor
  · rintro ⟨hG, hnot⟩
    rcases hG with ⟨_, hadj⟩ | ⟨i, l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hadj
    · exact (hnot ⟨i, l, by rw [cc6GJ, ← h1, ← h2]⟩).elim
    · exact (hnot ⟨i, l, by rw [cc6GJ, ← h1, ← h2, Sym2.eq_swap]⟩).elim
  · intro hadj
    refine ⟨Or.inl ⟨rfl, hadj⟩, ?_⟩
    rintro ⟨i, l, hE⟩
    rw [cc6GJ, Sym2.eq_iff] at hE
    rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨hi, hR⟩ := Sigma.mk.inj_iff.mp h1
      obtain ⟨hi2, hL⟩ := Sigma.mk.inj_iff.mp h2
      exact cc6_RL_absurd W j i (i + 1) hi hi2 l l u v hR hL hadj
    · obtain ⟨hi, hR⟩ := Sigma.mk.inj_iff.mp h1
      obtain ⟨hi2, hL⟩ := Sigma.mk.inj_iff.mp h2
      exact cc6_RL_absurd W j i (i + 1) hi hi2 l l v u hR hL hadj.symm

/-- Adjacent vertices of one fibre, when `2 <= k`, are joined by a pole edge. -/
theorem adj_fiber_core [NeZero k] (W : Fin k → CC6Letter) (hk : 2 ≤ k) (j : Fin k)
    (u v : Fin (cc6PoleSize (W j))) (hxy : (cc6WordGraph W).Adj ⟨j, u⟩ ⟨j, v⟩) :
    (cc6PoleGraph (W j)).Adj u v := by
  rcases (cc6WordGraph_adj_iff W _ _).mp hxy with ⟨_, hadj⟩ | ⟨i, l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact hadj
  · have e1 : j = i := congrArg Sigma.fst h1
    have e2 : j = i + 1 := congrArg Sigma.fst h2
    exact absurd (e2.symm.trans e1) (fin_succ_ne hk i)
  · have e1 : j = i := congrArg Sigma.fst h1
    have e2 : j = i + 1 := congrArg Sigma.fst h2
    exact absurd (e2.symm.trans e1) (fin_succ_ne hk i)

/-- Adjacent vertices of one fibre, when `2 <= k`, are joined by a pole edge. -/
theorem cc6_adj_same_fiber [NeZero k] (W : Fin k → CC6Letter) (hk : 2 ≤ k) {j : Fin k}
    (x y : CC6WordVertex W) (hx : x.1 = j) (hy : y.1 = j)
    (hxy : (cc6WordGraph W).Adj x y) :
    (cc6PoleGraph (W j)).Adj (cc6Fib W x hx) (cc6Fib W y hy) := by
  have hx' := cc6_eq_sig_of_fib W x hx
  have hy' := cc6_eq_sig_of_fib W y hy
  apply adj_fiber_core W hk j
  rw [← hx', ← hy']
  exact hxy

/-! ## G3: block isomorphism -/

/-- Each block of the composition is a copy of the pole of its letter. -/
noncomputable def cc6BlockIso [NeZero k] (W : Fin k → CC6Letter) (i : Fin ((k - 1) + 1)) :
    cc6PoleGraph (W (cc6ToWord i)) ≃g (cc6SmallCutComposition W).blockGraph i where
  toEquiv := (cc6_blockVertexEquiv W i).symm
  map_rel_iff' {u v} := by
    change ((cc6WordGraph W).deleteEdges (Set.range (cc6SmallCutComposition W).junctionEdge)).Adj
      ⟨cc6ToWord i, u⟩ ⟨cc6ToWord i, v⟩ ↔ _
    rw [junction_range_eq_cc6GJ]
    exact fiber_adj_iff W (cc6ToWord i) u v

/-- Copy of the isomorphism transfer used for `cc4` blocks. -/
theorem cc6_isBridgeless_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (hB : G₁.IsBridgeless) : G₂.IsBridgeless := by
  intro ed hed hb
  induction ed using Sym2.ind with
  | h x y =>
    have hadj : G₂.Adj x y := hed
    have hed1 : G₁.Adj (e.symm x) (e.symm y) := (e.symm.map_rel_iff).mpr hadj
    have hnb := hB s(e.symm x, e.symm y) hed1
    rw [SimpleGraph.isBridge_iff, not_not] at hnb
    rw [SimpleGraph.isBridge_iff] at hb
    apply hb
    obtain ⟨w⟩ := hnb
    let f : G₁.deleteEdges {s(e.symm x, e.symm y)} →g G₂.deleteEdges {s(x, y)} :=
      { toFun := e
        map_rel' := by
          intro a b hab
          rw [SimpleGraph.deleteEdges_adj] at hab ⊢
          refine ⟨e.map_rel_iff.mpr hab.1, fun hmem => hab.2 ?_⟩
          rw [Set.mem_singleton_iff] at hmem ⊢
          rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [← h1, ← h2]
          · simp [← h1, ← h2, Sym2.eq_swap] }
    exact ⟨by simpa [f] using w.map f⟩

theorem cc6Pole_isBridgeless (L : CC6Letter) : (cc6PoleGraph L).IsBridgeless := by
  intro e he hb
  exact cc6PoleGraph_hasNoBridge L e ((cc6PoleGraph L).mem_edgeFinset.mpr he) hb

/-- G3, connectivity: every block of the circular composition is connected. -/
theorem cc6_blockGraph_connected [NeZero k] (W : Fin k → CC6Letter) (i : Fin ((k - 1) + 1)) :
    ((cc6SmallCutComposition W).blockGraph i).Connected :=
  (cc6BlockIso W i).connected_iff.mp (cc6PoleGraph_connected _)

/-- G3, bridgelessness: every block of the circular composition is bridgeless. -/
theorem cc6_blockGraph_isBridgeless [NeZero k] (W : Fin k → CC6Letter)
    (i : Fin ((k - 1) + 1)) :
    ((cc6SmallCutComposition W).blockGraph i).IsBridgeless :=
  cc6_isBridgeless_of_iso (cc6BlockIso W i) (cc6Pole_isBridgeless _)

/-! ## G4: block-junction data for `2 <= k` -/

/-- Block-junction data of `cc6WordGraph W` for `2 <= k`: the block of a vertex is
its fibre index, and the junction edges are the `cc6GJ` edges. -/
noncomputable def cc6BlockJunctionData [NeZero k] (W : Fin k → CC6Letter) (hk : 2 ≤ k) :
    SnarkBounds.BlockJunctionData (cc6WordGraph W) (Fin k) where
  blockOf x := x.1
  IsJunction e := ∃ i l, cc6GJ W i l = e
  isJunctionDecidable e := Classical.dec _
  edge_internal_or_junction := by
    intro a b hab
    rcases (cc6WordGraph_adj_iff W a b).mp hab with ⟨h, _⟩ | ⟨i, l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inr h
    · left
      subst h1
      subst h2
      exact ⟨i, l, rfl⟩
    · left
      subst h1
      subst h2
      exact ⟨i, l, Sym2.eq_swap⟩
  junction_changes_block := by
    rintro a b - ⟨i, l, hE⟩
    rw [cc6GJ, Sym2.eq_iff] at hE
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (fin_succ_ne hk i).symm
    · exact fin_succ_ne hk i
  consecutive_junction_returns := by
    rintro a b c - - ⟨i, l, hE⟩ ⟨i', l', hE'⟩
    rw [cc6GJ, Sym2.eq_iff] at hE hE'
    rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hE' with ⟨hb', hc⟩ | ⟨hb', hc⟩
    · exact absurd (hb.trans hb'.symm) (cc6_sig_ne_left_right W (i + 1) i' l l')
    · obtain ⟨h1, rfl⟩ := cc6_sig_inj_left W (i + 1) (i' + 1) l l' (hb.trans hc.symm)
      have hii : i = i' := add_right_cancel h1
      subst hii
      rw [← ha, ← hb']
    · obtain ⟨rfl, rfl⟩ := cc6_sig_inj_right W i i' l l' (ha.trans hb'.symm)
      rw [← hb, ← hc]
    · exact absurd (hc.trans ha.symm) (cc6_sig_ne_left_right W (i' + 1) i l' l)

/-! ## G5: zero-junction cycles -/

/-- A cycle of `cc6WordGraph W` that uses no junction edge lies in one fibre and maps
to a cycle of that pole, so it has length at least six. -/
theorem cc6_zero_junction_cycle_six [NeZero k] (W : Fin k → CC6Letter) (hk : 2 ≤ k)
    {a : CC6WordVertex W} (p : (cc6WordGraph W).Walk a a) (hp : p.IsCycle)
    (h0 : SnarkBounds.walkJunctionCount (cc6BlockJunctionData W hk) p = 0) :
    6 ≤ p.length := by
  have hS : ∀ x ∈ p.support, x ∈ {x : CC6WordVertex W | x.1 = a.1} := fun x hx =>
    SnarkBounds.walk_mem_support_block_eq_of_junctionCount_zero
      (cc6BlockJunctionData W hk) p h0 hx
  have hpb : (p.induce _ hS).IsCycle := by
    apply (Walk.isCycle_map_iff_of_injective
      (f := (Embedding.induce {x : CC6WordVertex W | x.1 = a.1}).toHom) Subtype.val_injective).mp
    rw [Walk.map_induce]
    exact hp
  let ψ : ((cc6WordGraph W).induce {x : CC6WordVertex W | x.1 = a.1}) →g
      cc6PoleGraph (W a.1) :=
    { toFun := fun x => cc6Fib W x.1 x.2
      map_rel' := fun {x y} hxy => cc6_adj_same_fiber W hk x.1 y.1 x.2 y.2 hxy }
  have hψinj : Function.Injective ψ := by
    intro x y h
    have h' : cc6Fib W x.1 x.2 = cc6Fib W y.1 y.2 := h
    apply Subtype.ext
    calc x.1 = ⟨a.1, cc6Fib W x.1 x.2⟩ := cc6_eq_sig_of_fib W (j := a.1) x.1 x.2
      _ = ⟨a.1, cc6Fib W y.1 y.2⟩ := by rw [h']
      _ = y.1 := (cc6_eq_sig_of_fib W (j := a.1) y.1 y.2).symm
  have hψc : ((p.induce _ hS).map ψ).IsCycle :=
    (Walk.isCycle_map_iff_of_injective hψinj).mpr hpb
  have hlen0 : ((p.induce _ hS).map (Embedding.induce {x : CC6WordVertex W | x.1 = a.1}).toHom).length
      = p.length :=
    congrArg Walk.length (Walk.map_induce p hS)
  rw [Walk.length_map] at hlen0
  have hshort := cc6Pole_no_short_cycle (W a.1) ((p.induce _ hS).map ψ) hψc
  rw [Walk.length_map] at hshort
  omega

/-! ## G5: two-junction cycles -/

theorem cc6Right_terminal (L : CC6Letter) (l : Fin 3) :
    ∃ t : Fin 6, cc6Right L l = cc6TerminalVert L t :=
  ⟨⟨3 + l.val, by have := l.isLt; omega⟩, by cases L <;> fin_cases l <;> decide⟩

theorem cc6Left_terminal (L : CC6Letter) (l : Fin 3) :
    ∃ t : Fin 6, cc6Left L l = cc6TerminalVert L t :=
  ⟨⟨l.val, by have := l.isLt; omega⟩, by cases L <;> fin_cases l <;> decide⟩

/-- Both ends of a junction edge are terminal vertices of their fibres. -/
theorem cc6_junction_ends [NeZero k] (W : Fin k → CC6Letter) {u v : CC6WordVertex W}
    (hJ : ∃ i l, cc6GJ W i l = s(u, v)) :
    (∃ t : Fin 6, u.2 = cc6TerminalVert (W u.1) t) ∧
      (∃ t : Fin 6, v.2 = cc6TerminalVert (W v.1) t) := by
  obtain ⟨i, l, hE⟩ := hJ
  rw [cc6GJ, Sym2.eq_iff] at hE
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨cc6Right_terminal (W i) l, cc6Left_terminal (W (i + 1)) l⟩
  · exact ⟨cc6Left_terminal (W (i + 1)) l, cc6Right_terminal (W i) l⟩

theorem cc6_fib_terminal (W : Fin k → CC6Letter) {v : CC6WordVertex W} {f : Fin k}
    (h : v.1 = f) {t : Fin 6} (ht : v.2 = cc6TerminalVert (W v.1) t) :
    cc6Fib W v h = cc6TerminalVert (W f) t := by
  subst h
  exact ht

/-- The fibre map of `cc6WordGraph W` over the fibre `f`, to the pole of `f`. -/
def cc6FiberHom [NeZero k] (W : Fin k → CC6Letter) (hk : 2 ≤ k) (f : Fin k) :
    ((cc6WordGraph W).induce {x : CC6WordVertex W | x.1 = f}) →g cc6PoleGraph (W f) where
  toFun x := cc6Fib W x.1 x.2
  map_rel' := fun {x y} hxy => cc6_adj_same_fiber W hk x.1 y.1 x.2 y.2 hxy

/-- A zero-junction walk between fibre vertices gives a pole walk of the same length. -/
theorem cc6_fiber_walk [NeZero k] (W : Fin k → CC6Letter) (hk : 2 ≤ k) {u v : CC6WordVertex W}
    (Q : (cc6WordGraph W).Walk u v)
    (hQ : SnarkBounds.walkJunctionCount (cc6BlockJunctionData W hk) Q = 0)
    (hvf : v.1 = u.1) :
    ∃ w : (cc6PoleGraph (W u.1)).Walk (cc6Fib W u rfl) (cc6Fib W v hvf),
      w.length = Q.length := by
  have hS : ∀ x ∈ Q.support, x ∈ {x : CC6WordVertex W | x.1 = u.1} := fun x hx =>
    SnarkBounds.walk_mem_support_block_eq_of_junctionCount_zero
      (cc6BlockJunctionData W hk) Q hQ hx
  have hlen : ((Q.induce _ hS).map (cc6FiberHom W hk u.1)).length = Q.length := by
    rw [Walk.length_map]
    have := congrArg Walk.length (Walk.map_induce Q hS)
    rwa [Walk.length_map] at this
  exact ⟨(Q.induce _ hS).map (cc6FiberHom W hk u.1), hlen⟩

/-- A zero-junction walk between two distinct junction ends of one fibre has length
at least three. -/
theorem cc6_arc_ge_three [NeZero k] (W : Fin k → CC6Letter) (hk : 2 ≤ k) {u v : CC6WordVertex W}
    (Q : (cc6WordGraph W).Walk u v)
    (hQ : SnarkBounds.walkJunctionCount (cc6BlockJunctionData W hk) Q = 0)
    (hne : u ≠ v) (hu : ∃ t : Fin 6, u.2 = cc6TerminalVert (W u.1) t)
    (hv : ∃ t : Fin 6, v.2 = cc6TerminalVert (W v.1) t) :
    3 ≤ Q.length := by
  have hvf : v.1 = u.1 :=
    (SnarkBounds.walk_block_eq_of_junctionCount_zero (cc6BlockJunctionData W hk) Q hQ).symm
  obtain ⟨w, hw⟩ := cc6_fiber_walk W hk Q hQ hvf
  obtain ⟨t1, ht1⟩ := hu
  obtain ⟨t2, ht2⟩ := hv
  have e1 : cc6Fib W u rfl = cc6TerminalVert (W u.1) t1 := ht1
  have e2 : cc6Fib W v hvf = cc6TerminalVert (W u.1) t2 := cc6_fib_terminal W hvf ht2
  have hne' : t1 ≠ t2 := by
    rintro rfl
    apply hne
    calc u = ⟨u.1, cc6Fib W u rfl⟩ := cc6_eq_sig_of_fib W (j := u.1) u rfl
      _ = ⟨u.1, cc6Fib W v hvf⟩ := by rw [e1, e2]
      _ = v := (cc6_eq_sig_of_fib W (j := u.1) v hvf).symm
  have hd := cc6Pole_terminal_dist_ge_three (W u.1) t1 t2 hne' (w.copy e1 e2)
  rw [Walk.length_copy, hw] at hd
  exact hd

/-- For every cycle with two junction edges, some decomposition has both arcs of length
at least three. -/
theorem cc6_two_junction_arc_bounds [NeZero k] (W : Fin k → CC6Letter) (hk : 2 ≤ k)
    {a : CC6WordVertex W} (p : (cc6WordGraph W).Walk a a) (hp : p.IsCycle)
    (h2 : SnarkBounds.walkJunctionCount (cc6BlockJunctionData W hk) p = 2) :
    ∃ d : SnarkBounds.TwoJunctionCycleDecomp (cc6BlockJunctionData W hk) p,
      3 ≤ d.arc1.length ∧ 3 ≤ d.arc2.length := by
  obtain ⟨d, hy, hx⟩ := two_junction_cycle_decomp (cc6BlockJunctionData W hk) p hp h2
  have j1 := cc6_junction_ends W d.hjunc1
  have j2 := cc6_junction_ends W d.hjunc2
  refine ⟨d, ?_, ?_⟩
  · exact cc6_arc_ge_three W hk d.arc1 d.arc1_zero hy j1.2 j2.1
  · exact cc6_arc_ge_three W hk d.arc2 d.arc2_zero hx j2.2 j1.1

/-- G5 for two junction edges: every cycle of `cc6WordGraph W` has length at least six. -/
theorem cc6_cycle_length_ge_six_of_two_le [NeZero k] (W : Fin k → CC6Letter) (hk : 2 ≤ k)
    {a : CC6WordVertex W} (p : (cc6WordGraph W).Walk a a) (hp : p.IsCycle) :
    6 ≤ p.length :=
  cycle_length_ge_six_of_zero_and_two_junction_bounds (cc6BlockJunctionData W hk)
    (fun p hp h0 => cc6_zero_junction_cycle_six W hk p hp h0)
    (fun p hp h2 => cc6_two_junction_arc_bounds W hk p hp h2) p hp

end SnarkBounds.DefectRatio
