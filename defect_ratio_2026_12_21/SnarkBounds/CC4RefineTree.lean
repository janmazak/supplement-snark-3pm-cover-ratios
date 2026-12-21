module

public import SnarkBounds.CC4BranchPartition

@[expose] public section

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} {P Q : Finset (Finset V)}

/-- In a connected graph on blocks, a side containing b but not a and
unchanged across every edge other than ab is exactly the branch towards b. -/
private theorem split_side (U : SimpleGraph ↥Q) (hc : U.Connected)
    (a b : ↥Q) (D : ↥Q → Prop) (ha : ¬ D a) (hb : D b)
    (stable : ∀ x y, (U.deleteEdges {s(a,b)}).Adj x y → (D x ↔ D y)) :
    U.IsBridge s(a,b) ∧ ∀ z, (U.deleteEdges {s(a,b)}).Reachable b z ↔ D z := by
  have constant (x y) (h : (U.deleteEdges {s(a,b)}).Reachable x y) : D x ↔ D y := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Iff.rfl
    | tail _ h ih => exact ih.trans (stable _ _ h)
  refine ⟨isBridge_iff.mpr (fun h => ha ((constant _ _ h).mpr hb)), fun z =>
    ⟨fun h => (constant _ _ h).mp hb, ?_⟩⟩
  have walk := (reachable_iff_reflTransGen _ _).mp (hc.preconnected b z)
  induction walk with
  | refl => exact fun _ => Reachable.rfl
  | @tail x y _ hxy ih =>
    intro hy
    by_cases h : s(x,y) = s(a,b)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Reachable.rfl
      · exact (ha hy).elim
    have e : (U.deleteEdges {s(a,b)}).Adj x y :=
      deleteEdges_adj.mpr ⟨hxy, fun h' => h (Set.mem_singleton_iff.mp h')⟩
    exact (ih ((stable x y e).mpr hy)).trans e.reachable

/-- Split i into two adjacent blocks. Each old edge has exactly one lift,
between blocks on the same side. The two new blocks above i are joined by
the only edge changing sides. Each edge displays its prescribed partition. -/
theorem cc4_refine_tree (T : SimpleGraph ↥P) (ht : T.IsTree) (i : ↥P)
    (f : ↥Q → ↥P) (c : ↥Q → Prop) (surj : Function.Surjective f)
    (inj : ∀ a b, f a = f b → (c a ↔ c b) → a = b)
    (single : ∀ a b, f a = f b → f a ≠ i → a = b)
    (yes : ∃ a, f a = i ∧ c a) (no : ∃ b, f b = i ∧ ¬ c b)
    (same : ∀ a b, T.Adj (f a) (f b) → f a ≠ i → f b ≠ i → (c a ↔ c b)) :
    ∃ U : SimpleGraph ↥Q, U.IsTree ∧ ∀ a b, U.Adj a b →
      (T.Adj (f a) (f b) ∧ ∀ z, (U.deleteEdges {s(a,b)}).Reachable b z ↔
        (T.deleteEdges {s(f a,f b)}).Reachable (f b) (f z)) ∨
      (∀ z, (U.deleteEdges {s(a,b)}).Reachable b z ↔ (c z ↔ c b)) := by
  let U : SimpleGraph ↥Q :=
    { Adj := fun a b => (f a = f b ∧ a ≠ b) ∨ (T.Adj (f a) (f b) ∧ (c a ↔ c b))
      symm := by
        constructor
        rintro a b (⟨h, ne⟩ | ⟨h, e⟩)
        · exact Or.inl ⟨h.symm, ne.symm⟩
        · exact Or.inr ⟨h.symm, e.symm⟩
      loopless := ⟨fun _ h => h.elim (fun h => h.2 rfl) (fun h => h.1.ne rfl)⟩ }
  have fiber (a b) (h : f a = f b) : U.Reachable a b := by
    by_cases e : a = b
    · exact e ▸ Reachable.rfl
    exact Adj.reachable (show U.Adj a b from Or.inl ⟨h, e⟩)
  have both (a) : ∃ b, f b = i ∧ (c a ↔ c b) := by
    by_cases h : c a
    · obtain ⟨b, hb, hcb⟩ := yes
      exact ⟨b, hb, iff_of_true h hcb⟩
    · obtain ⟨b, hb, hcb⟩ := no
      exact ⟨b, hb, iff_of_false h hcb⟩
  have step (a b) (e : T.Adj (f a) (f b)) : U.Reachable a b := by
    by_cases ha : f a = i
    · obtain ⟨x, hx, ex⟩ := both b
      have ax := ha.trans hx.symm
      exact (fiber a x ax).trans (Adj.reachable
        (show U.Adj x b from Or.inr ⟨ax ▸ e, ex.symm⟩))
    by_cases hb : f b = i
    · obtain ⟨x, hx, ex⟩ := both a
      have bx := hb.trans hx.symm
      exact (Adj.reachable (show U.Adj a x from Or.inr ⟨bx ▸ e, ex⟩)).trans
        (fiber x b bx.symm)
    exact Adj.reachable (show U.Adj a b from Or.inr ⟨e, same a b e ha hb⟩)
  have lift (x y) (h : T.Reachable x y) : ∀ a b, f a = x → f b = y → U.Reachable a b := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact fun a b ha hb => fiber a b (ha.trans hb.symm)
    | @tail x y _ hxy ih =>
      intro a b ha hb
      obtain ⟨w, hw⟩ := surj x
      exact (ih a w ha hw).trans (step w b (by rw [hw, hb]; exact hxy))
  have conn : U.Connected := (U.connected_iff_exists_forall_reachable).mpr
    ⟨yes.choose, fun b => lift _ _ (ht.connected.preconnected _ _) yes.choose b rfl rfl⟩
  have uniqueOld (a b x y) (e : T.Adj (f a) (f b)) (ab : c a ↔ c b)
      (xy : c x ↔ c y) (ax : f a = f x) (by' : f b = f y) : a = x ∧ b = y := by
    by_cases h : f a = i
    · have eq := single b y by' (fun h' => e.ne (h.trans h'.symm))
      subst y
      exact ⟨inj a x ax (ab.trans xy.symm), rfl⟩
    have eq := single a x ax h
    subst x
    exact ⟨rfl, inj b y by' (ab.symm.trans xy)⟩
  have uniqueNew (a b x y) (ab : f a = f b) (nab : a ≠ b) (xy : f x = f y)
      (nxy : x ≠ y) : s(x,y) = s(a,b) := by
    have ai : f a = i := by_contra fun h => nab (single _ _ ab h)
    have xi : f x = i := by_contra fun h => nxy (single _ _ xy h)
    have ha : ¬ (c a ↔ c b) := fun h => nab (inj _ _ ab h)
    have hx : ¬ (c x ↔ c y) := fun h => nxy (inj _ _ xy h)
    have xa := xi.trans ai.symm
    rw [Sym2.eq_iff]
    by_cases h : c x ↔ c a
    · exact Or.inl ⟨inj x a xa h, inj y b (xy.symm.trans (xa.trans ab)) (by tauto)⟩
    · exact Or.inr ⟨inj x b (xa.trans ab) (by tauto), inj y a (xy.symm.trans xa) (by tauto)⟩
  have cuts (a b) (h : U.Adj a b) : U.IsBridge s(a,b) ∧
      ((T.Adj (f a) (f b) ∧ ∀ z, (U.deleteEdges {s(a,b)}).Reachable b z ↔
        (T.deleteEdges {s(f a,f b)}).Reachable (f b) (f z)) ∨
      (∀ z, (U.deleteEdges {s(a,b)}).Reachable b z ↔ (c z ↔ c b))) := by
    rcases h with ⟨eq, ne⟩ | ⟨e, ab⟩
    · have hside := split_side U conn a b (fun x => c x ↔ c b)
        (fun h => ne (inj _ _ eq h)) Iff.rfl (by
          intro x y he
          obtain ⟨hxy, hn⟩ := deleteEdges_adj.mp he
          rcases hxy with ⟨xy, nxy⟩ | ⟨_, xy⟩
          · exact (hn (Set.mem_singleton_iff.mpr (uniqueNew a b x y eq ne xy nxy))).elim
          · exact iff_congr xy Iff.rfl)
      exact ⟨hside.1, Or.inr hside.2⟩
    · let H := T.deleteEdges {s(f a,f b)}
      have hside := split_side U conn a b (fun x => H.Reachable (f b) (f x))
        (fun h => cc4_tree_edge_separates T ht e h.symm) Reachable.rfl (by
          intro x y he
          obtain ⟨hxy, hn⟩ := deleteEdges_adj.mp he
          have r : H.Reachable (f x) (f y) := by
            rcases hxy with ⟨xy, _⟩ | ⟨edge, xy⟩
            · rw [xy]
            apply Adj.reachable
            refine deleteEdges_adj.mpr ⟨edge, fun bad => hn (Set.mem_singleton_iff.mpr ?_)⟩
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp bad) with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · obtain ⟨rfl, rfl⟩ := uniqueOld a b x y e ab xy hx.symm hy.symm
              rfl
            · obtain ⟨rfl, rfl⟩ := uniqueOld a b y x e ab xy.symm hy.symm hx.symm
              exact Sym2.eq_swap
          exact ⟨fun h => h.trans r, fun h => h.trans r.symm⟩)
      exact ⟨hside.1, Or.inl ⟨e, hside.2⟩⟩
  exact ⟨U, ⟨conn, isAcyclic_iff_forall_adj_isBridge.mpr fun _ _ h => (cuts _ _ h).1⟩,
    fun a b h => (cuts a b h).2⟩

end SnarkBounds
