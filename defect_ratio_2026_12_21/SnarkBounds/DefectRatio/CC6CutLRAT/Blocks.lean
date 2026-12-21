import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows

/-!
# Skipping whole blocks of the cut-row mirror

The counter rows of `iCutRows` come in blocks of known length. `dropBlocks` skips the blocks
before an offset without generating their rows, so that the kernel comparison of one certificate
segment costs memory in proportion to the segment rather than to the whole prefix.
-/

namespace SnarkBounds.DefectRatio.CC6CutLRAT

/-- A block of rows: its length and a thunk generating it. -/
abbrev Block := Nat × (Unit → List (List Int))

def flatBlocks (bs : List Block) : List (List Int) := bs.flatMap fun b => b.2 ()

def Good (bs : List Block) : Prop := ∀ b ∈ bs, (b.2 ()).length = b.1

def dropBlocks : List Block → Nat → List (List Int)
  | [], _ => []
  | b :: bs, o => if b.1 ≤ o then dropBlocks bs (o - b.1) else (b.2 ()).drop o ++ flatBlocks bs

theorem dropBlocks_eq : ∀ (bs : List Block) (o : Nat), Good bs →
    dropBlocks bs o = (flatBlocks bs).drop o
  | [], o, _ => by simp [dropBlocks, flatBlocks]
  | b :: bs, o, h => by
    have hb : (b.2 ()).length = b.1 := h b List.mem_cons_self
    have hbs : Good bs := fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hf : flatBlocks (b :: bs) = b.2 () ++ flatBlocks bs := by simp [flatBlocks]
    rw [hf, List.drop_append, dropBlocks]
    split
    next hle =>
      have hnil : (b.2 ()).drop o = [] := List.drop_eq_nil_of_le (by omega)
      rw [dropBlocks_eq bs (o - b.1) hbs, hnil, List.nil_append, hb]
    next hlt =>
      rw [show o - (b.2 ()).length = 0 by omega, List.drop_zero]

theorem length_flatBlocks : ∀ bs : List Block, Good bs →
    (flatBlocks bs).length = (bs.map Prod.fst).sum
  | [], _ => by simp [flatBlocks]
  | b :: bs, h => by
    have hb : (b.2 ()).length = b.1 := h b List.mem_cons_self
    have hbs : Good bs := fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hf : flatBlocks (b :: bs) = b.2 () ++ flatBlocks bs := by simp [flatBlocks]
    rw [hf, List.length_append, length_flatBlocks bs hbs, hb, List.map_cons, List.sum_cons]

theorem good_append {a b : List Block} (ha : Good a) (hb : Good b) : Good (a ++ b) :=
  fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

theorem flatBlocks_append (a b : List Block) :
    flatBlocks (a ++ b) = flatBlocks a ++ flatBlocks b := by
  simp [flatBlocks]

def single (rows : List (List Int)) : List Block := [(rows.length, fun _ => rows)]

theorem good_single (rows : List (List Int)) : Good (single rows) := by
  intro b hb
  simp only [single, List.mem_singleton] at hb
  subst hb
  rfl

theorem flat_single (rows : List (List Int)) : flatBlocks (single rows) = rows := by
  simp [flatBlocks, single]

/-- Blocks of `iAtMostKLiteralRows`: one block per counter row in the Sinz case. -/
def atMostBlocks (thr : Nat) (xs : List Nat) (p : Bool) (k base : Nat) : List Block :=
  if thr < xs.length ∧ k ≠ 0 ∧ k < xs.length then
    single ([iClause [(xs.getD 0 0, !p), (base + 0 * k + 0, true)]] ++
        (List.range' 1 (k - 1)).map (fun j : Nat => iClause [(base + 0 * k + j, false)])) ++
      (List.range' 1 (xs.length - 2)).map (fun i => (2 * k + 1, fun _ => iSinzCounterRow xs p k base i)) ++
      single [iClause [(xs.getD (xs.length - 1) 0, !p), (base + (xs.length - 2) * k + (k - 1), false)]]
  else single (iAtMostKLiteralRows thr xs p k base)

theorem length_counterRow (xs : List Nat) (p : Bool) (k base i : Nat) (hk : k ≠ 0) :
    (iSinzCounterRow xs p k base i).length = 2 * k + 1 := by
  simp [iSinzCounterRow]
  omega

theorem good_atMostBlocks (thr : Nat) (xs : List Nat) (p : Bool) (k base : Nat) :
    Good (atMostBlocks thr xs p k base) := by
  unfold atMostBlocks
  split
  next h =>
    refine good_append (good_append (good_single _) ?_) (good_single _)
    intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact length_counterRow xs p k base i h.2.1
  next => exact good_single _

theorem flat_atMostBlocks (thr : Nat) (xs : List Nat) (p : Bool) (k base : Nat) :
    flatBlocks (atMostBlocks thr xs p k base) = iAtMostKLiteralRows thr xs p k base := by
  unfold atMostBlocks
  split
  next h =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [flatBlocks_append, flatBlocks_append, flat_single, flat_single]
    have hmap : flatBlocks ((List.range' 1 (xs.length - 2)).map
          (fun i => (2 * k + 1, fun _ => iSinzCounterRow xs p k base i))) =
        (List.range' 1 (xs.length - 2)).flatMap (iSinzCounterRow xs p k base) := by
      unfold flatBlocks
      rw [List.flatMap_map]
    rw [hmap, iAtMostKLiteralRows, ite_eq_right (by omega), ite_eq_right h2, ite_eq_right (by omega), iSinzClauses]
  next => exact flat_single _

def atLeastBlocks (thr : Nat) (xs : List Nat) (k base : Nat) : List Block :=
  if xs.length < k ∨ k = 0 then single (iAtLeastKLiteralRows thr xs k base)
  else atMostBlocks thr xs false (xs.length - k) base

theorem good_atLeastBlocks (thr : Nat) (xs : List Nat) (k base : Nat) :
    Good (atLeastBlocks thr xs k base) := by
  unfold atLeastBlocks
  split
  · exact good_single _
  · exact good_atMostBlocks _ _ _ _ _

theorem flat_atLeastBlocks (thr : Nat) (xs : List Nat) (k base : Nat) :
    flatBlocks (atLeastBlocks thr xs k base) = iAtLeastKLiteralRows thr xs k base := by
  unfold atLeastBlocks
  split
  next => exact flat_single _
  next h =>
    rw [flat_atMostBlocks, iAtLeastKLiteralRows, ite_eq_right (by omega), ite_eq_right (by omega)]

def cutBlocks (n : Nat) (ends : List (Fin n × Fin n)) (owners : List (Fin n)) (closed : Bool) :
    List Block :=
  single (iCutXorRows n ends) ++
    atMostBlocks 8 (cc6CutBoundaryInputs n ends owners) true 5 (n + ends.length) ++
    atLeastBlocks 8 (List.range n) 6 (cc6CutAfterBoundary n ends owners) ++
    (if closed then
      atMostBlocks 8 (List.range n) true (n - 6) (cc6CutAfterShore n ends owners)
    else [])

theorem good_cutBlocks (n : Nat) (ends : List (Fin n × Fin n)) (owners : List (Fin n))
    (closed : Bool) : Good (cutBlocks n ends owners closed) := by
  unfold cutBlocks
  refine good_append (good_append (good_append (good_single _) (good_atMostBlocks _ _ _ _ _))
    (good_atLeastBlocks _ _ _ _)) ?_
  cases closed
  · intro b hb; simp at hb
  · exact good_atMostBlocks _ _ _ _ _

theorem flat_cutBlocks (n : Nat) (ends : List (Fin n × Fin n)) (owners : List (Fin n))
    (closed : Bool) : flatBlocks (cutBlocks n ends owners closed) = iCutRows n ends owners closed := by
  unfold cutBlocks iCutRows
  rw [flatBlocks_append, flatBlocks_append, flatBlocks_append, flat_single, flat_atMostBlocks,
    flat_atLeastBlocks]
  cases closed
  · simp [flatBlocks]
  · simp [flat_atMostBlocks]

theorem drop_iCutRows (n : Nat) (ends : List (Fin n × Fin n)) (owners : List (Fin n))
    (closed : Bool) (o : Nat) :
    (iCutRows n ends owners closed).drop o = dropBlocks (cutBlocks n ends owners closed) o := by
  rw [dropBlocks_eq _ _ (good_cutBlocks n ends owners closed), flat_cutBlocks]

theorem length_iCutRows (n : Nat) (ends : List (Fin n × Fin n)) (owners : List (Fin n))
    (closed : Bool) :
    (iCutRows n ends owners closed).length = ((cutBlocks n ends owners closed).map Prod.fst).sum := by
  rw [← flat_cutBlocks, length_flatBlocks _ (good_cutBlocks n ends owners closed)]

end SnarkBounds.DefectRatio.CC6CutLRAT
