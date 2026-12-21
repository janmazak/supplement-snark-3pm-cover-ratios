module

public import SnarkBounds.CC4SevenEighths
public import SnarkBounds.FourPoleClosureIncidence
public import SnarkBounds.MatchingCertificate
public import SnarkBounds.CC4SevenChargeLabels

@[expose] public section


/-!
# Charging of the cc4 circular words

For a word `W` over `{Q,N}` of length `n >= 2`, the edges of `G(W) = fourPoleCircularGraph`
are partitioned by position: the charged set of position `i` is the set of internal edges of
the pole at `i` together with the two junction edges that leave `i` (`fourPoleChargedEdges`).
Two positions own disjoint charged sets for every `n >= 2` (for `n = 2` this uses that the
left and right terminals of a pole are distinct).  Consequently the number of edges left
uncovered by three perfect matchings is the sum over positions of the uncovered charged
edges, and every edge at a vertex of position `i` is internal to `i`, a junction leaving `i`,
or a junction arriving at `i`.
-/

namespace SnarkBounds.CC4SevenCharge

open SimpleGraph Finset

/-! ## Terminal facts -/

theorem lab_vtx (L : CC4SevenLetter) (a : Nat) (ha : a < nVert L) : lab L (vtx L a) = a := by
  cases L
  · exact (by decide : ∀ a < 32, lab .Q (vtx .Q a) = a) a (by simpa [nVert_Q] using ha)
  · exact (by decide : ∀ a < 8, lab .N (vtx .N a) = a) a (by simpa [nVert_N] using ha)

theorem leftLab_lt (L : CC4SevenLetter) (ℓ : Fin 2) : leftLab L ℓ < nVert L := by
  cases L <;> fin_cases ℓ <;> decide

theorem rightLab_lt (L : CC4SevenLetter) (ℓ : Fin 2) : rightLab L ℓ < nVert L := by
  cases L <;> fin_cases ℓ <;> decide

theorem cc4Seven_left_ne_right (L : CC4SevenLetter) (a b : Fin 2) :
    (cc4SevenPole L).left a ≠ (cc4SevenPole L).right b := by
  intro h
  have h2 := congrArg (lab L) h
  rw [cc4SevenPole_left, cc4SevenPole_right, lab_vtx L _ (leftLab_lt L a),
    lab_vtx L _ (rightLab_lt L b)] at h2
  exact (terminals_distinct L a b).1 h2

theorem cc4Seven_right_inj (L : CC4SevenLetter) : Function.Injective (cc4SevenPole L).right := by
  intro a b h
  have h2 := congrArg (lab L) h
  rw [cc4SevenPole_right, cc4SevenPole_right, lab_vtx L _ (rightLab_lt L a),
    lab_vtx L _ (rightLab_lt L b)] at h2
  by_contra hab
  exact (terminals_distinct L a b).2 hab |>.2 h2

/-- Equal vertices of one fiber have equal local parts. -/
theorem wv_snd_eq {n : Nat} {W : Fin n → CC4SevenLetter} {i : Fin n}
    {u v : (cc4SevenPole (W i)).Vertex}
    (h : (⟨i, u⟩ : FourPoleWordVertex cc4SevenPole W) = ⟨i, v⟩) : u = v := by
  simp only [PSigma.mk.injEq, heq_eq_eq, true_and] at h
  exact h

theorem wv_fst {n : Nat} {W : Fin n → CC4SevenLetter} {a b : FourPoleWordVertex cc4SevenPole W}
    (h : a = b) : a.1 = b.1 :=
  congrArg (fun z : FourPoleWordVertex cc4SevenPole W => z.1) h

/-! ## Junction edges -/

/-- The junction edge leaving position `i` on lane `ℓ`. -/
def junctionAt {n : Nat} [NeZero n] (W : Fin n → CC4SevenLetter) (i : Fin n) (ℓ : Fin 2) :
    Sym2 (FourPoleWordVertex cc4SevenPole W) :=
  s(⟨i, (cc4SevenPole (W i)).right ℓ⟩,
    ⟨finNext n i, (cc4SevenPole (W (finNext n i))).left ℓ⟩)

theorem junctionAt_mem_charged {n : Nat} [NeZero n] (W : Fin n → CC4SevenLetter) (i : Fin n)
    (ℓ : Fin 2) : junctionAt W i ℓ ∈ fourPoleChargedEdges cc4SevenPole W i := by
  unfold fourPoleChargedEdges
  refine Finset.mem_union_right _ ?_
  exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, rfl⟩

/-- A junction edge is never internal to its own position (`n >= 2`). -/
theorem junctionAt_not_internal {n : Nat} [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter)
    (i : Fin n) (ℓ : Fin 2) : junctionAt W i ℓ ∉ fourPoleInternalEdges cc4SevenPole W i := by
  intro h
  simp only [fourPoleInternalEdges, Finset.mem_image] at h
  obtain ⟨e, _, he⟩ := h
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk] at he
    unfold junctionAt at he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact fourPoleClosure_finNext_ne_self hn2 i (by
        first | exact (wv_fst h2).symm | exact (wv_fst h1).symm)

/-- The two junction edges leaving a position are distinct (`n >= 2`). -/
theorem junctionAt_ne {n : Nat} [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter)
    (i : Fin n) {ℓ ℓ' : Fin 2} (h : ℓ ≠ ℓ') : junctionAt W i ℓ ≠ junctionAt W i ℓ' := by
  intro he
  unfold junctionAt at he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h (cc4Seven_right_inj (W i) (wv_snd_eq h1))
  · exact fourPoleClosure_finNext_ne_self hn2 i (wv_fst h1).symm

/-! ## Representation of charged edges -/

theorem internal_repr {n : Nat} (W : Fin n → CC4SevenLetter) (k : Fin n)
    (f : Sym2 (FourPoleWordVertex cc4SevenPole W))
    (hf : f ∈ fourPoleInternalEdges cc4SevenPole W k) :
    ∃ u v : (cc4SevenPole (W k)).Vertex,
      f = s((⟨k, u⟩ : FourPoleWordVertex cc4SevenPole W), (⟨k, v⟩ : FourPoleWordVertex cc4SevenPole W)) := by
  simp only [fourPoleInternalEdges, Finset.mem_image] at hf
  obtain ⟨localEdge, _, rfl⟩ := hf
  induction localEdge using Sym2.ind with
  | _ u v => exact ⟨u, v, by rw [Sym2.map_mk]; rfl⟩

theorem junction_repr {n : Nat} [NeZero n] (W : Fin n → CC4SevenLetter) (k : Fin n)
    (f : Sym2 (FourPoleWordVertex cc4SevenPole W))
    (hf : f ∈ fourPoleJunction cc4SevenPole W k) : ∃ ℓ : Fin 2, f = junctionAt W k ℓ := by
  simp only [fourPoleJunction, Finset.mem_image] at hf
  obtain ⟨ℓ, _, rfl⟩ := hf
  exact ⟨ℓ, rfl⟩

/-! ## Disjointness of charged sets -/

/-- Different positions own disjoint charged edge sets. -/
theorem charged_disjoint {n : Nat} [NeZero n] (W : Fin n → CC4SevenLetter)
    (i j : Fin n) (hij : i ≠ j) :
    Disjoint (fourPoleChargedEdges cc4SevenPole W i) (fourPoleChargedEdges cc4SevenPole W j) := by
  rw [Finset.disjoint_left]
  intro e he_i he_j
  simp only [fourPoleChargedEdges, Finset.mem_union] at he_i he_j
  rcases he_i with hi | hi <;> rcases he_j with hj | hj
  · obtain ⟨u, v, rfl⟩ := internal_repr W i _ hi
    obtain ⟨u', v', h⟩ := internal_repr W j _ hj
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hij (wv_fst h1)
  · obtain ⟨u, v, rfl⟩ := internal_repr W i _ hi
    obtain ⟨ℓ, h⟩ := junction_repr W j _ hj
    unfold junctionAt at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hij (wv_fst h1)
    · exact hij (wv_fst h2)
  · obtain ⟨ℓ, rfl⟩ := junction_repr W i _ hi
    obtain ⟨u, v, h⟩ := internal_repr W j _ hj
    unfold junctionAt at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hij (wv_fst h1)
    · exact hij (wv_fst h1)
  · obtain ⟨ℓ, rfl⟩ := junction_repr W i _ hi
    obtain ⟨ℓ', h⟩ := junction_repr W j _ hj
    unfold junctionAt at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hij (wv_fst h1)
    · have hi' : i = finNext n j := wv_fst h1
      subst hi'
      exact cc4Seven_left_ne_right (W (finNext n j)) ℓ' ℓ (wv_snd_eq h1).symm

/-! ## Uncovered edges split by position -/

/-- The uncovered edges of a circular word are the sum of the uncovered charged edges. -/
theorem uncovered_eq_sum {n : Nat} [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter)
    (U : Finset (Sym2 (FourPoleWordVertex cc4SevenPole W))) :
    ((fourPoleCircularGraph cc4SevenPole W).edgeFinset \ U).card =
      ∑ i : Fin n, (fourPoleChargedEdges cc4SevenPole W i \ U).card := by
  rw [fourPole_edgeFinset_eq_biUnion_chargedEdges cc4SevenPole W hn2]
  have hsd : (Finset.univ.biUnion (fourPoleChargedEdges cc4SevenPole W)) \ U =
      Finset.univ.biUnion (fun i => fourPoleChargedEdges cc4SevenPole W i \ U) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, hU⟩
      exact ⟨i, hi, hU⟩
    · rintro ⟨i, hi, hU⟩
      exact ⟨⟨i, hi⟩, hU⟩
  rw [hsd, Finset.card_biUnion]
  intro i _ j _ hij
  exact (charged_disjoint W i j hij).mono Finset.sdiff_subset Finset.sdiff_subset

/-! ## Incidence at a vertex of a position -/

/-- Every edge at the vertex `z` of position `i` is internal to `i`, a junction leaving `z`
(if `z` is a right terminal), or the junction arriving at `z` (if `z` is a left terminal). -/
theorem edge_at_vertex {n : Nat} [NeZero n] (hn2 : 2 ≤ n) (W : Fin n → CC4SevenLetter)
    (i : Fin n) (z : (cc4SevenPole (W i)).Vertex)
    (e : Sym2 (FourPoleWordVertex cc4SevenPole W))
    (he : e ∈ (fourPoleCircularGraph cc4SevenPole W).edgeFinset)
    (hz : (⟨i, z⟩ : FourPoleWordVertex cc4SevenPole W) ∈ e) :
    e ∈ fourPoleInternalEdges cc4SevenPole W i ∨
      (∃ ℓ : Fin 2, z = (cc4SevenPole (W i)).right ℓ ∧ e = junctionAt W i ℓ) ∨
      (∃ ℓ : Fin 2, z = (cc4SevenPole (W i)).left ℓ ∧
        e = junctionAt W (fourPoleClosure_finPrev n i) ℓ) := by
  rw [fourPole_edgeFinset_eq_biUnion_chargedEdges cc4SevenPole W hn2] at he
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at he
  obtain ⟨k, hk⟩ := he
  simp only [fourPoleChargedEdges, Finset.mem_union] at hk
  rcases hk with hk | hk
  · obtain ⟨u, v, rfl⟩ := internal_repr W k _ hk
    rw [Sym2.mem_iff] at hz
    have hik : i = k := by
      rcases hz with h | h
      · exact wv_fst h
      · exact wv_fst h
    subst hik
    exact Or.inl hk
  · obtain ⟨ℓ, rfl⟩ := junction_repr W k _ hk
    unfold junctionAt at hz
    rw [Sym2.mem_iff] at hz
    rcases hz with h | h
    · have hik : i = k := wv_fst h
      subst hik
      exact Or.inr (Or.inl ⟨ℓ, wv_snd_eq h, rfl⟩)
    · have hik : i = finNext n k := wv_fst h
      subst hik
      rw [fourPoleClosure_finPrev_finNext]
      exact Or.inr (Or.inr ⟨ℓ, wv_snd_eq h, rfl⟩)

end SnarkBounds.CC4SevenCharge
