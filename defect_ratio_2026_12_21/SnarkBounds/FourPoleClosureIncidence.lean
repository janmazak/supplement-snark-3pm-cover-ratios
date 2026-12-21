module

public import SnarkBounds.FourPoleWords
public import SnarkBounds.GraphIsoCoverage
public import SnarkBounds.ForestShore
public import SnarkBounds.PetersenExpansion
public import Cubic.Connectivity
public import Cubic.Basic

@[expose] public section


/-!
# Structural closure of circular four-pole words

This module corresponds to `lem:edge-pair-pole` and
`lem:distance-closure` in `an earlier extended-results draft`. The representation and
edge partition live in `FourPoleWords`; this file contains only structural
interfaces and their proofs.
-/

namespace SnarkBounds

open SimpleGraph Finset

universe u v

/-- Delete two oriented independent edges and retain their endpoints as the
ordered left and right connectors. -/
noncomputable def edgePairFourPole {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b c d : V) : FourPole where
  Vertex := V
  vertexFintype := inferInstance
  vertexDecidableEq := inferInstance
  graph := G.deleteEdges {s(a, b), s(c, d)}
  graphDecidableAdj := Classical.decRel _
  left
    | 0 => a
    | 1 => c
  right
    | 0 => b
    | 1 => d

/-- The paper's hypothesis that every circuit using exactly two junction
edges has length at least five. -/
def FourPoleTwoJunctionCycleCondition {Letter : Type v}
    (Q : Letter -> FourPole) {n : Nat} [NeZero n] (W : Fin n -> Letter) : Prop :=
  ∀ (z : FourPoleWordVertex Q W)
      (p : (fourPoleCircularGraph Q W).Walk z z),
    p.IsCycle ->
    (p.edges.filter fun e => e ∈ fourPoleJunctionEdges Q W).length = 2 ->
    5 <= p.length

lemma fourPoleClosure_finNext_ne_self {n : Nat} [NeZero n] (hn2 : 2 <= n) (k : Fin n) :
    finNext n k ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [finNext] at hv
  by_cases h1 : k.val + 1 = n
  · rw [h1, Nat.mod_self] at hv
    omega
  · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < n)] at hv
    omega

lemma fourPoleClosure_finPrev_aux (n : Nat) [NeZero n] (i : Fin n) :
    (i.val + n - 1) % n < n :=
  Nat.mod_lt _ (NeZero.pos n)

def fourPoleClosure_finPrev (n : Nat) [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, fourPoleClosure_finPrev_aux n i⟩

lemma fourPoleClosure_finNext_finPrev (n : Nat) [NeZero n] (i : Fin n) :
    finNext n (fourPoleClosure_finPrev n i) = i := by
  ext
  dsimp [finNext, fourPoleClosure_finPrev]
  have hn : 0 < n := NeZero.pos n
  have hi := i.isLt
  by_cases h : i.val = 0
  · rw [h]
    have : (0 + n - 1) % n = n - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  · have : (i.val + n - 1) % n = i.val - 1 := by
      have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    have : i.val - 1 + 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt hi]

lemma fourPoleClosure_finPrev_finNext (n : Nat) [NeZero n] (i : Fin n) :
    fourPoleClosure_finPrev n (finNext n i) = i := by
  ext
  dsimp [finNext, fourPoleClosure_finPrev]
  have hn : 0 < n := NeZero.pos n
  have hi := i.isLt
  by_cases h : i.val + 1 = n
  · rw [h, Nat.mod_self]
    have : (0 + n - 1) % n = n - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    omega
  · have : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [this]
    have : i.val + 1 + n - 1 = i.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

lemma fourPoleClosure_finPrev_ne_self {n : Nat} [NeZero n] (hn2 : 2 <= n) (k : Fin n) :
    fourPoleClosure_finPrev n k ≠ k := by
  intro h
  have hnext := congrArg (finNext n) h
  rw [fourPoleClosure_finNext_finPrev] at hnext
  exact fourPoleClosure_finNext_ne_self hn2 k hnext.symm

lemma fourPoleClosure_sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e1 e2 h
  induction e1 using Sym2.ind with
  | _ a b =>
    induction e2 using Sym2.ind with
    | _ c d =>
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
      rw [Sym2.eq_iff]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨hf h1, hf h2⟩
      · right; exact ⟨hf h1, hf h2⟩

/-- Exact incident-edge count in a circular composition. This is the local
degree statement used by `fourPoleCircularGraph_cubic`. -/
theorem fourPoleCircularGraph_incidentEdges
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hwell : ∀ i, (Q (W i)).IsWellFormed)
    (hcubic : ∀ i, (Q (W i)).IsCubicCompletion)
    (i : Fin n) (z : (Q (W i)).Vertex) :
    (SimpleGraph.incident (fourPoleCircularGraph Q W) ⟨i, z⟩).card = 3 := by
  let G := fourPoleCircularGraph Q W
  let v : FourPoleWordVertex Q W := ⟨i, z⟩
  let Eint := (SimpleGraph.incident (Q (W i)).graph z).image
    (fun e => Sym2.map (fourPoleVertexEmbedding Q W i) e)
  have hEint_sub : Eint ⊆ SimpleGraph.incident G v := by
    intro e he
    simp only [Eint, Finset.mem_image] at he
    obtain ⟨e0, he0, rfl⟩ := he
    simp only [SimpleGraph.incident, Finset.mem_filter] at he0 ⊢
    refine ⟨?_, ?_⟩
    · apply fourPoleInternalEdges_subset_edgeFinset Q W i
      simp only [fourPoleInternalEdges, Finset.mem_image]
      exact ⟨e0, he0.1, rfl⟩
    · induction e0 using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk]
        simp only [Sym2.mem_iff] at he0 ⊢
        rcases he0.2 with rfl | rfl
        · left; rfl
        · right; rfl
  have hEint_card : Eint.card = (SimpleGraph.incident (Q (W i)).graph z).card := by
    apply Finset.card_image_of_injective
    exact fourPoleClosure_sym2_map_injective (fourPoleVertexEmbedding Q W i).injective
  have hEint_fst : ∀ e ∈ Eint, ∀ w ∈ e, (w : FourPoleWordVertex Q W).1 = i := by
    intro e he w hw
    simp only [Eint, Finset.mem_image] at he
    obtain ⟨e0, _, rfl⟩ := he
    induction e0 using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk] at hw
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> rfl
  have hinc_decomp : ∀ e ∈ SimpleGraph.incident G v, e ∈ Eint ∨
      (∃ lane : Fin 2, z = (Q (W i)).right lane ∧
        e = s(v, ⟨finNext n i, (Q (W (finNext n i))).left lane⟩)) ∨
      (∃ lane : Fin 2, z = (Q (W i)).left lane ∧
        e = s(⟨fourPoleClosure_finPrev n i, (Q (W (fourPoleClosure_finPrev n i))).right lane⟩, v)) := by
    intro e he
    simp only [SimpleGraph.incident, Finset.mem_filter] at he
    rw [fourPole_edgeFinset_eq_biUnion_chargedEdges Q W hn2] at he
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    obtain ⟨k, hk⟩ := he.1
    simp only [fourPoleChargedEdges, Finset.mem_union] at hk
    rcases hk with h_int | h_junc
    · simp only [fourPoleInternalEdges, Finset.mem_image] at h_int
      obtain ⟨e0, he0, rfl⟩ := h_int
      induction e0 using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk] at he ⊢
        have hv_mem : (⟨i, z⟩ : FourPoleWordVertex Q W) = ⟨k, a⟩ ∨
                      (⟨i, z⟩ : FourPoleWordVertex Q W) = ⟨k, b⟩ := by
          have h2 := he.2
          simp only [Sym2.mem_iff] at h2
          exact h2
        rcases hv_mem with hv_eq | hv_eq
        · have ⟨hki, hz_heq⟩ := PSigma.ext_iff.mp hv_eq
          dsimp at hki hz_heq
          subst hki
          have hz_eq : z = a := eq_of_heq hz_heq
          subst hz_eq
          left
          simp only [Eint, Finset.mem_image]
          refine ⟨s(z, b), ?_, rfl⟩
          simp only [SimpleGraph.incident, Finset.mem_filter, he0, true_and]
          simp only [Sym2.mem_iff, true_or]
        · have ⟨hki, hz_heq⟩ := PSigma.ext_iff.mp hv_eq
          dsimp at hki hz_heq
          subst hki
          have hz_eq : z = b := eq_of_heq hz_heq
          subst hz_eq
          left
          simp only [Eint, Finset.mem_image]
          refine ⟨s(a, z), ?_, ?_⟩
          · simp only [SimpleGraph.incident, Finset.mem_filter, he0, true_and]
            simp only [Sym2.mem_iff, or_true]
          · rw [Sym2.map_mk, Sym2.eq_swap]
    · simp only [fourPoleJunction, Finset.mem_image] at h_junc
      obtain ⟨lane, _, rfl⟩ := h_junc
      have hv_mem : (⟨i, z⟩ : FourPoleWordVertex Q W) = ⟨k, (Q (W k)).right lane⟩ ∨
                    (⟨i, z⟩ : FourPoleWordVertex Q W) = ⟨finNext n k, (Q (W (finNext n k))).left lane⟩ := by
        simpa only [Sym2.mem_iff] using he.2
      rcases hv_mem with hv_eq | hv_eq
      · have ⟨hki, hz_heq⟩ := PSigma.ext_iff.mp hv_eq
        dsimp at hki hz_heq
        subst hki
        have hz_eq : z = (Q (W i)).right lane := eq_of_heq hz_heq
        subst hz_eq
        right; left
        exact ⟨lane, rfl, rfl⟩
      · have ⟨hki, hz_heq⟩ := PSigma.ext_iff.mp hv_eq
        dsimp at hki hz_heq
        have hk : k = fourPoleClosure_finPrev n i := by
          rw [hki, fourPoleClosure_finPrev_finNext]
        subst hk
        have h_rw : finNext n (fourPoleClosure_finPrev n i) = i := fourPoleClosure_finNext_finPrev n i
        revert hz_heq
        generalize finNext n (fourPoleClosure_finPrev n i) = i' at hki ⊢
        intro hz_heq
        subst hki
        have hz_eq : z = (Q (W i)).left lane := eq_of_heq hz_heq
        subst hz_eq
        right; right
        exact ⟨lane, rfl, rfl⟩
  have h_well := hwell i
  have h_cubic := hcubic i z
  by_cases hz_term : z ∈ (Q (W i)).terminals
  · simp only [FourPole.terminals, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz_term
    rw [ite_eq_left (by simpa [FourPole.terminals] using hz_term)] at h_cubic
    rcases hz_term with ⟨lane_l, rfl⟩ | ⟨lane_r, rfl⟩
    · -- z = left lane_l
      let ej : Sym2 (FourPoleWordVertex Q W) :=
        s(⟨fourPoleClosure_finPrev n i, (Q (W (fourPoleClosure_finPrev n i))).right lane_l⟩, v)
      have hej_junc : ej ∈ fourPoleJunction Q W (fourPoleClosure_finPrev n i) := by
        simp only [fourPoleJunction, Finset.mem_image]
        refine ⟨lane_l, Finset.mem_univ _, ?_⟩
        dsimp [ej, v]
        congr 1
        have h_rw : finNext n (fourPoleClosure_finPrev n i) = i := fourPoleClosure_finNext_finPrev n i
        revert h_rw
        generalize finNext n (fourPoleClosure_finPrev n i) = i'
        rintro rfl
        rfl
      have hej_inc : ej ∈ SimpleGraph.incident G v := by
        simp only [SimpleGraph.incident, Finset.mem_filter]
        refine ⟨fourPoleJunction_subset_edgeFinset Q W hn2 (fourPoleClosure_finPrev n i) hej_junc, ?_⟩
        simp only [ej, Sym2.mem_iff, or_true]
      have hej_not_int : ej ∉ Eint := by
        intro he
        have h_fst := hEint_fst ej he ⟨fourPoleClosure_finPrev n i, (Q (W (fourPoleClosure_finPrev n i))).right lane_l⟩ (by simp [ej])
        dsimp at h_fst
        exact fourPoleClosure_finPrev_ne_self hn2 i h_fst
      have heq_set : SimpleGraph.incident G v = insert ej Eint := by
        ext e
        simp only [Finset.mem_insert]
        constructor
        · intro he
          rcases hinc_decomp e he with he_int | ⟨lane, hz_eq, he_eq⟩ | ⟨lane, hz_eq, he_eq⟩
          · right; exact he_int
          · exfalso
            exact h_well.2.2.1 lane_l lane hz_eq
          · have h_inj : lane = lane_l := h_well.1 hz_eq.symm
            subst h_inj
            left
            exact he_eq
        · rintro (rfl | he_int)
          · exact hej_inc
          · exact hEint_sub he_int
      rw [heq_set, Finset.card_insert_of_notMem hej_not_int, hEint_card, h_cubic]
    · -- z = right lane_r
      let ej : Sym2 (FourPoleWordVertex Q W) :=
        s(v, ⟨finNext n i, (Q (W (finNext n i))).left lane_r⟩)
      have hej_junc : ej ∈ fourPoleJunction Q W i := by
        simp only [fourPoleJunction, Finset.mem_image]
        exact ⟨lane_r, Finset.mem_univ _, rfl⟩
      have hej_inc : ej ∈ SimpleGraph.incident G v := by
        simp only [SimpleGraph.incident, Finset.mem_filter]
        refine ⟨fourPoleJunction_subset_edgeFinset Q W hn2 i hej_junc, ?_⟩
        simp only [ej, Sym2.mem_iff, true_or]
      have hej_not_int : ej ∉ Eint := by
        intro he
        have h_fst := hEint_fst ej he ⟨finNext n i, (Q (W (finNext n i))).left lane_r⟩ (by simp [ej])
        dsimp at h_fst
        exact fourPoleClosure_finNext_ne_self hn2 i h_fst
      have heq_set : SimpleGraph.incident G v = insert ej Eint := by
        ext e
        simp only [Finset.mem_insert]
        constructor
        · intro he
          rcases hinc_decomp e he with he_int | ⟨lane, hz_eq, he_eq⟩ | ⟨lane, hz_eq, he_eq⟩
          · right; exact he_int
          · have h_inj : lane = lane_r := h_well.2.1 hz_eq.symm
            subst h_inj
            left
            exact he_eq
          · exfalso
            exact h_well.2.2.1 lane lane_r hz_eq.symm
        · rintro (rfl | he_int)
          · exact hej_inc
          · exact hEint_sub he_int
      rw [heq_set, Finset.card_insert_of_notMem hej_not_int, hEint_card, h_cubic]
  · rw [ite_eq_right hz_term] at h_cubic
    have heq_set : SimpleGraph.incident G v = Eint := by
      ext e
      constructor
      · intro he
        rcases hinc_decomp e he with he_int | ⟨lane, hz_eq, he_eq⟩ | ⟨lane, hz_eq, he_eq⟩
        · exact he_int
        · exfalso
          apply hz_term
          simp only [FourPole.terminals, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          right; exact ⟨lane, hz_eq.symm⟩
        · exfalso
          apply hz_term
          simp only [FourPole.terminals, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; exact ⟨lane, hz_eq.symm⟩
      · intro he
        exact hEint_sub he
    rw [heq_set, hEint_card, h_cubic]

/-- Circular attachment of locally cubic-completable well-formed four-poles
is cubic. -/
theorem fourPoleCircularGraph_cubic
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hwell : ∀ i, (Q (W i)).IsWellFormed)
    (hcubic : ∀ i, (Q (W i)).IsCubicCompletion) :
    IsCubic (fourPoleCircularGraph Q W) := by
  rintro ⟨i, z⟩
  exact fourPoleCircularGraph_incidentEdges Q W hn2 hwell hcubic i z

end SnarkBounds
