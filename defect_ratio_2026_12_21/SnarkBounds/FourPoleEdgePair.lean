module

public import SnarkBounds.FourPoleClosureIncidence
public import Cubic.Basic

@[expose] public section


namespace SnarkBounds
open SimpleGraph Finset
universe u v

/-- A finite deleted-edge set inherits decidable adjacency from classical
finite graph data. -/
noncomputable instance deleteEdgesSetDecidableAdj
    {V : Type u}
    (G : SimpleGraph V) (s : Set (Sym2 V)) :
    DecidableRel (G.deleteEdges s).Adj :=
  Classical.decRel _

/-- Deleting two named edges removes exactly those edges from every local
incident-edge finset.  This is the finite-set transfer needed for edge-pair
four-poles; later degree proofs need no graph-level rewriting. -/
lemma incident_deleteEdges_pair
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (e f : Sym2 V) (z : V) :
    SimpleGraph.incident (G.deleteEdges ({e, f} : Set (Sym2 V))) z =
      SimpleGraph.incident G z \ {e, f} := by
  ext q
  simp only [SimpleGraph.incident, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

lemma incident_deleteEdges_pair_card_of_left
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (e f : Sym2 V) (z : V)
    (he : e ∈ SimpleGraph.incident G z) (hf : f ∉ SimpleGraph.incident G z) :
    (SimpleGraph.incident (G.deleteEdges ({e, f} : Set (Sym2 V))) z).card =
      (SimpleGraph.incident G z).card - 1 := by
  rw [incident_deleteEdges_pair]
  have hset : SimpleGraph.incident G z \ {e, f} = (SimpleGraph.incident G z).erase e := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase]
    constructor
    · rintro ⟨hq, hqef⟩
      exact ⟨fun hqe => hqef (Or.inl hqe), hq⟩
    · rintro ⟨hqe, hq⟩
      refine ⟨hq, ?_⟩
      rintro (hqe' | hqf)
      · exact hqe hqe'
      · exact hf (hqf ▸ hq)
  rw [hset, Finset.card_erase_of_mem he]

lemma incident_deleteEdges_pair_card_of_neither
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (e f : Sym2 V) (z : V)
    (he : e ∉ SimpleGraph.incident G z) (hf : f ∉ SimpleGraph.incident G z) :
    (SimpleGraph.incident (G.deleteEdges ({e, f} : Set (Sym2 V))) z).card =
      (SimpleGraph.incident G z).card := by
  rw [incident_deleteEdges_pair]
  congr 1
  ext q
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun hq => hq.1
  · intro hq
    refine ⟨hq, ?_⟩
    rintro (hqe | hqf)
    · exact he (hqe ▸ hq)
    · exact hf (hqf ▸ hq)

/-- Local degree formula after deleting two independent edges.  This packages
all endpoint case splits used by both four-pole well-formedness and cubic
completion. -/
theorem edgePairFourPole_incident_card
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d z : V)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hindependent : ({a, b} : Finset V) ∩ {c, d} = ∅)
    (hcubic : IsCubic G) :
    (SimpleGraph.incident (edgePairFourPole G a b c d).graph z).card =
      if z ∈ ({a, b, c, d} : Finset V) then 2 else 3 := by
  have hdisj : Disjoint ({a, b} : Finset V) {c, d} :=
    Finset.disjoint_iff_inter_eq_empty.mpr hindependent
  have hcross {u : V} (hleft : u ∈ ({a, b} : Finset V))
      (hright : u ∈ ({c, d} : Finset V)) : False :=
    (Finset.disjoint_left.mp hdisj hleft) hright
  have hab_a : s(a, b) ∈ SimpleGraph.incident G a := by
    simp [SimpleGraph.incident, hab]
  have hab_b : s(a, b) ∈ SimpleGraph.incident G b := by
    simp [SimpleGraph.incident, hab]
  have hcd_c : s(c, d) ∈ SimpleGraph.incident G c := by
    simp [SimpleGraph.incident, hcd]
  have hcd_d : s(c, d) ∈ SimpleGraph.incident G d := by
    simp [SimpleGraph.incident, hcd]
  have hcd_a : s(c, d) ∉ SimpleGraph.incident G a := by
    simp only [SimpleGraph.incident, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, Sym2.mem_iff, not_and_or]
    right
    rintro (hac | had)
    · exact hcross (u := a) (by simp) (by simp [hac])
    · exact hcross (u := a) (by simp) (by simp [had])
  have hcd_b : s(c, d) ∉ SimpleGraph.incident G b := by
    simp only [SimpleGraph.incident, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, Sym2.mem_iff, not_and_or]
    right
    rintro (hbc | hbd)
    · exact hcross (u := b) (by simp) (by simp [hbc])
    · exact hcross (u := b) (by simp) (by simp [hbd])
  have hab_c : s(a, b) ∉ SimpleGraph.incident G c := by
    simp only [SimpleGraph.incident, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, Sym2.mem_iff, not_and_or]
    right
    rintro (hca | hcb)
    · exact hcross (u := c) (by simp [hca]) (by simp)
    · exact hcross (u := c) (by simp [hcb]) (by simp)
  have hab_d : s(a, b) ∉ SimpleGraph.incident G d := by
    simp only [SimpleGraph.incident, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, Sym2.mem_iff, not_and_or]
    right
    rintro (hda | hdb)
    · exact hcross (u := d) (by simp [hda]) (by simp)
    · exact hcross (u := d) (by simp [hdb]) (by simp)
  by_cases hza : z = a
  · subst z
    rw [ite_eq_left (by simp)]
    have h128 := incident_deleteEdges_pair_card_of_left G s(a, b) s(c, d) a hab_a hcd_a
    simp [edgePairFourPole, hcubic a] at h128 ⊢
    exact h128
  by_cases hzb : z = b
  · subst z
    rw [ite_eq_left (by simp)]
    have h133 := incident_deleteEdges_pair_card_of_left G s(a, b) s(c, d) b hab_b hcd_b
    simp [edgePairFourPole, hcubic b] at h133 ⊢
    exact h133
  by_cases hzc : z = c
  · subst z
    rw [ite_eq_left (by simp)]
    have h139 := incident_deleteEdges_pair_card_of_left G s(c, d) s(a, b) c hcd_c hab_c
    simp [edgePairFourPole, hcubic c, Set.pair_comm] at h139 ⊢
    exact h139
  by_cases hzd : z = d
  · subst z
    rw [ite_eq_left (by simp)]
    have h144 := incident_deleteEdges_pair_card_of_left G s(c, d) s(a, b) d hcd_d hab_d
    simp [edgePairFourPole, hcubic d, Set.pair_comm] at h144 ⊢
    exact h144
  · rw [ite_eq_right (by simp [hza, hzb, hzc, hzd])]
    have hab_z : s(a, b) ∉ SimpleGraph.incident G z := by
      simp [SimpleGraph.incident, hza, hzb]
    have hcd_z : s(c, d) ∉ SimpleGraph.incident G z := by
      simp [SimpleGraph.incident, hzc, hzd]
    have h151 := incident_deleteEdges_pair_card_of_neither G s(a, b) s(c, d) z hab_z hcd_z
    simp [edgePairFourPole, hcubic z] at h151 ⊢
    exact h151

lemma edgePairFourPole_mem_terminals {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b c d z : V) :
    z ∈ (edgePairFourPole G a b c d).terminals ↔ z ∈ ({a, b, c, d} : Finset V) := by
  rw [FourPole.terminals]
  change z ∈ (Finset.univ.image (fun i : Fin 2 => (edgePairFourPole G a b c d).left i)) ∪
      Finset.univ.image (fun i : Fin 2 => (edgePairFourPole G a b c d).right i) ↔ _
  rw [show (fun i : Fin 2 => (edgePairFourPole G a b c d).left i) =
      (fun i : Fin 2 => match i with | 0 => a | 1 => c) by
        funext i; fin_cases i <;> rfl]
  rw [show (fun i : Fin 2 => (edgePairFourPole G a b c d).right i) =
      (fun i : Fin 2 => match i with | 0 => b | 1 => d) by
        funext i; fin_cases i <;> rfl]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hz
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact Or.inl (by simpa using heq.symm)
      · have : j = 0 := Fin.eq_zero j
        subst j
        exact Or.inr (Or.inr (Or.inl (by simpa using heq.symm)))
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hz
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact Or.inr (Or.inl (by simpa using heq.symm))
      · have : j = 0 := Fin.eq_zero j
        subst j
        exact Or.inr (Or.inr (Or.inr (by simpa using heq.symm)))
  · intro hz
    rcases hz with hza | hzb | hzc | hzd
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hza.symm⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hzb.symm⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hzc.symm⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hzd.symm⟩))

/-- `lem:edge-pair-pole`: deleting two independent edges from a cyclically
four-connected cubic graph of girth at least five gives a cut-admissible
four-pole. -/
theorem edgePairFourPole_wellFormed
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hindependent : ({a, b} : Finset V) ∩ {c, d} = ∅)
    (hcubic : IsCubic G) (_hcc4 : SimpleGraph.CyclicallyAtLeast G 4)
    (_hgirth : 5 <= G.girth) :
    (edgePairFourPole G a b c d).IsWellFormed := by
  dsimp [FourPole.IsWellFormed, edgePairFourPole]
  have hdisj : Disjoint ({a, b} : Finset V) {c, d} :=
    Finset.disjoint_iff_inter_eq_empty.mpr hindependent
  have hcross {u : V} (hleft : u ∈ ({a, b} : Finset V))
      (hright : u ∈ ({c, d} : Finset V)) : False :=
    (Finset.disjoint_left.mp hdisj hleft) hright
  have hac : a ≠ c := fun h => hcross (u := a) (by simp) (by simp [h])
  have had : a ≠ d := fun h => hcross (u := a) (by simp) (by simp [h])
  have hbc : b ≠ c := fun h => hcross (u := b) (by simp) (by simp [h])
  have hbd : b ≠ d := fun h => hcross (u := b) (by simp) (by simp [h])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp_all [hab.ne, hcd.ne]
  · intro z hz
    have hzfour : z ∈ ({a, b, c, d} : Finset V) := by
      exact (edgePairFourPole_mem_terminals G a b c d z).mp hz
    have hcard := edgePairFourPole_incident_card G a b c d z hab hcd hindependent hcubic
    split at hcard
    · exact hcard
    · contradiction

theorem edgePairFourPole_cubicCompletion
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hindependent : ({a, b} : Finset V) ∩ {c, d} = ∅)
    (hcubic : IsCubic G) (_hcc4 : SimpleGraph.CyclicallyAtLeast G 4)
    (_hgirth : 5 <= G.girth) :
    (edgePairFourPole G a b c d).IsCubicCompletion := by
  classical
  dsimp [FourPole.IsCubicCompletion, edgePairFourPole]
  intro z
  split
  · rename_i hz
    have hzV : z ∈ ({a, b, c, d} : Finset V) := by
      simpa [edgePairFourPole, FourPole.terminals, eq_comm, or_assoc, or_left_comm, or_comm] using hz
    have hcard := edgePairFourPole_incident_card G a b c d z hab hcd hindependent hcubic
    rw [ite_eq_left hzV] at hcard
    exact hcard
  · rename_i hz
    have hzV : z ∉ ({a, b, c, d} : Finset V) := by
      intro hzV
      apply hz
      simpa [edgePairFourPole, FourPole.terminals, eq_comm, or_assoc, or_left_comm, or_comm] using hzV
    have hcard := edgePairFourPole_incident_card G a b c d z hab hcd hindependent hcubic
    rw [ite_eq_right hzV] at hcard
    exact hcard

/-- Exact translation of a shore boundary in the edge-pair four-pole back to
the original cubic graph. In particular, restoring the pole edges adds at
most two boundary edges by `boundary_card_le_deleteEdges_add`. -/
theorem edgePairFourPole_boundary_eq
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V) (X : Finset V) :
    SimpleGraph.edgeBoundary (edgePairFourPole G a b c d).graph X =
      SimpleGraph.edgeBoundary G X \ {s(a, b), s(c, d)} := by
  change SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) X = _
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    (boundary_deleteEdges G ({s(a, b), s(c, d)} : Finset (Sym2 V)) X)

lemma no_boundary_le_two_of_cubic_of_cyclicallyAtLeast_four
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hCC4 : SimpleGraph.CyclicallyAtLeast G 4)
    (X : Finset V) (hX : X.Nonempty) (hXcompl : (Finset.univ \ X).Nonempty) :
    3 ≤ (SimpleGraph.edgeBoundary G X).card := by
  by_contra hlt
  push Not at hlt
  have hX_pos : 0 < X.card := Finset.card_pos.mpr hX
  have hXc_pos : 0 < (Finset.univ \ X).card := Finset.card_pos.mpr hXcompl
  have hX_not_acyc : ¬ (G.induce (X : Set V)).IsAcyclic := by
    intro hacyc
    have hle := card_boundary_ge_of_isAcyclic_of_cubic G hC X hX_pos hacyc
    omega
  have hXc_not_acyc : ¬ (G.induce ((Finset.univ \ X : Finset V) : Set V)).IsAcyclic := by
    intro hacyc
    have hle := card_boundary_ge_of_isAcyclic_of_cubic G hC (Finset.univ \ X) hXc_pos hacyc
    rw [boundary_compl] at hle
    omega
  have hcut : SimpleGraph.IsCyclicCut G X := ⟨hX, hXcompl, hX_not_acyc, hXc_not_acyc⟩
  have h4 := hCC4 X hcut
  omega

/-- Deleting two independent edges from a cyclically four-connected cubic
graph leaves the four-pole connected. -/
theorem edgePairFourPole_connected
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V)
    (_hab : G.Adj a b) (_hcd : G.Adj c d)
    (_hindependent : ({a, b} : Finset V) ∩ {c, d} = ∅)
    (hcubic : IsCubic G) (hcc4 : SimpleGraph.CyclicallyAtLeast G 4)
    (_hgirth : 5 <= G.girth) :
    (edgePairFourPole G a b c d).graph.Connected := by
  dsimp [edgePairFourPole]
  let H : SimpleGraph V := G.deleteEdges {s(a, b), s(c, d)}
  refine { preconnected := fun u v => ?_, nonempty := ⟨a⟩ }
  by_contra hnot
  let cComp : H.ConnectedComponent := H.connectedComponentMk u
  let X : Finset V := cComp.supp.toFinset
  have huX : u ∈ X := by
    have h1 : u ∈ cComp.supp := Iff.mpr (ConnectedComponent.mem_supp_iff cComp u) rfl
    exact Set.mem_toFinset.mpr h1
  have hvX : v ∉ X := by
    intro heq
    have heq' : v ∈ cComp.supp := Set.mem_toFinset.mp heq
    have hcon : H.connectedComponentMk v = H.connectedComponentMk u :=
      Iff.mp (ConnectedComponent.mem_supp_iff cComp v) heq'
    exact hnot (ConnectedComponent.exact hcon.symm)
  have hX_nonempty : X.Nonempty := ⟨u, huX⟩
  have hXc_nonempty : (Finset.univ \ X).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩⟩
  have hH_bnd : SimpleGraph.edgeBoundary H X = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    obtain ⟨heH, x, hx, y, hy, hexy⟩ := Finset.mem_filter.mp he
    have hadjH : H.Adj x y := by
      rw [hexy] at heH
      exact edgeFinset_mem_adj H heH
    have hxc : x ∈ cComp.supp := by simpa [X] using hx
    have hyc : y ∈ cComp.supp := (cComp.mem_supp_congr_adj hadjH).mp hxc
    exact hy (by simpa [X] using hyc)
  have hG_bnd_sub : SimpleGraph.edgeBoundary G X ⊆ {s(a, b), s(c, d)} := by
    intro e he
    have he_eq := edgePairFourPole_boundary_eq G a b c d X
    change SimpleGraph.edgeBoundary H X = SimpleGraph.edgeBoundary G X \ {s(a, b), s(c, d)} at he_eq
    rw [hH_bnd] at he_eq
    have : e ∉ SimpleGraph.edgeBoundary G X \ {s(a, b), s(c, d)} := by rw [← he_eq]; exact Finset.notMem_empty e
    simp only [Finset.mem_sdiff, not_and, not_not] at this
    exact this he
  have hG_bnd_card : (SimpleGraph.edgeBoundary G X).card ≤ 2 := by
    have hle := Finset.card_le_card hG_bnd_sub
    have hpair : ({s(a, b), s(c, d)} : Finset (Sym2 V)).card ≤ 2 := Finset.card_insert_le s(a, b) {s(c, d)}
    omega
  have hge3 := no_boundary_le_two_of_cubic_of_cyclicallyAtLeast_four G hcubic hcc4 X hX_nonempty hXc_nonempty
  omega

lemma boundary_card_eq_edgePairFourPole_add_inter
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b c d : V) (X : Finset V) :
    (SimpleGraph.edgeBoundary G X).card = (SimpleGraph.edgeBoundary (edgePairFourPole G a b c d).graph X).card +     (SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V))).card := by
  classical
  have h_del := edgePairFourPole_boundary_eq G a b c d X
  change SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) X =
    SimpleGraph.edgeBoundary G X \ {s(a, b), s(c, d)} at h_del
  change (SimpleGraph.edgeBoundary G X).card =
    (SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) X).card +
      (SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V))).card
  have heq : SimpleGraph.edgeBoundary G X =
      SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) X ∪
        (SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V))) := by
    rw [h_del]
    ext e
    constructor
    · intro he
      by_cases hs : e ∈ ({s(a, b), s(c, d)} : Finset (Sym2 V))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨he, hs⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨he, hs⟩))
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · exact (Finset.mem_sdiff.mp he).1
      · exact (Finset.mem_inter.mp he).1
  have hdisj : Disjoint (SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) X)
      (SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V))) := by
    rw [h_del]
    refine Finset.disjoint_left.mpr ?_
    intro e he1 he2
    exact (Finset.mem_sdiff.mp he1).2 (Finset.mem_inter.mp he2).2
  nth_rw 1 [heq]
  exact Finset.card_union_of_disjoint hdisj

lemma mem_boundary_singleton_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (e : Sym2 V) :
    e ∈ SimpleGraph.edgeBoundary G {z} ↔ e ∈ G.edgeFinset ∧ z ∈ e := by
  constructor
  · intro he
    obtain ⟨heG, u, hu, v, hv, heq⟩ := Finset.mem_filter.mp he
    simp only [Finset.mem_singleton] at hu
    subst u
    refine ⟨heG, ?_⟩
    rw [heq]
    exact Sym2.mem_mk_left z v
  · rintro ⟨heG, hz⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · apply Finset.mem_filter.mpr
        have hadj : G.Adj z v := edgeFinset_mem_adj G heG
        refine ⟨heG, z, Finset.mem_singleton_self z, v, ?_, rfl⟩
        simp only [Finset.mem_singleton]
        exact hadj.ne.symm
      · apply Finset.mem_filter.mpr
        have hadj : G.Adj u z := edgeFinset_mem_adj G heG
        refine ⟨heG, z, Finset.mem_singleton_self z, u, ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_singleton]
        exact hadj.ne

lemma mem_pair_of_mem_boundary_singleton {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z x y : V)
    (he : s(x, y) ∈ SimpleGraph.edgeBoundary G {z}) :
    z ∈ ({x, y} : Finset V) := by
  have hz := ((mem_boundary_singleton_iff G z s(x, y)).mp he).2
  simp only [Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  exact hz

lemma small_boundary_three_isolates_vertex
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hCC4 : SimpleGraph.CyclicallyAtLeast G 4)
    (X : Finset V) (hX : X.Nonempty) (hXc : (Finset.univ \ X).Nonempty)
    (h3 : (SimpleGraph.edgeBoundary G X).card = 3) :
    (∃ z : V, X = {z}) ∨ (∃ z : V, Finset.univ \ X = {z}) := by
  have hnot_cyclic : ¬ (SimpleGraph.cyclicShore G X ∧ SimpleGraph.cyclicShore G (Finset.univ \ X)) := by
    rintro ⟨h1, h2⟩
    have hcut : SimpleGraph.IsCyclicCut G X := ⟨hX, hXc, h1, h2⟩
    have hge4 := hCC4 X hcut
    omega
  have hcases : (G.induce (X : Set V)).IsAcyclic ∨ (G.induce ((Finset.univ \ X : Finset V) : Set V)).IsAcyclic := by
    dsimp [SimpleGraph.cyclicShore] at hnot_cyclic
    push Not at hnot_cyclic
    by_cases hX_cyc : (G.induce (X : Set V)).IsAcyclic
    · exact Or.inl hX_cyc
    · exact Or.inr (hnot_cyclic hX_cyc)
  rcases hcases with hAcyclicX | hAcyclicXc
  · left
    have hPos : 0 < X.card := Finset.card_pos.mpr hX
    have hle := card_boundary_ge_of_isAcyclic_of_cubic G hC X hPos hAcyclicX
    rw [h3] at hle
    have hcard1 : X.card = 1 := by omega
    exact Finset.card_eq_one.mp hcard1
  · right
    have hPos : 0 < (Finset.univ \ X).card := Finset.card_pos.mpr hXc
    have hle := card_boundary_ge_of_isAcyclic_of_cubic G hC (Finset.univ \ X) hPos hAcyclicXc
    rw [boundary_compl, h3] at hle
    have hcard1 : (Finset.univ \ X).card = 1 := by omega
    exact Finset.card_eq_one.mp hcard1

lemma edgePairFourPole_terminals_eq {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b c d : V) :
    (edgePairFourPole G a b c d).terminals = {a, b, c, d} := by
  ext x
  exact edgePairFourPole_mem_terminals G a b c d x

lemma edgePairFourPole_terminals_card {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b c d : V)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hindependent : ({a, b} : Finset V) ∩ {c, d} = ∅) :
    (edgePairFourPole G a b c d).terminals.card = 4 := by
  rw [edgePairFourPole_terminals_eq]
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hcd_ne : c ≠ d := G.ne_of_adj hcd
  have hac : a ≠ c := by
    rintro rfl
    have : a ∈ ({a, b} : Finset V) ∩ {a, d} := by simp
    rw [hindependent] at this
    exact Finset.notMem_empty a this
  have had : a ≠ d := by
    rintro rfl
    have : a ∈ ({a, b} : Finset V) ∩ {c, a} := by simp
    rw [hindependent] at this
    exact Finset.notMem_empty a this
  have hbc : b ≠ c := by
    rintro rfl
    have : b ∈ ({a, b} : Finset V) ∩ {b, d} := by simp
    rw [hindependent] at this
    exact Finset.notMem_empty b this
  have hbd : b ≠ d := by
    rintro rfl
    have : b ∈ ({a, b} : Finset V) ∩ {c, b} := by simp
    rw [hindependent] at this
    exact Finset.notMem_empty b this
  have hcard4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hcd_ne
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hbc, hbd⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab_ne, hac, had⟩
  exact hcard4

/-- No remaining edge can be a bridge after deleting the two independent
source edges.  Restoring the deleted edges would otherwise give a cyclic cut
of size at most three in the source graph. -/
theorem edgePairFourPole_hasNoBridge
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V)
    (_hab : G.Adj a b) (_hcd : G.Adj c d)
    (hindependent : ({a, b} : Finset V) ∩ {c, d} = ∅)
    (hcubic : IsCubic G) (hcc4 : SimpleGraph.CyclicallyAtLeast G 4)
    (_hgirth : 5 <= G.girth) :
    SimpleGraph.HasNoBridge (edgePairFourPole G a b c d).graph := by
  dsimp [edgePairFourPole]
  let H : SimpleGraph V := G.deleteEdges {s(a, b), s(c, d)}
  intro e he hbridge
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.isBridge_iff] at hbridge
    let D : SimpleGraph V := H.deleteEdges {s(u, v)}
    have huv : ¬ D.Reachable u v := hbridge
    let cComp : D.ConnectedComponent := D.connectedComponentMk u
    let X : Finset V := cComp.supp.toFinset
    have huX : u ∈ X := by
      have hu_supp : u ∈ cComp.supp :=
        Iff.mpr (ConnectedComponent.mem_supp_iff cComp u) rfl
      exact Set.mem_toFinset.mpr hu_supp
    have hvX : v ∉ X := by
      intro heq
      have hv_supp : v ∈ cComp.supp := Set.mem_toFinset.mp heq
      have hcon : D.connectedComponentMk v = D.connectedComponentMk u :=
        Iff.mp (ConnectedComponent.mem_supp_iff cComp v) hv_supp
      exact huv (ConnectedComponent.exact hcon.symm)
    have hX_nonempty : X.Nonempty := ⟨u, huX⟩
    have hXc_nonempty : (Finset.univ \ X).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩⟩
    have hD_bnd : SimpleGraph.edgeBoundary D X = ∅ := by
      ext f
      simp only [Finset.notMem_empty, iff_false]
      intro hf
      obtain ⟨hfD, x, hx, y, hy, hfxy⟩ := Finset.mem_filter.mp hf
      have hadjD : D.Adj x y := by rw [hfxy] at hfD; exact edgeFinset_mem_adj D hfD
      have hxc : x ∈ cComp.supp := by simpa [X] using hx
      have hyc : y ∈ cComp.supp := (cComp.mem_supp_congr_adj hadjD).mp hxc
      exact hy (by simpa [X] using hyc)
    have hH_bnd_sub : SimpleGraph.edgeBoundary H X ⊆ {s(u, v)} := by
      intro f hf
      have hf_del := boundary_deleteEdges H ({s(u, v)} : Finset (Sym2 V)) X
      have hdel_eq : SimpleGraph.edgeBoundary D X = SimpleGraph.edgeBoundary H X \ {s(u, v)} := by
        dsimp [D]
        simpa only [Finset.coe_singleton] using hf_del
      rw [hD_bnd] at hdel_eq
      have : f ∉ SimpleGraph.edgeBoundary H X \ {s(u, v)} := by rw [← hdel_eq]; exact Finset.notMem_empty f
      simp only [Finset.mem_sdiff, not_and, not_not] at this
      exact this hf
    have hG_bnd_sub : SimpleGraph.edgeBoundary G X ⊆ {s(a, b), s(c, d), s(u, v)} := by
      intro f hf
      have hdel_eq := edgePairFourPole_boundary_eq G a b c d X
      change SimpleGraph.edgeBoundary H X = SimpleGraph.edgeBoundary G X \ {s(a, b), s(c, d)} at hdel_eq
      by_cases hf_pair : f ∈ ({s(a, b), s(c, d)} : Finset (Sym2 V))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hf_pair ⊢
        rcases hf_pair with rfl | rfl
        · left; rfl
        · right; left; rfl
      · have : f ∈ SimpleGraph.edgeBoundary H X := by
          rw [hdel_eq]
          exact Finset.mem_sdiff.mpr ⟨hf, hf_pair⟩
        have : f ∈ ({s(u, v)} : Finset (Sym2 V)) := hH_bnd_sub this
        replace this := Finset.mem_singleton.mp this
        subst f
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Or.inr trivial)
    have hG_bnd_card : (SimpleGraph.edgeBoundary G X).card ≤ 3 := by
      have hle := Finset.card_le_card hG_bnd_sub
      have htri : ({s(a, b), s(c, d), s(u, v)} : Finset (Sym2 V)).card ≤ 3 := by
        have h1 := Finset.card_insert_le s(a, b) {s(c, d), s(u, v)}
        have h2 := Finset.card_insert_le s(c, d) {s(u, v)}
        have h3 := Finset.card_singleton (s(u, v))
        omega
      omega
    have hge3 := no_boundary_le_two_of_cubic_of_cyclicallyAtLeast_four G hcubic hcc4 X hX_nonempty hXc_nonempty
    have hG_bnd_3 : (SimpleGraph.edgeBoundary G X).card = 3 := by omega
    have hG_bnd_eq : SimpleGraph.edgeBoundary G X = {s(a, b), s(c, d), s(u, v)} := by
      apply Finset.eq_of_subset_of_card_le hG_bnd_sub
      rw [hG_bnd_3]
      have h1 := Finset.card_insert_le s(a, b) {s(c, d), s(u, v)}
      have h2 := Finset.card_insert_le s(c, d) {s(u, v)}
      have h3 := Finset.card_singleton (s(u, v))
      omega
    have hab_in : s(a, b) ∈ SimpleGraph.edgeBoundary G X := by rw [hG_bnd_eq]; simp
    have hcd_in : s(c, d) ∈ SimpleGraph.edgeBoundary G X := by rw [hG_bnd_eq]; simp
    have hcases := small_boundary_three_isolates_vertex G hcubic hcc4 X hX_nonempty hXc_nonempty hG_bnd_3
    rcases hcases with ⟨z, hz⟩ | ⟨z, hz⟩
    · have hab_in' : s(a, b) ∈ SimpleGraph.edgeBoundary G {z} := by rw [hz] at hab_in; exact hab_in
      have hcd_in' : s(c, d) ∈ SimpleGraph.edgeBoundary G {z} := by rw [hz] at hcd_in; exact hcd_in
      have hza := mem_pair_of_mem_boundary_singleton G z a b hab_in'
      have hzc := mem_pair_of_mem_boundary_singleton G z c d hcd_in'
      have hz_inter : z ∈ ({a, b} : Finset V) ∩ {c, d} := Finset.mem_inter.mpr ⟨hza, hzc⟩
      rw [hindependent] at hz_inter
      exact Finset.notMem_empty z hz_inter
    · have hab_in' : s(a, b) ∈ SimpleGraph.edgeBoundary G {z} := by
        rw [← hz, boundary_compl]
        exact hab_in
      have hcd_in' : s(c, d) ∈ SimpleGraph.edgeBoundary G {z} := by
        rw [← hz, boundary_compl]
        exact hcd_in
      have hza := mem_pair_of_mem_boundary_singleton G z a b hab_in'
      have hzc := mem_pair_of_mem_boundary_singleton G z c d hcd_in'
      have hz_inter : z ∈ ({a, b} : Finset V) ∩ {c, d} := Finset.mem_inter.mpr ⟨hza, hzc⟩
      rw [hindependent] at hz_inter
      exact Finset.notMem_empty z hz_inter

/-- A two-edge cut of the deleted-edge pole either isolates one terminal or
separates the four terminals two-two. -/
theorem edgePairFourPole_twoCut_classification
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hindependent : ({a, b} : Finset V) ∩ {c, d} = ∅)
    (hcubic : IsCubic G) (hcc4 : SimpleGraph.CyclicallyAtLeast G 4)
    (_hgirth : 5 <= G.girth) (X : Finset V)
    (hcard : (SimpleGraph.edgeBoundary (edgePairFourPole G a b c d).graph X).card = 2) :
    (edgePairFourPole G a b c d).CutIsolatesTerminal X ∨
      (edgePairFourPole G a b c d).CutSplitsTerminalsTwoTwo X := by
  let Q := edgePairFourPole G a b c d
  have hX_nonempty : X.Nonempty := by
    by_contra h_empty
    have : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp h_empty
    subst this
    have hzero : SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) ∅ = ∅ := by
      ext e
      simp [SimpleGraph.edgeBoundary]
    change (SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) ∅).card = 2 at hcard
    rw [hzero] at hcard
    simp at hcard
  have hXc_nonempty : (Finset.univ \ X).Nonempty := by
    by_contra h_empty
    have h_sdiff : Finset.univ \ X = ∅ := Finset.not_nonempty_iff_eq_empty.mp h_empty
    have hX_univ : X = Finset.univ := by
      ext x
      constructor
      · intro _; exact Finset.mem_univ x
      · intro _
        by_contra hx
        have : x ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        rw [h_sdiff] at this; exact Finset.notMem_empty x this
    rw [hX_univ] at hcard
    have hzero : SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) Finset.univ = ∅ := by
      ext e
      simp [SimpleGraph.edgeBoundary]
    change (SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) Finset.univ).card = 2 at hcard
    rw [hzero] at hcard
    simp at hcard
  have hsum : (SimpleGraph.edgeBoundary G X).card = 2 + (SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V))).card := by
    have hsplit := boundary_card_eq_edgePairFourPole_add_inter G a b c d X
    rw [hcard] at hsplit
    exact hsplit
  have hge3 := no_boundary_le_two_of_cubic_of_cyclicallyAtLeast_four G hcubic hcc4 X hX_nonempty hXc_nonempty
  have hinter_pos : 1 ≤ (SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V))).card := by omega
  have hinter_le : (SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V))).card ≤ 2 := by
    have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := SimpleGraph.edgeBoundary G X) (s₂ := {s(a, b), s(c, d)}))
    have hD2 : ({s(a, b), s(c, d)} : Finset (Sym2 V)).card ≤ 2 := by
      have h1 := Finset.card_insert_le s(a, b) {s(c, d)}
      have h2 := Finset.card_singleton (s(c, d))
      omega
    exact hle.trans hD2
  by_cases hcase1 : (SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V))).card = 1
  · left
    have hG_bnd_3 : (SimpleGraph.edgeBoundary G X).card = 3 := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V))).card)
    have he_inter := Finset.mem_inter.mp he
    have he_D : e ∈ ({s(a, b), s(c, d)} : Finset (Sym2 V)) := he_inter.2
    have he_bnd : e ∈ SimpleGraph.edgeBoundary G X := he_inter.1
    have hcases := small_boundary_three_isolates_vertex G hcubic hcc4 X hX_nonempty hXc_nonempty hG_bnd_3
    rcases hcases with ⟨z, hz⟩ | ⟨z, hz⟩
    · refine ⟨z, ?_, Or.inl hz⟩
      rw [edgePairFourPole_terminals_eq]
      change z ∈ ({a, b, c, d} : Finset V)
      have he_bnd' : e ∈ SimpleGraph.edgeBoundary G {z} := by rw [hz] at he_bnd; exact he_bnd
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_D
      rcases he_D with rfl | rfl
      · have := mem_pair_of_mem_boundary_singleton G z a b he_bnd'
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp
      · have := mem_pair_of_mem_boundary_singleton G z c d he_bnd'
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp
    · refine ⟨z, ?_, Or.inr hz⟩
      rw [edgePairFourPole_terminals_eq]
      change z ∈ ({a, b, c, d} : Finset V)
      have he_bnd' : e ∈ SimpleGraph.edgeBoundary G {z} := by
        rw [← hz, boundary_compl]
        exact he_bnd
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_D
      rcases he_D with rfl | rfl
      · have := mem_pair_of_mem_boundary_singleton G z a b he_bnd'
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp
      · have := mem_pair_of_mem_boundary_singleton G z c d he_bnd'
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp
  · right
    have hcase2 : (SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V))).card = 2 := by omega
    have h_eq : (SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V))) = {s(a, b), s(c, d)} := by
      apply Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := SimpleGraph.edgeBoundary G X) (s₂ := {s(a, b), s(c, d)}))
      rw [hcase2]
      have h1 := Finset.card_insert_le s(a, b) {s(c, d)}
      have h2 := Finset.card_singleton (s(c, d))
      omega
    have hab_bnd : s(a, b) ∈ SimpleGraph.edgeBoundary G X := by
      have : s(a, b) ∈ SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V)) := by
        rw [h_eq]; simp
      exact (Finset.mem_inter.mp this).1
    have hcd_bnd : s(c, d) ∈ SimpleGraph.edgeBoundary G X := by
      have : s(c, d) ∈ SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V)) := by
        rw [h_eq]; simp
      exact (Finset.mem_inter.mp this).1
    obtain ⟨_, u, hu, v, hv, heq⟩ := Finset.mem_filter.mp hab_bnd
    have hab_split : (a ∈ X ∧ b ∉ X) ∨ (b ∈ X ∧ a ∉ X) := by
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
    obtain ⟨_, u2, hu2, v2, hv2, heq2⟩ := Finset.mem_filter.mp hcd_bnd
    have hcd_split : (c ∈ X ∧ d ∉ X) ∨ (d ∈ X ∧ c ∉ X) := by
      simp only [Sym2.eq_iff] at heq2
      rcases heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu2, hv2⟩
      · exact Or.inr ⟨hu2, hv2⟩
    have hab_card : (X ∩ ({a, b} : Finset V)).card = 1 := by
      rcases hab_split with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · have : X ∩ ({a, b} : Finset V) = {a} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩; exact rfl; exact False.elim (hb hx)
          · rintro rfl; exact ⟨ha, Or.inl rfl⟩
        rw [this, Finset.card_singleton]
      · have : X ∩ ({a, b} : Finset V) = {b} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩; exact False.elim (ha hx); exact rfl
          · rintro rfl; exact ⟨hb, Or.inr rfl⟩
        rw [this, Finset.card_singleton]
    have hcd_card : (X ∩ ({c, d} : Finset V)).card = 1 := by
      rcases hcd_split with ⟨hc, hd⟩ | ⟨hd, hc⟩
      · have : X ∩ ({c, d} : Finset V) = {c} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩; exact rfl; exact False.elim (hd hx)
          · rintro rfl; exact ⟨hc, Or.inl rfl⟩
        rw [this, Finset.card_singleton]
      · have : X ∩ ({c, d} : Finset V) = {d} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩; exact False.elim (hc hx); exact rfl
          · rintro rfl; exact ⟨hd, Or.inr rfl⟩
        rw [this, Finset.card_singleton]
    dsimp [FourPole.CutSplitsTerminalsTwoTwo]
    rw [edgePairFourPole_terminals_eq]
    change (X ∩ ({a, b, c, d} : Finset V)).card = 2
    have hinter_distrib : X ∩ ({a, b, c, d} : Finset V) = (X ∩ {a, b}) ∪ (X ∩ {c, d}) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
        · exact Or.inl ⟨hx, Or.inl rfl⟩
        · exact Or.inl ⟨hx, Or.inr rfl⟩
        · exact Or.inr ⟨hx, Or.inl rfl⟩
        · exact Or.inr ⟨hx, Or.inr rfl⟩
      · rintro (⟨hx, rfl | rfl⟩ | ⟨hx, rfl | rfl⟩)
        · exact ⟨hx, Or.inl rfl⟩
        · exact ⟨hx, Or.inr (Or.inl rfl)⟩
        · exact ⟨hx, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hx, Or.inr (Or.inr (Or.inr rfl))⟩
    have hdisj : Disjoint (X ∩ ({a, b} : Finset V)) (X ∩ {c, d}) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      ext x
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, h1⟩, _, h2⟩
      have : x ∈ ({a, b} : Finset V) ∩ {c, d} := Finset.mem_inter.mpr ⟨h1, h2⟩
      rw [hindependent] at this
      exact Finset.notMem_empty x this
    rw [hinter_distrib, Finset.card_union_of_disjoint hdisj, hab_card, hcd_card]

/-- A three-edge cut with all terminals on one side is the star of one
nonterminal vertex on the opposite side. -/
theorem edgePairFourPole_threeCut_classification
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hindependent : ({a, b} : Finset V) ∩ {c, d} = ∅)
    (hcubic : IsCubic G) (hcc4 : SimpleGraph.CyclicallyAtLeast G 4)
    (_hgirth : 5 <= G.girth) (X : Finset V)
    (hcard : (SimpleGraph.edgeBoundary (edgePairFourPole G a b c d).graph X).card = 3)
    (hterminals : (edgePairFourPole G a b c d).terminals ⊆ X ∨
      (edgePairFourPole G a b c d).terminals ⊆ Finset.univ \ X) :
    (edgePairFourPole G a b c d).CutIsolatesNonterminalOppositeAllTerminals X := by
  let Q := edgePairFourPole G a b c d
  have h4terms : (edgePairFourPole G a b c d).terminals.card = 4 := edgePairFourPole_terminals_card G a b c d hab hcd hindependent
  have h4V : ({a, b, c, d} : Finset V).card = 4 := by
    calc
      _ = (edgePairFourPole G a b c d).terminals.card :=
        congrArg Finset.card (edgePairFourPole_terminals_eq G a b c d).symm
      _ = 4 := h4terms
  have hX_nonempty : X.Nonempty := by
    by_contra h_empty
    have : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp h_empty
    subst this
    have hzero : SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) ∅ = ∅ := by
      ext e
      simp [SimpleGraph.edgeBoundary]
    change (SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) ∅).card = 3 at hcard
    rw [hzero] at hcard
    simp at hcard
  have hXc_nonempty : (Finset.univ \ X).Nonempty := by
    by_contra h_empty
    have h_sdiff : Finset.univ \ X = ∅ := Finset.not_nonempty_iff_eq_empty.mp h_empty
    have hX_univ : X = Finset.univ := by
      ext x
      constructor
      · intro _; exact Finset.mem_univ x
      · intro _
        by_contra hx
        have : x ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        rw [h_sdiff] at this; exact Finset.notMem_empty x this
    rw [hX_univ] at hcard
    have hzero : SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) Finset.univ = ∅ := by
      ext e
      simp [SimpleGraph.edgeBoundary]
    change (SimpleGraph.edgeBoundary (G.deleteEdges {s(a, b), s(c, d)}) Finset.univ).card = 3 at hcard
    rw [hzero] at hcard
    simp at hcard
  rcases hterminals with hT_orig | hT_orig
  · have hT_sub_X : ({a, b, c, d} : Finset V) ⊆ X := by
      intro z hz
      exact hT_orig ((edgePairFourPole_mem_terminals G a b c d z).mpr hz)
    have hab_not_bnd : s(a, b) ∉ SimpleGraph.edgeBoundary G X := by
      have ha : a ∈ X := hT_sub_X (by simp)
      have hb : b ∈ X := hT_sub_X (by simp)
      intro hbnd
      obtain ⟨_, u, hu, v, hv, heq⟩ := Finset.mem_filter.mp hbnd
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv hb
      · exact hv ha
    have hcd_not_bnd : s(c, d) ∉ SimpleGraph.edgeBoundary G X := by
      have hc : c ∈ X := hT_sub_X (by simp)
      have hd : d ∈ X := hT_sub_X (by simp)
      intro hbnd
      obtain ⟨_, u, hu, v, hv, heq⟩ := Finset.mem_filter.mp hbnd
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv hd
      · exact hv hc
    have hinter_empty : SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V)) = ∅ := by
      ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro he (rfl | rfl)
      · exact hab_not_bnd he
      · exact hcd_not_bnd he
    have hG_bnd_3 : (SimpleGraph.edgeBoundary G X).card = 3 := by
      have hsplit := boundary_card_eq_edgePairFourPole_add_inter G a b c d X
      rw [hcard, hinter_empty, Finset.card_empty, add_zero] at hsplit
      exact hsplit
    have hcases := small_boundary_three_isolates_vertex G hcubic hcc4 X hX_nonempty hXc_nonempty hG_bnd_3
    left
    refine ⟨hT_orig, ?_⟩
    rcases hcases with ⟨z, hz⟩ | ⟨z, hz⟩
    · have hle_card := Finset.card_le_card hT_sub_X
      rw [hz, Finset.card_singleton] at hle_card
      omega
    · refine ⟨z, ?_, hz⟩
      intro hz_in
      have hz_in_X : z ∈ X := hT_orig hz_in
      have hz_in_Xc : z ∈ Finset.univ \ X := by rw [hz]; exact Finset.mem_singleton_self z
      have : z ∉ X := (Finset.mem_sdiff.mp hz_in_Xc).2
      exact this hz_in_X
  · have hT_sub_Xc : ({a, b, c, d} : Finset V) ⊆ Finset.univ \ X := by
      intro z hz
      exact hT_orig ((edgePairFourPole_mem_terminals G a b c d z).mpr hz)
    have hab_not_bnd : s(a, b) ∉ SimpleGraph.edgeBoundary G X := by
      have ha : a ∉ X := (Finset.mem_sdiff.mp (hT_sub_Xc (by simp))).2
      have hb : b ∉ X := (Finset.mem_sdiff.mp (hT_sub_Xc (by simp))).2
      intro hbnd
      obtain ⟨_, u, hu, v, hv, heq⟩ := Finset.mem_filter.mp hbnd
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha hu
      · exact hb hu
    have hcd_not_bnd : s(c, d) ∉ SimpleGraph.edgeBoundary G X := by
      have hc : c ∉ X := (Finset.mem_sdiff.mp (hT_sub_Xc (by simp))).2
      have hd : d ∉ X := (Finset.mem_sdiff.mp (hT_sub_Xc (by simp))).2
      intro hbnd
      obtain ⟨_, u, hu, v, hv, heq⟩ := Finset.mem_filter.mp hbnd
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc hu
      · exact hd hu
    have hinter_empty : SimpleGraph.edgeBoundary G X ∩ ({s(a, b), s(c, d)} : Finset (Sym2 V)) = ∅ := by
      ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro he (rfl | rfl)
      · exact hab_not_bnd he
      · exact hcd_not_bnd he
    have hG_bnd_3 : (SimpleGraph.edgeBoundary G X).card = 3 := by
      have hsplit := boundary_card_eq_edgePairFourPole_add_inter G a b c d X
      rw [hcard, hinter_empty, Finset.card_empty, add_zero] at hsplit
      exact hsplit
    have hcases := small_boundary_three_isolates_vertex G hcubic hcc4 X hX_nonempty hXc_nonempty hG_bnd_3
    right
    refine ⟨hT_orig, ?_⟩
    rcases hcases with ⟨z, hz⟩ | ⟨z, hz⟩
    · refine ⟨z, ?_, hz⟩
      intro hz_in
      have hz_in_Xc : z ∈ Finset.univ \ X := hT_orig hz_in
      have hz_in_X : z ∈ X := by rw [hz]; exact Finset.mem_singleton_self z
      have : z ∉ X := (Finset.mem_sdiff.mp hz_in_Xc).2
      exact this hz_in_X
    · have hle_card := Finset.card_le_card hT_sub_Xc
      rw [hz, Finset.card_singleton] at hle_card
      omega

/-- The genuinely nonlocal part of `lem:edge-pair-pole`: connectivity,
bridgelessness, and the two small-cut classifications after deleting the two
independent edges. Girth is deliberately absent: it follows from edge
deletion once this core supplies bridgelessness. -/
theorem edgePairFourPole_globalCutCore
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hindependent : ({a, b} : Finset V) ∩ {c, d} = ∅)
    (hcubic : IsCubic G) (hcc4 : SimpleGraph.CyclicallyAtLeast G 4)
    (hgirth : 5 <= G.girth) :
    let Q := edgePairFourPole G a b c d
    Q.graph.Connected ∧
      SimpleGraph.HasNoBridge Q.graph ∧
      (∀ X : Finset Q.Vertex, (SimpleGraph.edgeBoundary Q.graph X).card = 2 ->
        Q.CutIsolatesTerminal X ∨ Q.CutSplitsTerminalsTwoTwo X) ∧
      ∀ X : Finset Q.Vertex, (SimpleGraph.edgeBoundary Q.graph X).card = 3 ->
        (Q.terminals ⊆ X ∨ Q.terminals ⊆ Finset.univ \ X) ->
          Q.CutIsolatesNonterminalOppositeAllTerminals X := by
  dsimp only
  refine ⟨edgePairFourPole_connected G a b c d hab hcd hindependent hcubic hcc4 hgirth,
    edgePairFourPole_hasNoBridge G a b c d hab hcd hindependent hcubic hcc4 hgirth,
    ?_, ?_⟩
  · intro X hcard
    exact edgePairFourPole_twoCut_classification G a b c d hab hcd
      hindependent hcubic hcc4 hgirth X hcard
  · intro X hcard hterminals
    exact edgePairFourPole_threeCut_classification G a b c d hab hcd
      hindependent hcubic hcc4 hgirth X hcard hterminals

/-- Deleting the two independent edges does not decrease girth. The
nonacyclicity side condition of `girth_anti` is discharged from the local
terminal degree and the bridgelessness supplied by the global cut core. -/
theorem edgePairFourPole_girth_lower
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hindependent : ({a, b} : Finset V) ∩ {c, d} = ∅)
    (hcubic : IsCubic G) (hcc4 : SimpleGraph.CyclicallyAtLeast G 4)
    (hgirth : 5 <= G.girth)
    (hbridgeless : SimpleGraph.HasNoBridge (edgePairFourPole G a b c d).graph) :
    5 <= (edgePairFourPole G a b c d).graph.girth := by
  classical
  let Q := edgePairFourPole G a b c d
  have hwell := edgePairFourPole_wellFormed G a b c d hab hcd
    hindependent hcubic hcc4 hgirth
  have ha_terminal : a ∈ Q.terminals := by
    change a ∈ (edgePairFourPole G a b c d).terminals
    exact (edgePairFourPole_mem_terminals G a b c d a).mpr (by simp)
  have hinc_card : (SimpleGraph.incident Q.graph a).card = 2 :=
    hwell.2.2.2 a ha_terminal
  have hinc_nonempty : (SimpleGraph.incident Q.graph a).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨e, he_incident⟩ := hinc_nonempty
  have he_edge : e ∈ Q.graph.edgeFinset := by
    have he_incident' := he_incident
    simp only [SimpleGraph.incident, Finset.mem_filter] at he_incident'
    exact he_incident'.1
  have hnot_acyclic : ¬ Q.graph.IsAcyclic :=
    not_isAcyclic_of_hasNoBridge_of_mem_edgeFinset Q.graph hbridgeless he_edge
  exact hgirth.trans (SimpleGraph.girth_anti (G.deleteEdges_le _) hnot_acyclic)

/-- All structural fields needed from an edge-pair four-pole. The proof is
now a routine assembly around the single hard cut-classification core. -/
theorem edgePairFourPole_globalCutProperties
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hindependent : ({a, b} : Finset V) ∩ {c, d} = ∅)
    (hcubic : IsCubic G) (hcc4 : SimpleGraph.CyclicallyAtLeast G 4)
    (hgirth : 5 <= G.girth) :
    let Q := edgePairFourPole G a b c d
    Q.graph.Connected ∧
      5 <= Q.graph.girth ∧
      SimpleGraph.HasNoBridge Q.graph ∧
      (∀ X : Finset Q.Vertex, (SimpleGraph.edgeBoundary Q.graph X).card = 2 ->
        Q.CutIsolatesTerminal X ∨ Q.CutSplitsTerminalsTwoTwo X) ∧
      ∀ X : Finset Q.Vertex, (SimpleGraph.edgeBoundary Q.graph X).card = 3 ->
        (Q.terminals ⊆ X ∨ Q.terminals ⊆ Finset.univ \ X) ->
          Q.CutIsolatesNonterminalOppositeAllTerminals X := by
  have hcore := edgePairFourPole_globalCutCore G a b c d hab hcd
    hindependent hcubic hcc4 hgirth
  exact ⟨hcore.1,
    edgePairFourPole_girth_lower G a b c d hab hcd hindependent hcubic hcc4
      hgirth hcore.2.1,
    hcore.2.1, hcore.2.2.1, hcore.2.2.2⟩

theorem edgePairPole_cutAdmissible
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hindependent : ({a, b} : Finset V) ∩ {c, d} = ∅)
    (hcubic : IsCubic G) (hcc4 : SimpleGraph.CyclicallyAtLeast G 4)
    (hgirth : 5 <= G.girth) :
    CutAdmissibleFourPole (edgePairFourPole G a b c d) := by
  have hglobal := edgePairFourPole_globalCutProperties G a b c d hab hcd
    hindependent hcubic hcc4 hgirth
  exact ⟨edgePairFourPole_wellFormed G a b c d hab hcd hindependent hcubic hcc4 hgirth,
    edgePairFourPole_cubicCompletion G a b c d hab hcd hindependent hcubic hcc4 hgirth,
    hglobal.1, hglobal.2.1, hglobal.2.2.1, hglobal.2.2.2.1,
    hglobal.2.2.2.2⟩

end SnarkBounds
