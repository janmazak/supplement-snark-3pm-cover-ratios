module

public import SnarkBounds.CC4SevenQCutAdmissible
public import SnarkBounds.CC4NPoleFacts
public import SnarkBounds.BridgelessPerfectMatching

@[expose] public section

namespace SnarkBounds

open SimpleGraph Finset

/-- The graph links crossing a vertex set, together with the dangling edges
whose end-vertices lie in the set. -/
def fourPolePaperBoundary (Q : FourPole) (X : Finset Q.Vertex) : Nat :=
  (Q.graph.edgeBoundary X).card + (X ∩ Q.terminals).card

/-- Every set of at least two vertices has at least four boundary edges,
counting both crossing links and incident dangling edges. -/
def FourPole.HasPaperBoundaryBound (Q : FourPole) : Prop :=
  ∀ X : Finset Q.Vertex, 2 ≤ X.card → 4 ≤ fourPolePaperBoundary Q X

theorem fourPole_paperBoundaryBound_of_cutAdmissible (Q : FourPole)
    (h : CutAdmissibleFourPole Q) (hterm : Q.terminals.card = 4) :
    Q.HasPaperBoundaryBound := by
  intro X hX
  by_cases hfull : X = Finset.univ
  · subst X
    simp [fourPolePaperBoundary, hterm]
  have hXne : X.Nonempty := by
    by_contra hn
    simp only [Finset.not_nonempty_iff_eq_empty] at hn
    simp [hn] at hX
  have hXc : (Finset.univ \ X).Nonempty := by
    by_contra hn
    have hEq : Finset.univ \ X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have : X = Finset.univ := by
      ext x
      by_cases hx : x ∈ X <;> simp_all
    exact hfull this
  rcases h with ⟨_, _, hconn, _, hbridge, hcut2, hcut3⟩
  have hcutge2 := SnarkBounds.two_le_edgeBoundary_card Q.graph hconn hbridge hXne hXc
  let b := (Q.graph.edgeBoundary X).card
  let t := (X ∩ Q.terminals).card
  have hbdef : b = (Q.graph.edgeBoundary X).card := rfl
  have htdef : t = (X ∩ Q.terminals).card := rfl
  have hbge2 : 2 ≤ b := by simpa [b] using hcutge2
  by_contra hn
  have hlt : b + t < 4 := by simpa [fourPolePaperBoundary, b, t] using hn
  have hb_cases : b = 2 ∨ b = 3 := by omega
  rcases hb_cases with hb | hb
  · have hclass := hcut2 X (by simpa [b] using hb)
    rcases hclass with hiso | hsplit
    · obtain ⟨z, hzT, hXz | hXcz⟩ := hiso
      · have : X.card = 1 := by rw [hXz]; simp
        omega
      · have hXeq : X = Finset.univ \ {z} := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hy hyz
            subst y
            have hzXc : z ∈ Finset.univ \ X := by rw [hXcz]; simp
            exact (Finset.mem_sdiff.mp hzXc).2 hy
          · intro hy
            by_contra hyX
            have hyXc : y ∈ Finset.univ \ X := Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, hyX⟩
            rw [hXcz] at hyXc
            exact hy (Finset.mem_singleton.mp hyXc)
        have htval : t = 3 := by
          rw [htdef, hXeq]
          rw [show (Finset.univ \ {z}) ∩ Q.terminals = Q.terminals.erase z by
            ext y
            simp [Finset.mem_sdiff, Finset.mem_erase]]
          simp [hterm, hzT]
        omega
    · have htc : (X ∩ Q.terminals).card = 2 := hsplit
      omega
  · have htermSide : Q.terminals ⊆ Finset.univ \ X := by
      have htzero : (X ∩ Q.terminals).card = 0 := by omega
      rw [Finset.card_eq_zero] at htzero
      intro z hz
      have hznot : z ∉ X := by
        intro hzX
        have : z ∈ X ∩ Q.terminals := Finset.mem_inter.mpr ⟨hzX, hz⟩
        rw [htzero] at this
        simp at this
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hznot⟩
    have hclass := hcut3 X (by simpa [b] using hb) (Or.inr htermSide)
    rcases hclass with hleft | hright
    · rcases hleft with ⟨hT_X, z, _, _⟩
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < Q.terminals.card)
      have hzX := hT_X hz
      have hzcomp : z ∈ Finset.univ \ X := htermSide hz
      exact (Finset.mem_sdiff.mp hzcomp).2 hzX
    · rcases hright with ⟨_, z, _, hXz⟩
      have : X.card = 1 := by rw [hXz]; simp
      omega

/-- Two edge-disjoint paths between the connectors, using both end-vertices
at each connector. The paper's dangling edges are represented here by their
end-vertices `left i` and `right i`; choosing both indices at each side records
the use of both dangling edges there. -/
def FourPole.HasTwoConnectorPaths (Q : FourPole) : Prop :=
  ∃ i j k l : Fin 2, i ≠ j ∧ k ≠ l ∧
    ∃ p : Q.graph.Walk (Q.left i) (Q.right k),
    ∃ q : Q.graph.Walk (Q.left j) (Q.right l),
      p.IsPath ∧ q.IsPath ∧ Disjoint p.edges.toFinset q.edges.toFinset

namespace CC4PaperAdmissibility

private def qPathLeft : cc4SevenQPole.graph.Walk (2 : Fin 32) 20 :=
  Walk.cons (u := 2) (v := 4) (by decide)
    (Walk.cons (u := 4) (v := 10) (by decide)
        (Walk.cons (u := 10) (v := 11) (by decide)
          (Walk.cons (u := 11) (v := 1) (by decide)
            (Walk.cons (u := 1) (v := 20) (by decide) Walk.nil))))

private def qPathRight : cc4SevenQPole.graph.Walk (9 : Fin 32) 30 := by
  exact Walk.cons (u := 9) (v := 27) (by decide)
    (Walk.cons (u := 27) (v := 29) (by decide)
      (Walk.cons (u := 29) (v := 31) (by decide)
        (Walk.cons (u := 31) (v := 30) (by decide) Walk.nil)))

private theorem qPaths_disjoint :
    Disjoint qPathLeft.edges.toFinset qPathRight.edges.toFinset := by
  decide +kernel

private theorem qPathLeft_isPath : qPathLeft.IsPath := by
  apply Walk.IsPath.mk'
  simp [qPathLeft, Walk.support]

private theorem qPathRight_isPath : qPathRight.IsPath := by
  apply Walk.IsPath.mk'
  simp [qPathRight, Walk.support]

theorem q_twoConnectorPaths : cc4SevenQPole.HasTwoConnectorPaths := by
  refine ⟨0, 1, 0, 1, by decide, by decide, qPathLeft, qPathRight, ?_, ?_, ?_⟩
  · exact qPathLeft_isPath
  · exact qPathRight_isPath
  exact qPaths_disjoint

private def nPathLeft : cc4NPole.graph.Walk (2 : Fin 8) 0 :=
  Walk.cons (u := 2) (v := 1) (by decide) (Walk.cons (u := 1) (v := 0) (by decide) Walk.nil)

private def nPathRight : cc4NPole.graph.Walk (3 : Fin 8) 4 :=
  Walk.cons (u := 3) (v := 6) (by decide)
    (Walk.cons (u := 6) (v := 4) (by decide) Walk.nil)

private theorem nPaths_disjoint :
    Disjoint nPathLeft.edges.toFinset nPathRight.edges.toFinset := by
  decide +kernel

private theorem nPathLeft_isPath : nPathLeft.IsPath := by
  apply Walk.IsPath.mk'
  simp [nPathLeft, Walk.support]

private theorem nPathRight_isPath : nPathRight.IsPath := by
  apply Walk.IsPath.mk'
  simp [nPathRight, Walk.support]

theorem n_twoConnectorPaths : cc4NPole.HasTwoConnectorPaths := by
  refine ⟨0, 1, 0, 1, by decide, by decide, nPathLeft, nPathRight, ?_, ?_, ?_⟩
  · exact nPathLeft_isPath
  · exact nPathRight_isPath
  exact nPaths_disjoint

theorem q_paperBoundaryBound : cc4SevenQPole.HasPaperBoundaryBound := by
  apply fourPole_paperBoundaryBound_of_cutAdmissible cc4SevenQPole
    SnarkBounds.cc4SevenQ_cutAdmissible
  decide

theorem n_paperBoundaryBound : cc4NPole.HasPaperBoundaryBound := by
  apply fourPole_paperBoundaryBound_of_cutAdmissible cc4NPole
    cc4NPole_cutAdmissible
  decide

theorem q_admissible : AdmissibleFourPole cc4SevenQPole := by
  exact cc4SevenLetter_admissible SnarkBounds.cc4SevenOpenQCutAdmissible_proved .Q

theorem n_admissible : AdmissibleFourPole cc4NPole := by
  exact cc4SevenLetter_admissible SnarkBounds.cc4SevenOpenQCutAdmissible_proved .N

theorem q_lemma15 : AdmissibleFourPole cc4SevenQPole ∧
    cc4SevenQPole.HasPaperBoundaryBound ∧ cc4SevenQPole.HasTwoConnectorPaths :=
  ⟨q_admissible, q_paperBoundaryBound, q_twoConnectorPaths⟩

theorem n_lemma15 : AdmissibleFourPole cc4NPole ∧
    cc4NPole.HasPaperBoundaryBound ∧ cc4NPole.HasTwoConnectorPaths :=
  ⟨n_admissible, n_paperBoundaryBound, n_twoConnectorPaths⟩

end CC4PaperAdmissibility

end SnarkBounds
