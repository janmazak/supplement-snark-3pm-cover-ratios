import SnarkBounds.DefectRatio.CC5Interval
import SnarkBounds.DefectRatio.CC6Final
import SnarkBounds.CC4SevenAssembly
import SnarkBounds.PrismSubstitution.CC3GirthFive

/-!
# Main theorem (`thm:main` of `defect_ratio.tex`)

Every rational in `[4/5, 1)`, `[7/8, 1)`, `[25/27, 1)` and `[58/59, 1)` is realized as `m_3(G)` by
infinitely many cubic graphs of cyclic connectivity exactly `3`, `4`, `5` and `6`, respectively.
The graph classes also carry the girth clauses of the paper: girth `5` for cyclic connectivity
`3`, `4`, `5` and girth `6` for cyclic connectivity `6`.

Each clause is taken from the existing unconditional interval theorem for its connectivity:
- `k = 3`: `SnarkBounds.PrismSubstitution.cc3_petersen_interval_girth_five` (Petersen seed);
- `k = 4`: `SnarkBounds.cc4Seven_interval` (explicit family `cc4SevenFamilyGraph`);
- `k = 5`: `SnarkBounds.DefectRatio.cc5_interval_realizes`;
- `k = 6`: `SnarkBounds.DefectRatio.cc6_paperInterval_final`.
-/

namespace SnarkBounds.DefectRatio

open SimpleGraph

/-- Helper for `k = 4`: a family over `t >= 3` with the growth clause gives infinitely many
realizations, because the vertex count grows by at least one at each step. -/
theorem cc4_realizes_of_family (p q x y : Nat)
    (hfam : ∀ t : Nat, 3 ≤ t → IsCubic (SnarkBounds.cc4SevenFamilyGraph x y t) ∧
      SnarkBounds.CyclicallyExactly (SnarkBounds.cc4SevenFamilyGraph x y t) 4 ∧
      (SnarkBounds.cc4SevenFamilyGraph x y t).girth = 5 ∧
      CoverageRatioEq (SnarkBounds.cc4SevenFamilyGraph x y t) p q ∧
      ∀ t' : Nat, t < t' →
        Fintype.card (SnarkBounds.CC4SevenFamilyVertex x y t) <
          Fintype.card (SnarkBounds.CC4SevenFamilyVertex x y t')) :
    RealizesRatioInfinitelyOften (fun G => G.girth = 5 ∧ G.CyclicallyExactly 4) p q := by
  have hgrow : ∀ k : Nat, k ≤ Fintype.card (SnarkBounds.CC4SevenFamilyVertex x y (3 + k)) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h := (hfam (3 + k) (by omega)).2.2.2.2 (3 + (k + 1)) (by omega)
      omega
  intro N
  have hN : N < Fintype.card (SnarkBounds.CC4SevenFamilyVertex x y (N + 4)) := by
    have h1 := hgrow (N + 1)
    rw [show 3 + (N + 1) = N + 4 by omega] at h1
    omega
  have h := hfam (N + 4) (by omega)
  exact ⟨SnarkBounds.CC4SevenFamilyVertex x y (N + 4), inferInstance, inferInstance,
    SnarkBounds.cc4SevenFamilyGraph x y (N + 4), inferInstance, hN, h.1, ⟨h.2.2.1, h.2.1⟩,
    h.2.2.2.1⟩

/-- `thm:main`, the case `k = 3` (`[4/5, 1)`, girth `5`, cyclic connectivity `3`). -/
theorem main_cc3 : ∀ p q : Nat, 0 < q → p < q → 4 * q ≤ 5 * p →
    RealizesRatioInfinitelyOften (fun G => G.girth = 5 ∧ G.CyclicallyExactly 3) p q := by
  intro p q _ hpq hlo N
  obtain ⟨W, f, e, G, adj, hN, hCub, hCC, hg, hR⟩ :=
    SnarkBounds.PrismSubstitution.cc3_petersen_interval_girth_five p q hlo hpq N
  exact ⟨W, f, e, G, adj, hN, (SimpleGraph.isCubic_iff_incident_card_eq_three G).1 hCub,
    ⟨hg, hCC⟩, hR⟩

/-- `thm:main`, the case `k = 4` (`[7/8, 1)`, girth `5`, cyclic connectivity `4`). -/
theorem main_cc4 : ∀ p q : Nat, 0 < q → p < q → 7 * q ≤ 8 * p →
    RealizesRatioInfinitelyOften (fun G => G.girth = 5 ∧ G.CyclicallyExactly 4) p q := by
  intro p q _ hpq hlo
  obtain ⟨_, hfam⟩ := SnarkBounds.cc4Seven_interval p q (by omega) hlo hpq
  exact cc4_realizes_of_family p q _ _ hfam

/-- `thm:main`, the case `k = 5` (`[25/27, 1)`, girth `5`, cyclic connectivity `5`). -/
theorem main_cc5 : ∀ p q : Nat, 0 < q → p < q → 25 * q ≤ 27 * p →
    RealizesRatioInfinitelyOften (fun G => G.girth = 5 ∧ G.CyclicallyExactly 5) p q := by
  intro p q hq hpq hlo
  exact cc5_interval_realizes p q hq hpq (by omega)

/-- `thm:main`, the case `k = 6` (`[58/59, 1)`, girth `6`, cyclic connectivity `6`). -/
theorem main_cc6 : ∀ p q : Nat, 0 < q → p < q → 58 * q ≤ 59 * p →
    RealizesRatioInfinitelyOften (fun G => G.girth = 6 ∧ G.CyclicallyExactly 6) p q := by
  intro p q hq hpq hlo
  exact cc6_paperInterval_final p q hq hpq (by omega)

/-- `thm:main` of `defect_ratio.tex`, in conjunction form. -/
theorem thm_main_realizes :
    (∀ p q : Nat, 0 < q → p < q → 4 * q ≤ 5 * p →
      RealizesRatioInfinitelyOften (fun G => G.girth = 5 ∧ G.CyclicallyExactly 3) p q) ∧
    (∀ p q : Nat, 0 < q → p < q → 7 * q ≤ 8 * p →
      RealizesRatioInfinitelyOften (fun G => G.girth = 5 ∧ G.CyclicallyExactly 4) p q) ∧
    (∀ p q : Nat, 0 < q → p < q → 25 * q ≤ 27 * p →
      RealizesRatioInfinitelyOften (fun G => G.girth = 5 ∧ G.CyclicallyExactly 5) p q) ∧
    (∀ p q : Nat, 0 < q → p < q → 58 * q ≤ 59 * p →
      RealizesRatioInfinitelyOften (fun G => G.girth = 6 ∧ G.CyclicallyExactly 6) p q) :=
  ⟨main_cc3, main_cc4, main_cc5, main_cc6⟩

end SnarkBounds.DefectRatio

#print axioms SnarkBounds.DefectRatio.thm_main_realizes
