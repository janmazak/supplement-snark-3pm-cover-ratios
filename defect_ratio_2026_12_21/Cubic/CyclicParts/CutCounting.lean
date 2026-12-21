module
public import Cubic.CyclicParts.ThreadCycles
public import Cubic.CyclicParts.ThreadGraph

@[expose] public section

/-!
# Counting per Lemma M case

Task A6.6 of the Nedela-Skoviera thread-lifting assembly (task file 5.11, Lemma T(d)).

From each case of Lemma M (`threadGraph_isK4_or_K33_or_theta2`, task A6.5) we build
the cycles used by the three counting lemmas of `SimpleGraph.ThreadCount`, with lifted
lengths `Σ (thrInner + 1)`, each at least `g`.  Every lifted length bound comes from
the girth hypothesis through `lift_length_ge_girth`: a lifted closed walk that is a
cycle (task A3.3 interface `lift_isCycle`) has length at least `g` by
`SimpleGraph.le_egirth`.  The `∃`-lift hypotheses below are exactly what task A6.7
supplies from `lift_isCycle` once it lands; this module does not import the
in-flight proof.

Write `t` for `(branchSet G P).card`.  Task A6.1 gives `|P| = k + t` (taken here as
`hPt`), and the contradiction assumption is `|P| ≤ 2 * k - 4` (`hle`).  Then
`k ≥ t + 4` (`k_ge_of_card_le`), so Lemma M's `t ∈ {2, 4, 6}` gives `k ≥ 6`,
`k ≥ 8`, `k ≥ 10` in the three cases, and the counting lemmas close each case.
The thread-value sum `hsum` is discharged in A6.7 from
`sum_thrInner_eq_boundary_card` (task A6.4) by enumerating the threads of each case.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A lifted closed walk that is a cycle has length at least `g`: from `q.IsCycle`
and `q.length = L` conclude `g ≤ L` via `SimpleGraph.le_egirth`. -/
theorem lift_length_ge_girth {g L : ℕ} (hg : (g : ℕ∞) ≤ G.egirth)
    {u : V} {q : G.Walk u u} (hq : q.IsCycle) (hlen : q.length = L) : g ≤ L := by
  have hge : g ≤ q.length := by exact_mod_cast le_egirth.mp hg u q hq
  omega

/-- From `|P| = k + t` and `|P| ≤ 2 * k - 4` with `2 ≤ t`: `k ≥ t + 4`. -/
theorem k_ge_of_card_le {P : Finset V} {k t : ℕ}
    (ht : (branchSet G P).card = t) (h2 : 2 ≤ t)
    (hPt : P.card = k + (branchSet G P).card) (hle : P.card ≤ 2 * k - 4) :
    t + 4 ≤ k := by
  omega

/-- Theta2 case (`t = 2`, so `k ≥ 6`): three digon lengths against
`ThreadCount.not_theta2_counting`. -/
theorem theta2_case_false {P : Finset V} {k g a b c : ℕ}
    (ht : (branchSet G P).card = 2)
    (hPt : P.card = k + (branchSet G P).card)
    (hle : P.card ≤ 2 * k - 4)
    (hsum : a + b + c = k) (hkg : k < g)
    (hab : g ≤ a + b + 2) (hbc : g ≤ b + c + 2) (hac : g ≤ a + c + 2) :
    False := by
  have hk : 6 ≤ k := by
    have h := k_ge_of_card_le G ht (by omega) hPt hle
    omega
  exact ThreadCount.not_theta2_counting hsum hk hkg hab hbc hac

/-- K4 case (`t = 4`, so `k ≥ 8`): four triangle lengths against
`ThreadCount.not_k4_counting`. -/
theorem k4_case_false {P : Finset V} {k g s12 s13 s14 s23 s24 s34 : ℕ}
    (ht : (branchSet G P).card = 4)
    (hPt : P.card = k + (branchSet G P).card)
    (hle : P.card ≤ 2 * k - 4)
    (hsum : s12 + s13 + s14 + s23 + s24 + s34 = k) (hkg : k < g)
    (h123 : g ≤ s12 + s13 + s23 + 3) (h124 : g ≤ s12 + s14 + s24 + 3)
    (h134 : g ≤ s13 + s14 + s34 + 3) (h234 : g ≤ s23 + s24 + s34 + 3) :
    False := by
  have hk : 8 ≤ k := by
    have h := k_ge_of_card_le G ht (by omega) hPt hle
    omega
  exact ThreadCount.not_k4_counting hsum hk hkg h123 h124 h134 h234

/-- K3,3 case (`t = 6`, so `k ≥ 10`): four 4-cycle lengths against
`ThreadCount.not_k33_counting`.  The four cycles are the row-pair by column-pair
cycles `{1,2}x{2,3}`, `{1,3}x{1,2}`, `{1,3}x{1,3}`, `{2,3}x{2,3}`. -/
theorem k33_case_false {P : Finset V}
    {k g s11 s12 s13 s21 s22 s23 s31 s32 s33 : ℕ}
    (ht : (branchSet G P).card = 6)
    (hPt : P.card = k + (branchSet G P).card)
    (hle : P.card ≤ 2 * k - 4)
    (hsum : s11 + s12 + s13 + s21 + s22 + s23 + s31 + s32 + s33 = k)
    (hkg : k < g)
    (h1223 : g ≤ s12 + s22 + s23 + s13 + 4)
    (h3112 : g ≤ s11 + s31 + s32 + s12 + 4)
    (h3113 : g ≤ s11 + s31 + s33 + s13 + 4)
    (h3223 : g ≤ s22 + s32 + s33 + s23 + 4) :
    False := by
  have hk : 10 ≤ k := by
    have h := k_ge_of_card_le G ht (by omega) hPt hle
    omega
  exact ThreadCount.not_k33_counting hsum hk hkg h1223 h3112 h3113 h3223

/-- Theta2 case from lifted digons: each lift is a cycle of the stated
`Σ (thrInner + 1)` length, hence at least `g` by `lift_length_ge_girth`, and
`theta2_case_false` applies. -/
theorem theta2_lift_false {P : Finset V} {k g a b c : ℕ}
    (hg : (g : ℕ∞) ≤ G.egirth)
    (ht : (branchSet G P).card = 2)
    (hPt : P.card = k + (branchSet G P).card)
    (hle : P.card ≤ 2 * k - 4)
    (hsum : a + b + c = k) (hkg : k < g)
    (hab : ∃ (u : V) (q : G.Walk u u), q.IsCycle ∧ q.length = (a + 1) + (b + 1))
    (hbc : ∃ (u : V) (q : G.Walk u u), q.IsCycle ∧ q.length = (b + 1) + (c + 1))
    (hac : ∃ (u : V) (q : G.Walk u u), q.IsCycle ∧ q.length = (a + 1) + (c + 1)) :
    False := by
  obtain ⟨_, _, hab_cyc, hab_len⟩ := hab
  obtain ⟨_, _, hbc_cyc, hbc_len⟩ := hbc
  obtain ⟨_, _, hac_cyc, hac_len⟩ := hac
  exact theta2_case_false G ht hPt hle hsum hkg
    (by have h := lift_length_ge_girth G hg hab_cyc hab_len; omega)
    (by have h := lift_length_ge_girth G hg hbc_cyc hbc_len; omega)
    (by have h := lift_length_ge_girth G hg hac_cyc hac_len; omega)

/-- K4 case from lifted triangles: each lift is a cycle of the stated
`Σ (thrInner + 1)` length, hence at least `g` by `lift_length_ge_girth`, and
`k4_case_false` applies. -/
theorem k4_lift_false {P : Finset V} {k g s12 s13 s14 s23 s24 s34 : ℕ}
    (hg : (g : ℕ∞) ≤ G.egirth)
    (ht : (branchSet G P).card = 4)
    (hPt : P.card = k + (branchSet G P).card)
    (hle : P.card ≤ 2 * k - 4)
    (hsum : s12 + s13 + s14 + s23 + s24 + s34 = k) (hkg : k < g)
    (h123 : ∃ (u : V) (q : G.Walk u u),
      q.IsCycle ∧ q.length = (s12 + 1) + (s13 + 1) + (s23 + 1))
    (h124 : ∃ (u : V) (q : G.Walk u u),
      q.IsCycle ∧ q.length = (s12 + 1) + (s14 + 1) + (s24 + 1))
    (h134 : ∃ (u : V) (q : G.Walk u u),
      q.IsCycle ∧ q.length = (s13 + 1) + (s14 + 1) + (s34 + 1))
    (h234 : ∃ (u : V) (q : G.Walk u u),
      q.IsCycle ∧ q.length = (s23 + 1) + (s24 + 1) + (s34 + 1)) :
    False := by
  obtain ⟨_, _, h123_cyc, h123_len⟩ := h123
  obtain ⟨_, _, h124_cyc, h124_len⟩ := h124
  obtain ⟨_, _, h134_cyc, h134_len⟩ := h134
  obtain ⟨_, _, h234_cyc, h234_len⟩ := h234
  exact k4_case_false G ht hPt hle hsum hkg
    (by have h := lift_length_ge_girth G hg h123_cyc h123_len; omega)
    (by have h := lift_length_ge_girth G hg h124_cyc h124_len; omega)
    (by have h := lift_length_ge_girth G hg h134_cyc h134_len; omega)
    (by have h := lift_length_ge_girth G hg h234_cyc h234_len; omega)

/-- K3,3 case from lifted 4-cycles: each lift is a cycle of the stated
`Σ (thrInner + 1)` length, hence at least `g` by `lift_length_ge_girth`, and
`k33_case_false` applies. -/
theorem k33_lift_false {P : Finset V}
    {k g s11 s12 s13 s21 s22 s23 s31 s32 s33 : ℕ}
    (hg : (g : ℕ∞) ≤ G.egirth)
    (ht : (branchSet G P).card = 6)
    (hPt : P.card = k + (branchSet G P).card)
    (hle : P.card ≤ 2 * k - 4)
    (hsum : s11 + s12 + s13 + s21 + s22 + s23 + s31 + s32 + s33 = k)
    (hkg : k < g)
    (h1223 : ∃ (u : V) (q : G.Walk u u), q.IsCycle ∧
      q.length = (s12 + 1) + (s22 + 1) + (s23 + 1) + (s13 + 1))
    (h3112 : ∃ (u : V) (q : G.Walk u u), q.IsCycle ∧
      q.length = (s11 + 1) + (s31 + 1) + (s32 + 1) + (s12 + 1))
    (h3113 : ∃ (u : V) (q : G.Walk u u), q.IsCycle ∧
      q.length = (s11 + 1) + (s31 + 1) + (s33 + 1) + (s13 + 1))
    (h3223 : ∃ (u : V) (q : G.Walk u u), q.IsCycle ∧
      q.length = (s22 + 1) + (s32 + 1) + (s33 + 1) + (s23 + 1)) :
    False := by
  obtain ⟨_, _, h1223_cyc, h1223_len⟩ := h1223
  obtain ⟨_, _, h3112_cyc, h3112_len⟩ := h3112
  obtain ⟨_, _, h3113_cyc, h3113_len⟩ := h3113
  obtain ⟨_, _, h3223_cyc, h3223_len⟩ := h3223
  exact k33_case_false G ht hPt hle hsum hkg
    (by have h := lift_length_ge_girth G hg h1223_cyc h1223_len; omega)
    (by have h := lift_length_ge_girth G hg h3112_cyc h3112_len; omega)
    (by have h := lift_length_ge_girth G hg h3113_cyc h3113_len; omega)
    (by have h := lift_length_ge_girth G hg h3223_cyc h3223_len; omega)

end SimpleGraph
