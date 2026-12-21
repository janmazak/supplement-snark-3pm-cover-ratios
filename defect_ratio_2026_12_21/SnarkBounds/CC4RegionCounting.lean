module

public import SnarkBounds.CC4UniformGain

@[expose] public section

/-! # Counting regions outside Q and summing their vertex bounds -/

namespace SnarkBounds

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- Lemma 10, arithmetic. Count a leaf twice, a degree-two node outside Q
once, and a node of higher degree at most zero times. The degree sum then
counts the nodes outside Q plus two. We scale by five to count pentagon
vertices instead of pentagons. -/
lemma cc4_count_region_nodes (Q : Finset ι) (d i p : ι → ℤ) (f pent : ℤ)
    (hnode : ∀ r, 1 ≤ d r ∧ 0 ≤ i r ∧ 0 ≤ p r ∧
      (r ∈ Q → d r = 2) ∧ (r ∉ Q → d r ≤ 2 → i r = 0 → 5 ≤ p r))
    (hdegrees : ∑ r, d r = 2 * ((Fintype.card ι : ℤ) - 1))
    (hinternal : ∑ r, i r = f) (hpentagons : ∑ r, p r = 5 * pent) :
    (Fintype.card ι : ℤ) + 2 ≤ Q.card + 2 * (f + pent) := by
  have hlocal (r) : 5 * (3 - d r) ≤
      5 * (if r ∈ Q then 1 else 0 : ℤ) + 10 * i r + 2 * p r := by
    obtain ⟨hd, hi, hp, hq, hout⟩ := hnode r
    split
    · next hr => have := hq hr; omega
    · next hr => have := hout hr; omega
  have hs := sum_le_sum (s := univ) (fun r _ => hlocal r)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, sum_boole, filter_mem_eq_inter, univ_inter, hdegrees,
    hinternal, hpentagons] at hs
  omega

/-- Lemma 11, arithmetic. In Q use the even-cycle vertices, removing
two degrees per node from the degree sum. Outside Q use the cut count. -/
lemma cc4_sum_region_bounds (Q : Finset ι) (v d i e : ι → ℤ) (n pent f ne : ℤ)
    (hnode : ∀ r, 0 ≤ i r ∧ 0 ≤ e r ∧ v r ≤ 5 * d r + 2 * i r ∧
      (r ∈ Q → d r = 2 ∧ v r = e r))
    (hvertices : ∑ r, v r = n)
    (hdegrees : ∑ r, d r = 2 * ((Fintype.card ι : ℤ) - 1))
    (hinternal : ∑ r, i r = f) (heven : ∑ r, e r = ne)
    (hcount : (Fintype.card ι : ℤ) + 2 ≤ Q.card + 2 * (f + pent)) :
    n ≤ 4 * (5 * pent) + 22 * f + ne - 30 := by
  have hlocal (r) : v r + 10 * (if r ∈ Q then 1 else 0 : ℤ) ≤
      e r + 5 * d r + 2 * i r := by
    obtain ⟨hi, he, hv, hq⟩ := hnode r
    split
    · next hr => obtain ⟨hd, hve⟩ := hq hr; omega
    · omega
  have hs := sum_le_sum (s := univ) (fun r _ => hlocal r)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter,
    univ_inter, hvertices, hdegrees, hinternal, heven] at hs
  omega

end SnarkBounds
