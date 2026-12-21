module

public import SnarkBounds.TransferTBRR

@[expose] public section


/-!
# Common arithmetic for rational interval constructions

This module contains only the arithmetic data shared by the four interval
constructions and the uncovered-cost form of the telescoping potential
certificate.  Graph constructions and their matching or connectivity claims
belong in the connectivity-specific modules.
-/

namespace SnarkBounds

open Finset

/-- The reduced edge/defect data of an exact neutral-dilution construction.

`activeSize` and `neutralSize` are reduced edge contributions, `activeDefect`
is the reduced defect contribution, and `scale` restores the common factor
removed from the actual construction. -/
structure NeutralDilutionData where
  activeSize : Nat
  activeDefect : Nat
  neutralSize : Nat
  scale : Nat
  activeDefect_pos : 0 < activeDefect
  activeDefect_lt_size : activeDefect < activeSize
  neutralSize_pos : 0 < neutralSize
  scale_pos : 0 < scale

/-- Number of edges in a scaled word with `x` active and `y` neutral macros. -/
def dilutionEdges (d : NeutralDilutionData) (x y t : Nat) : Nat :=
  d.scale * t * (d.activeSize * x + d.neutralSize * y)

/-- Colouring defect supplied by the active macros. -/
def dilutionDefect (d : NeutralDilutionData) (x t : Nat) : Nat :=
  d.scale * t * d.activeDefect * x

/-- Number of edges covered by an optimal triple in the dilution scheme. -/
def dilutionCoverage (d : NeutralDilutionData) (x y t : Nat) : Nat :=
  d.scale * t *
    ((d.activeSize - d.activeDefect) * x + d.neutralSize * y)

/-- Canonical active-macro count realizing the rational number `p / q`. -/
def dilutionActiveCount (d : NeutralDilutionData) (p q : Nat) : Nat :=
  d.neutralSize * (q - p)

/-- Canonical neutral-macro count realizing the rational number `p / q`. -/
def dilutionNeutralCount (d : NeutralDilutionData) (p q : Nat) : Nat :=
  d.activeSize * p - (d.activeSize - d.activeDefect) * q

/-- Cyclic connectivity 3: active `TB`, neutral `RR`. -/
def cc3DilutionData : NeutralDilutionData :=
  { activeSize := 5
    activeDefect := 1
    neutralSize := 1
    scale := 6
    activeDefect_pos := by decide
    activeDefect_lt_size := by decide
    neutralSize_pos := by decide
    scale_pos := by decide }

/-- Cyclic connectivity 4: active `(XZ)`, neutral `N`. -/
def cc4DilutionData : NeutralDilutionData :=
  { activeSize := 93
    activeDefect := 11
    neutralSize := 12
    scale := 1
    activeDefect_pos := by decide
    activeDefect_lt_size := by decide
    neutralSize_pos := by decide
    scale_pos := by decide }

/-- Cyclic connectivity 5: active `D^4`, neutral `N^2`. -/
def cc5DilutionData : NeutralDilutionData :=
  { activeSize := 150
    activeDefect := 11
    neutralSize := 21
    scale := 2
    activeDefect_pos := by decide
    activeDefect_lt_size := by decide
    neutralSize_pos := by decide
    scale_pos := by decide }

/-- Cyclic connectivity 6: active `P_3^2`, neutral `B^2`. -/
def cc6DilutionData : NeutralDilutionData :=
  { activeSize := 99
    activeDefect := 1
    neutralSize := 19
    scale := 3
    activeDefect_pos := by decide
    activeDefect_lt_size := by decide
    neutralSize_pos := by decide
    scale_pos := by decide }

@[simp] theorem cc3_dilutionActiveCount (p q : Nat) :
    dilutionActiveCount cc3DilutionData p q = q - p := by
  simp [dilutionActiveCount, cc3DilutionData]

@[simp] theorem cc3_dilutionNeutralCount (p q : Nat) :
    dilutionNeutralCount cc3DilutionData p q = 5 * p - 4 * q := by
  rfl

@[simp] theorem cc4_dilutionActiveCount (p q : Nat) :
    dilutionActiveCount cc4DilutionData p q = 12 * (q - p) := by
  rfl

@[simp] theorem cc4_dilutionNeutralCount (p q : Nat) :
    dilutionNeutralCount cc4DilutionData p q = 93 * p - 82 * q := by
  rfl

@[simp] theorem cc5_dilutionActiveCount (p q : Nat) :
    dilutionActiveCount cc5DilutionData p q = 21 * (q - p) := by
  rfl

@[simp] theorem cc5_dilutionNeutralCount (p q : Nat) :
    dilutionNeutralCount cc5DilutionData p q = 150 * p - 139 * q := by
  rfl

@[simp] theorem cc6_dilutionActiveCount (p q : Nat) :
    dilutionActiveCount cc6DilutionData p q = 19 * (q - p) := by
  rfl

@[simp] theorem cc6_dilutionNeutralCount (p q : Nat) :
    dilutionNeutralCount cc6DilutionData p q = 99 * p - 98 * q := by
  rfl

theorem dilutionActiveCount_pos (d : NeutralDilutionData) (p q : Nat)
    (hpq : p < q) : 0 < dilutionActiveCount d p q := by
  exact Nat.mul_pos d.neutralSize_pos (Nat.sub_pos_of_lt hpq)

/-- Reassociate the truncated subtraction in the neutral count. -/
theorem dilutionNeutralCount_nonneg (d : NeutralDilutionData) (p q : Nat)
    (hlower : (d.activeSize - d.activeDefect) * q <=
      d.activeSize * p) :
    (d.activeSize - d.activeDefect) * q +
      dilutionNeutralCount d p q = d.activeSize * p := by
  exact Nat.add_sub_of_le hlower

private theorem neutralDilution_reduced_arithmetic
    (activeSize activeDefect reducedSize p q remainder neutralCount : Nat)
    (hsize : reducedSize + activeDefect = activeSize)
    (hdenom : p + remainder = q)
    (hneutral : reducedSize * q + neutralCount = activeSize * p) :
    activeSize * remainder + neutralCount = activeDefect * q ∧
      reducedSize * remainder + neutralCount = activeDefect * p := by
  subst activeSize
  subst q
  constructor <;> nlinarith

/-- The canonical macro counts make the reduced edge denominator `N * D * q`. -/
theorem neutralDilution_size_identity (d : NeutralDilutionData) (p q : Nat)
    (hpq : p < q)
    (hlower : (d.activeSize - d.activeDefect) * q <=
      d.activeSize * p) :
    d.activeSize * dilutionActiveCount d p q +
      d.neutralSize * dilutionNeutralCount d p q =
      d.neutralSize * d.activeDefect * q := by
  have harith := neutralDilution_reduced_arithmetic
    d.activeSize d.activeDefect (d.activeSize - d.activeDefect)
    p q (q - p) (dilutionNeutralCount d p q)
    (Nat.sub_add_cancel (Nat.le_of_lt d.activeDefect_lt_size))
    (Nat.add_sub_of_le (Nat.le_of_lt hpq))
    (dilutionNeutralCount_nonneg d p q hlower)
  rw [dilutionActiveCount]
  calc
    d.activeSize * (d.neutralSize * (q - p)) +
        d.neutralSize * dilutionNeutralCount d p q =
      d.neutralSize *
        (d.activeSize * (q - p) + dilutionNeutralCount d p q) := by ring
    _ = d.neutralSize * (d.activeDefect * q) := by rw [harith.1]
    _ = d.neutralSize * d.activeDefect * q := by ring

/-- The canonical macro counts make the reduced covered numerator `N * D * p`. -/
theorem neutralDilution_coverage_identity
    (d : NeutralDilutionData) (p q : Nat)
    (hpq : p < q)
    (hlower : (d.activeSize - d.activeDefect) * q <=
      d.activeSize * p) :
    (d.activeSize - d.activeDefect) * dilutionActiveCount d p q +
      d.neutralSize * dilutionNeutralCount d p q =
      d.neutralSize * d.activeDefect * p := by
  have harith := neutralDilution_reduced_arithmetic
    d.activeSize d.activeDefect (d.activeSize - d.activeDefect)
    p q (q - p) (dilutionNeutralCount d p q)
    (Nat.sub_add_cancel (Nat.le_of_lt d.activeDefect_lt_size))
    (Nat.add_sub_of_le (Nat.le_of_lt hpq))
    (dilutionNeutralCount_nonneg d p q hlower)
  rw [dilutionActiveCount]
  calc
    (d.activeSize - d.activeDefect) * (d.neutralSize * (q - p)) +
        d.neutralSize * dilutionNeutralCount d p q =
      d.neutralSize * ((d.activeSize - d.activeDefect) * (q - p) +
        dilutionNeutralCount d p q) := by ring
    _ = d.neutralSize * (d.activeDefect * p) := by rw [harith.2]
    _ = d.neutralSize * d.activeDefect * p := by ring

/-- Cross-multiplied exact coverage ratio for the canonical macro counts. -/
theorem neutralDilution_ratio_arithmetic
    (d : NeutralDilutionData) (p q t : Nat)
    (_ht : 0 < t) (hpq : p < q)
    (hlower : (d.activeSize - d.activeDefect) * q <=
      d.activeSize * p) :
    q * dilutionCoverage d (dilutionActiveCount d p q)
          (dilutionNeutralCount d p q) t =
      p * dilutionEdges d (dilutionActiveCount d p q)
          (dilutionNeutralCount d p q) t := by
  rw [dilutionCoverage, dilutionEdges,
    neutralDilution_coverage_identity d p q hpq hlower,
    neutralDilution_size_identity d p q hpq hlower]
  ring

/-- In any neutral dilution scheme, the coverage plus the defect equals the total edges. -/
theorem dilution_coverage_add_defect (d : NeutralDilutionData) (x y t : Nat) :
    dilutionCoverage d x y t + dilutionDefect d x t = dilutionEdges d x y t := by
  dsimp [dilutionCoverage, dilutionDefect, dilutionEdges]
  have hle : d.activeDefect ≤ d.activeSize := Nat.le_of_lt d.activeDefect_lt_size
  have hsub : (d.activeSize - d.activeDefect) * x + d.activeDefect * x = d.activeSize * x := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  calc d.scale * t * ((d.activeSize - d.activeDefect) * x + d.neutralSize * y) +
        d.scale * t * d.activeDefect * x =
      d.scale * t * (((d.activeSize - d.activeDefect) * x + d.neutralSize * y) + d.activeDefect * x) := by
        rw [show d.scale * t * d.activeDefect * x = d.scale * t * (d.activeDefect * x) by ring,
          ← Nat.mul_add]
    _ = d.scale * t * (((d.activeSize - d.activeDefect) * x + d.activeDefect * x) + d.neutralSize * y) := by
        rw [add_right_comm]
    _ = d.scale * t * (d.activeSize * x + d.neutralSize * y) := by rw [hsub]

/-- Cyclic connectivity 3 ratio realization for canonical counts. -/
theorem cc3_dilutionRatio_eq (p q t : Nat) (ht : 0 < t) (hpq : p < q) (hlower : 4 * q ≤ 5 * p) :
    q * dilutionCoverage cc3DilutionData (dilutionActiveCount cc3DilutionData p q)
          (dilutionNeutralCount cc3DilutionData p q) t =
      p * dilutionEdges cc3DilutionData (dilutionActiveCount cc3DilutionData p q)
          (dilutionNeutralCount cc3DilutionData p q) t := by
  have hlow : (cc3DilutionData.activeSize - cc3DilutionData.activeDefect) * q ≤ cc3DilutionData.activeSize * p := by
    change 4 * q ≤ 5 * p; exact hlower
  exact neutralDilution_ratio_arithmetic cc3DilutionData p q t ht hpq hlow

/-- Cyclic connectivity 4 ratio realization for canonical counts. -/
theorem cc4_dilutionRatio_eq (p q t : Nat) (ht : 0 < t) (hpq : p < q) (hlower : 82 * q ≤ 93 * p) :
    q * dilutionCoverage cc4DilutionData (dilutionActiveCount cc4DilutionData p q)
          (dilutionNeutralCount cc4DilutionData p q) t =
      p * dilutionEdges cc4DilutionData (dilutionActiveCount cc4DilutionData p q)
          (dilutionNeutralCount cc4DilutionData p q) t := by
  have hlow : (cc4DilutionData.activeSize - cc4DilutionData.activeDefect) * q ≤ cc4DilutionData.activeSize * p := by
    change 82 * q ≤ 93 * p; exact hlower
  exact neutralDilution_ratio_arithmetic cc4DilutionData p q t ht hpq hlow

/-- Cyclic connectivity 5 ratio realization for canonical counts. -/
theorem cc5_dilutionRatio_eq (p q t : Nat) (ht : 0 < t) (hpq : p < q) (hlower : 139 * q ≤ 150 * p) :
    q * dilutionCoverage cc5DilutionData (dilutionActiveCount cc5DilutionData p q)
          (dilutionNeutralCount cc5DilutionData p q) t =
      p * dilutionEdges cc5DilutionData (dilutionActiveCount cc5DilutionData p q)
          (dilutionNeutralCount cc5DilutionData p q) t := by
  have hlow : (cc5DilutionData.activeSize - cc5DilutionData.activeDefect) * q ≤ cc5DilutionData.activeSize * p := by
    change 139 * q ≤ 150 * p; exact hlower
  exact neutralDilution_ratio_arithmetic cc5DilutionData p q t ht hpq hlow

/-- Cyclic connectivity 6 ratio realization for canonical counts. -/
theorem cc6_dilutionRatio_eq (p q t : Nat) (ht : 0 < t) (hpq : p < q) (hlower : 98 * q ≤ 99 * p) :
    q * dilutionCoverage cc6DilutionData (dilutionActiveCount cc6DilutionData p q)
          (dilutionNeutralCount cc6DilutionData p q) t =
      p * dilutionEdges cc6DilutionData (dilutionActiveCount cc6DilutionData p q)
          (dilutionNeutralCount cc6DilutionData p q) t := by
  have hlow : (cc6DilutionData.activeSize - cc6DilutionData.activeDefect) * q ≤ cc6DilutionData.activeSize * p := by
    change 98 * q ≤ 99 * p; exact hlower
  exact neutralDilution_ratio_arithmetic cc6DilutionData p q t ht hpq hlow

/-- Uncovered-cost dual of `potential_certificate_bound`.

The potential is written in the direction natural for a lower bound on local
uncovered cost. -/
theorem defect_potential_certificate_bound {State : Type*}
    (h : State -> Int) (n : Nat) [NeZero n]
    (cost delta : Fin n -> Int)
    (w : Fin n -> State)
    (k : Int) (_hk : 0 < k)
    (hstep : forall i,
      delta i <= k * cost i + h (w i) - h (w (finNext n i))) :
    (∑ i, delta i) <= k * (∑ i, cost i) := by
  have hsum : (∑ i, delta i) <=
      ∑ i, (k * cost i + h (w i) - h (w (finNext n i))) := by
    exact sum_le_sum fun i _ => hstep i
  have htel : (∑ i, (h (w i) - h (w (finNext n i)))) = 0 := by
    have hzero := telescoping_potential_sum h n w
    rw [sum_sub_distrib] at hzero ⊢
    linarith
  calc
    (∑ i, delta i) <=
        ∑ i, (k * cost i + h (w i) - h (w (finNext n i))) := hsum
    _ = k * (∑ i, cost i) +
        ∑ i, (h (w i) - h (w (finNext n i))) := by
          calc
            (∑ i, (k * cost i + h (w i) - h (w (finNext n i)))) =
                ∑ i, (k * cost i +
                  (h (w i) - h (w (finNext n i)))) := by
                    apply sum_congr rfl
                    intro i _
                    ring
            _ = k * (∑ i, cost i) +
                ∑ i, (h (w i) - h (w (finNext n i))) := by
                  rw [sum_add_distrib, mul_sum]
    _ = k * (∑ i, cost i) := by rw [htel, add_zero]

/-- Exact uncovered-cost certificate along a tight closed state walk. -/
theorem defect_potential_certificate_exact {State : Type*}
    (h : State -> Int) (n : Nat) [NeZero n]
    (cost delta : Fin n -> Int)
    (w : Fin n -> State)
    (k : Int) (_hk : 0 < k)
    (hstep : forall i,
      delta i = k * cost i + h (w i) - h (w (finNext n i))) :
    (∑ i, delta i) = k * (∑ i, cost i) := by
  have htel : (∑ i, (h (w i) - h (w (finNext n i)))) = 0 := by
    have hzero := telescoping_potential_sum h n w
    rw [sum_sub_distrib] at hzero ⊢
    linarith
  calc
    (∑ i, delta i) =
        ∑ i, (k * cost i + h (w i) - h (w (finNext n i))) := by
          apply sum_congr rfl
          intro i _
          exact hstep i
    _ = k * (∑ i, cost i) +
        ∑ i, (h (w i) - h (w (finNext n i))) := by
          calc
            (∑ i, (k * cost i + h (w i) - h (w (finNext n i)))) =
                ∑ i, (k * cost i +
                  (h (w i) - h (w (finNext n i)))) := by
                    apply sum_congr rfl
                    intro i _
                    ring
            _ = k * (∑ i, cost i) +
                ∑ i, (h (w i) - h (w (finNext n i))) := by
                  rw [sum_add_distrib, mul_sum]
    _ = k * (∑ i, cost i) := by rw [htel, add_zero]

/-- Cyclic connectivity 3 edge count identity for canonical counts. -/
theorem cc3_dilutionEdges_eq (p q t : Nat) (hpq : p < q) (hlower : 4 * q ≤ 5 * p) :
    dilutionEdges cc3DilutionData (dilutionActiveCount cc3DilutionData p q)
      (dilutionNeutralCount cc3DilutionData p q) t = 6 * t * q := by
  have hlow : (cc3DilutionData.activeSize - cc3DilutionData.activeDefect) * q ≤ cc3DilutionData.activeSize * p := by
    change 4 * q ≤ 5 * p; exact hlower
  rw [dilutionEdges, neutralDilution_size_identity cc3DilutionData p q hpq hlow]
  dsimp [cc3DilutionData]
  ring

/-- Cyclic connectivity 3 coverage identity for canonical counts. -/
theorem cc3_dilutionCoverage_eq (p q t : Nat) (hpq : p < q) (hlower : 4 * q ≤ 5 * p) :
    dilutionCoverage cc3DilutionData (dilutionActiveCount cc3DilutionData p q)
      (dilutionNeutralCount cc3DilutionData p q) t = 6 * t * p := by
  have hlow : (cc3DilutionData.activeSize - cc3DilutionData.activeDefect) * q ≤ cc3DilutionData.activeSize * p := by
    change 4 * q ≤ 5 * p; exact hlower
  rw [dilutionCoverage, neutralDilution_coverage_identity cc3DilutionData p q hpq hlow]
  dsimp [cc3DilutionData]
  ring

/-- Cyclic connectivity 3 defect identity for canonical counts. -/
theorem cc3_dilutionDefect_eq (p q t : Nat) :
    dilutionDefect cc3DilutionData (dilutionActiveCount cc3DilutionData p q) t = 6 * t * (q - p) := by
  rw [dilutionDefect, cc3_dilutionActiveCount]
  dsimp [cc3DilutionData]
  ring

/-- Cyclic connectivity 3 vertex growth with scaling parameter `r`. -/
theorem cc3_vertex_growth (p q r r' : Nat) (hpq : p < q) (hlower : 4 * q ≤ 5 * p) (hrr : r < r') :
    20 * r * (q - p) + 4 * r * (5 * p - 4 * q) <
      20 * r' * (q - p) + 4 * r' * (5 * p - 4 * q) := by
  have hpos : 0 < 20 * (q - p) + 4 * (5 * p - 4 * q) := by omega
  calc 20 * r * (q - p) + 4 * r * (5 * p - 4 * q)
    _ = r * (20 * (q - p) + 4 * (5 * p - 4 * q)) := by ring
    _ < r' * (20 * (q - p) + 4 * (5 * p - 4 * q)) := Nat.mul_lt_mul_of_pos_right hrr hpos
    _ = 20 * r' * (q - p) + 4 * r' * (5 * p - 4 * q) := by ring

/-- Cyclic connectivity 4 edge count identity for canonical counts. -/
theorem cc4_dilutionEdges_eq (p q t : Nat) (hpq : p < q) (hlower : 82 * q ≤ 93 * p) :
    dilutionEdges cc4DilutionData (dilutionActiveCount cc4DilutionData p q)
      (dilutionNeutralCount cc4DilutionData p q) t = 132 * t * q := by
  have hlow : (cc4DilutionData.activeSize - cc4DilutionData.activeDefect) * q ≤ cc4DilutionData.activeSize * p := by
    change 82 * q ≤ 93 * p; exact hlower
  rw [dilutionEdges, neutralDilution_size_identity cc4DilutionData p q hpq hlow]
  dsimp [cc4DilutionData]
  ring

/-- Cyclic connectivity 4 coverage identity for canonical counts. -/
theorem cc4_dilutionCoverage_eq (p q t : Nat) (hpq : p < q) (hlower : 82 * q ≤ 93 * p) :
    dilutionCoverage cc4DilutionData (dilutionActiveCount cc4DilutionData p q)
      (dilutionNeutralCount cc4DilutionData p q) t = 132 * t * p := by
  have hlow : (cc4DilutionData.activeSize - cc4DilutionData.activeDefect) * q ≤ cc4DilutionData.activeSize * p := by
    change 82 * q ≤ 93 * p; exact hlower
  rw [dilutionCoverage, neutralDilution_coverage_identity cc4DilutionData p q hpq hlow]
  dsimp [cc4DilutionData]
  ring

/-- Cyclic connectivity 4 defect identity for canonical counts. -/
theorem cc4_dilutionDefect_eq (p q t : Nat) :
    dilutionDefect cc4DilutionData (dilutionActiveCount cc4DilutionData p q) t = 132 * t * (q - p) := by
  rw [dilutionDefect, cc4_dilutionActiveCount]
  dsimp [cc4DilutionData]
  ring

/-- Cyclic connectivity 4 vertex count formula for canonical counts:
`62*x + 8*y = 88*q`. The active macro is `XZ`, of order `28 + 34`. -/
theorem cc4_dilution_vertex_count_eq (p q t : Nat) (hpq : p < q) (hlower : 82 * q ≤ 93 * p) :
    t * (62 * (dilutionActiveCount cc4DilutionData p q) + 8 * (dilutionNeutralCount cc4DilutionData p q)) =
      88 * t * q := by
  rw [cc4_dilutionActiveCount, cc4_dilutionNeutralCount]
  have : 62 * (12 * (q - p)) + 8 * (93 * p - 82 * q) = 88 * q := by omega
  rw [this]
  ring

/-- Cyclic connectivity 4 vertex growth with scaling parameter `t`. -/
theorem cc4_vertex_growth (p q t t' : Nat) (hpq : p < q) (hlower : 82 * q ≤ 93 * p) (htt : t < t') :
    t * (62 * (12 * (q - p)) + 8 * (93 * p - 82 * q)) <
      t' * (62 * (12 * (q - p)) + 8 * (93 * p - 82 * q)) := by
  have hpos : 0 < 62 * (12 * (q - p)) + 8 * (93 * p - 82 * q) := by omega
  exact Nat.mul_lt_mul_of_pos_right htt hpos

/-- Cyclic connectivity 5 edge count identity for canonical counts. -/
theorem cc5_dilutionEdges_eq (p q t : Nat) (hpq : p < q) (hlower : 139 * q ≤ 150 * p) :
    dilutionEdges cc5DilutionData (dilutionActiveCount cc5DilutionData p q)
      (dilutionNeutralCount cc5DilutionData p q) t = 462 * t * q := by
  have hlow : (cc5DilutionData.activeSize - cc5DilutionData.activeDefect) * q ≤ cc5DilutionData.activeSize * p := by
    change 139 * q ≤ 150 * p; exact hlower
  rw [dilutionEdges, neutralDilution_size_identity cc5DilutionData p q hpq hlow]
  dsimp [cc5DilutionData]
  ring

/-- Cyclic connectivity 5 coverage identity for canonical counts. -/
theorem cc5_dilutionCoverage_eq (p q t : Nat) (hpq : p < q) (hlower : 139 * q ≤ 150 * p) :
    dilutionCoverage cc5DilutionData (dilutionActiveCount cc5DilutionData p q)
      (dilutionNeutralCount cc5DilutionData p q) t = 462 * t * p := by
  have hlow : (cc5DilutionData.activeSize - cc5DilutionData.activeDefect) * q ≤ cc5DilutionData.activeSize * p := by
    change 139 * q ≤ 150 * p; exact hlower
  rw [dilutionCoverage, neutralDilution_coverage_identity cc5DilutionData p q hpq hlow]
  dsimp [cc5DilutionData]
  ring

/-- Cyclic connectivity 5 defect identity for canonical counts. -/
theorem cc5_dilutionDefect_eq (p q t : Nat) :
    dilutionDefect cc5DilutionData (dilutionActiveCount cc5DilutionData p q) t = 462 * t * (q - p) := by
  rw [dilutionDefect, cc5_dilutionActiveCount]
  dsimp [cc5DilutionData]
  ring

/-- Cyclic connectivity 5 vertex count formula for canonical counts: 200*x + 28*y = 308*q. -/
theorem cc5_dilution_vertex_count_eq (p q t : Nat) (hpq : p < q) (hlower : 139 * q ≤ 150 * p) :
    200 * t * (dilutionActiveCount cc5DilutionData p q) + 28 * t * (dilutionNeutralCount cc5DilutionData p q) =
      308 * t * q := by
  rw [cc5_dilutionActiveCount, cc5_dilutionNeutralCount]
  have : 200 * (21 * (q - p)) + 28 * (150 * p - 139 * q) = 308 * q := by omega
  calc 200 * t * (21 * (q - p)) + 28 * t * (150 * p - 139 * q)
    _ = t * (200 * (21 * (q - p)) + 28 * (150 * p - 139 * q)) := by ring
    _ = t * (308 * q) := by rw [this]
    _ = 308 * t * q := by ring

/-- Cyclic connectivity 5 vertex growth with scaling parameter `t`. -/
theorem cc5_vertex_growth (p q t t' : Nat) (hpq : p < q) (hlower : 139 * q ≤ 150 * p) (htt : t < t') :
    200 * t * (21 * (q - p)) + 28 * t * (150 * p - 139 * q) <
      200 * t' * (21 * (q - p)) + 28 * t' * (150 * p - 139 * q) := by
  have hpos : 0 < 200 * (21 * (q - p)) + 28 * (150 * p - 139 * q) := by omega
  calc 200 * t * (21 * (q - p)) + 28 * t * (150 * p - 139 * q)
    _ = t * (200 * (21 * (q - p)) + 28 * (150 * p - 139 * q)) := by ring
    _ < t' * (200 * (21 * (q - p)) + 28 * (150 * p - 139 * q)) := Nat.mul_lt_mul_of_pos_right htt hpos
    _ = 200 * t' * (21 * (q - p)) + 28 * t' * (150 * p - 139 * q) := by ring

/-- Cyclic connectivity 5 unscaled column counts (t = 1) reduce to a = 84*(q-p) and b = 2*(150*p - 139*q). -/
theorem cc5_unscaled_column_counts (p q : Nat) :
    4 * dilutionActiveCount cc5DilutionData p q = 84 * (q - p) ∧
    2 * dilutionNeutralCount cc5DilutionData p q = 2 * (150 * p - 139 * q) := by
  rw [cc5_dilutionActiveCount, cc5_dilutionNeutralCount]
  exact ⟨by ring, rfl⟩

/-- Cyclic connectivity 6 edge count identity for canonical counts. -/
theorem cc6_dilutionEdges_eq (p q t : Nat) (hpq : p < q) (hlower : 98 * q ≤ 99 * p) :
    dilutionEdges cc6DilutionData (dilutionActiveCount cc6DilutionData p q)
      (dilutionNeutralCount cc6DilutionData p q) t = 57 * t * q := by
  have hlow : (cc6DilutionData.activeSize - cc6DilutionData.activeDefect) * q ≤ cc6DilutionData.activeSize * p := by
    change 98 * q ≤ 99 * p; exact hlower
  rw [dilutionEdges, neutralDilution_size_identity cc6DilutionData p q hpq hlow]
  dsimp [cc6DilutionData]
  ring

/-- Cyclic connectivity 6 coverage identity for canonical counts. -/
theorem cc6_dilutionCoverage_eq (p q t : Nat) (hpq : p < q) (hlower : 98 * q ≤ 99 * p) :
    dilutionCoverage cc6DilutionData (dilutionActiveCount cc6DilutionData p q)
      (dilutionNeutralCount cc6DilutionData p q) t = 57 * t * p := by
  have hlow : (cc6DilutionData.activeSize - cc6DilutionData.activeDefect) * q ≤ cc6DilutionData.activeSize * p := by
    change 98 * q ≤ 99 * p; exact hlower
  rw [dilutionCoverage, neutralDilution_coverage_identity cc6DilutionData p q hpq hlow]
  dsimp [cc6DilutionData]
  ring

/-- Cyclic connectivity 6 defect identity for canonical counts. -/
theorem cc6_dilutionDefect_eq (p q t : Nat) :
    dilutionDefect cc6DilutionData (dilutionActiveCount cc6DilutionData p q) t = 57 * t * (q - p) := by
  rw [dilutionDefect, cc6_dilutionActiveCount]
  dsimp [cc6DilutionData]
  ring

/-- Cyclic connectivity 6 vertex count formula for canonical counts: 2*(99*x + 19*y) = 38*q. -/
theorem cc6_dilution_vertex_count_eq (p q t : Nat) (hpq : p < q) (hlower : 98 * q ≤ 99 * p) :
    2 * t * (99 * (dilutionActiveCount cc6DilutionData p q) + 19 * (dilutionNeutralCount cc6DilutionData p q)) =
      38 * t * q := by
  rw [cc6_dilutionActiveCount, cc6_dilutionNeutralCount]
  have : 99 * (19 * (q - p)) + 19 * (99 * p - 98 * q) = 19 * q := by omega
  calc 2 * t * (99 * (19 * (q - p)) + 19 * (99 * p - 98 * q))
    _ = 2 * t * (19 * q) := by rw [this]
    _ = 38 * t * q := by ring

/-- Cyclic connectivity 6 vertex growth with scaling parameter `t`. -/
theorem cc6_vertex_growth (p q t t' : Nat) (hpq : p < q) (hlower : 98 * q ≤ 99 * p) (htt : t < t') :
    2 * t * (99 * (19 * (q - p)) + 19 * (99 * p - 98 * q)) <
      2 * t' * (99 * (19 * (q - p)) + 19 * (99 * p - 98 * q)) := by
  have hpos : 0 < 99 * (19 * (q - p)) + 19 * (99 * p - 98 * q) := by omega
  have hpos2 : 0 < 2 * (99 * (19 * (q - p)) + 19 * (99 * p - 98 * q)) := by omega
  calc 2 * t * (99 * (19 * (q - p)) + 19 * (99 * p - 98 * q))
    _ = t * (2 * (99 * (19 * (q - p)) + 19 * (99 * p - 98 * q))) := by ring
    _ < t' * (2 * (99 * (19 * (q - p)) + 19 * (99 * p - 98 * q))) := Nat.mul_lt_mul_of_pos_right htt hpos2
    _ = 2 * t' * (99 * (19 * (q - p)) + 19 * (99 * p - 98 * q)) := by ring

/-- Cyclic connectivity 6 unscaled cell counts (t = 1) reduce to a = 38*(q-p) and b = 2*(99*p - 98*q). -/
theorem cc6_unscaled_cell_counts (p q : Nat) :
    2 * dilutionActiveCount cc6DilutionData p q = 38 * (q - p) ∧
    2 * dilutionNeutralCount cc6DilutionData p q = 2 * (99 * p - 98 * q) := by
  rw [cc6_dilutionActiveCount, cc6_dilutionNeutralCount]
  exact ⟨by ring, rfl⟩

end SnarkBounds
