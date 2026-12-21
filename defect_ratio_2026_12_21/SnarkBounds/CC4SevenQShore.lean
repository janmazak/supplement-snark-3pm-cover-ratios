module

public import SnarkBounds.CC4SevenQLocal
public import SnarkBounds.CC4SevenBitSearch

@[expose] public section


/-!
# Shore search for the pole `Q`: all vertex sets with at most three crossing edges

The vertices of `Q` are `0, ..., 31`; a vertex set `X` is a bit mask `m` (bit `v` set iff
`v ∈ X`).  `cutpart m k` counts the edges of `Q` with both ends below `k` that cross the
cut of `m`; the full cut of `m` is `cutpart m 32`.  The search `shoreRun` extends masks one
vertex at a time, keeping a mask only while its partial cut is at most three (the partial
cut never decreases).  `shoreRun_complete` shows that every mask with cut at most three
is listed, with its cut.  The listed masks are `shoreList` (90 entries, the empty and full
set included); a kernel check gives `shoreRun 32 = shoreList`.
-/

namespace SnarkBounds.CC4SevenQShore

open SnarkBounds.CC4SevenQLocal SnarkBounds.CC4SevenBits

/-- Earlier neighbours of each vertex `k`: the vertices `a < k` with an edge `a k` of `Q`. -/
def qEarlier : List (List Nat) :=
  [[],
    [],
    [],
    [0],
    [2],
    [4],
    [],
    [],
    [6],
    [],
    [0, 4],
    [10, 1],
    [],
    [3, 12],
    [0, 12],
    [3, 7],
    [13, 5],
    [14, 15, 16],
    [1],
    [18, 9],
    [1],
    [11, 19],
    [5, 18],
    [21, 22, 20],
    [7, 2],
    [12, 24, 8],
    [6],
    [26, 9],
    [7, 26],
    [8, 27],
    [6],
    [28, 29, 30]]

/-- The earlier neighbours of `k`. -/
def earlierOf (k : Nat) : List Nat := qEarlier.getD k []

/-- Crossing edges of `c` among the edges of `Q` whose larger end is below `k`. -/
def cutpart (c k : Nat) : Nat :=
  qEdges.countP (fun e => decide (e.2 < k) && (c.testBit e.1 != c.testBit e.2))

/-- Crossing edges at the vertex `k` (to its earlier neighbours). -/
def incCut (c k : Nat) : Nat :=
  (earlierOf k).countP (fun a => c.testBit a != c.testBit k)

/-- One search level: decide vertex `k` for every listed mask, keeping cuts at most three. -/
def shoreStep (k : Nat) (S : List (Nat × Nat)) : List (Nat × Nat) :=
  S.flatMap (fun p =>
    [(p.1, p.2 + incCut p.1 k), (p.1 ||| 2 ^ k, p.2 + incCut (p.1 ||| 2 ^ k) k)].filter
      (fun q => decide (q.2 ≤ 3)))

/-- Run the levels `a, ..., a + n - 1` from the listed masks `S`. -/
def shoreRunFrom (a : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, S => S
  | n + 1, S => shoreStep (a + n) (shoreRunFrom a n S)

/-- The masks on the first `k` vertices, with their cuts. -/
def shoreRun (k : Nat) : List (Nat × Nat) := shoreRunFrom 0 k [(0, 0)]

/-! ## Basic facts about `cutpart` -/

theorem qEarlier_spec : ∀ k, k < 32 →
    earlierOf k = (qEdges.filter (fun e => decide (e.2 = k))).map (fun e => e.1) := by
  decide +kernel

theorem qEdges_order : ∀ e ∈ qEdges, e.1 < e.2 ∧ e.2 < 32 := by
  decide +kernel

theorem countP_split_lt (L : List (Nat × Nat)) (k : Nat) (p : Nat × Nat → Bool) :
    L.countP (fun e => decide (e.2 < k + 1) && p e) =
      L.countP (fun e => decide (e.2 < k) && p e) + L.countP (fun e => decide (e.2 = k) && p e) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hpt : (if (decide (x.2 < k + 1) && p x) = true then 1 else 0) =
        (if (decide (x.2 < k) && p x) = true then 1 else 0) +
          (if (decide (x.2 = k) && p x) = true then 1 else 0) := by
      by_cases h1 : x.2 < k
      · have h2 : ¬ x.2 = k := by omega
        have h3 : x.2 < k + 1 := by omega
        have e1 : (decide (x.2 < k + 1) && p x) = (decide (x.2 < k) && p x) := by simp [h1, h3]
        have e2 : (decide (x.2 = k) && p x) = false := by simp [h2]
        rw [e1, e2]
        simp
      · by_cases h2 : x.2 = k
        · have h3 : x.2 < k + 1 := by omega
          have e1 : (decide (x.2 < k + 1) && p x) = (decide (x.2 = k) && p x) := by simp [h2]
          have e2 : (decide (x.2 < k) && p x) = false := by simp [h1]
          rw [e1, e2]
          simp
        · have h3 : ¬ x.2 < k + 1 := by omega
          have e1 : (decide (x.2 < k + 1) && p x) = false := by simp [h3]
          have e2 : (decide (x.2 < k) && p x) = false := by simp [h1]
          have e3 : (decide (x.2 = k) && p x) = false := by simp [h2]
          rw [e1, e2, e3]
          simp
    simp only [List.countP_cons, ih]
    rw [hpt]
    omega

theorem cutpart_zero (c : Nat) : cutpart c 0 = 0 := by
  unfold cutpart
  rw [List.countP_eq_zero]
  intro e _
  simp

theorem cutpart_congr (c c' k : Nat) (h : ∀ i, i < k → c.testBit i = c'.testBit i) :
    cutpart c k = cutpart c' k := by
  unfold cutpart
  apply List.countP_congr
  intro e he
  have hlt := qEdges_order e he
  by_cases h2 : e.2 < k
  · have h1 : e.1 < k := by omega
    simp [h2, h e.1 h1, h e.2 h2]
  · simp [h2]

theorem cutpart_mono (c k K : Nat) (hkK : k ≤ K) : cutpart c k ≤ cutpart c K := by
  unfold cutpart
  apply List.countP_mono_left
  intro e _ he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢
  exact ⟨by omega, he.2⟩

theorem cutpart_succ (c k : Nat) (hk : k < 32) :
    cutpart c (k + 1) = cutpart c k + incCut c k := by
  unfold cutpart incCut
  rw [countP_split_lt]
  congr 1
  rw [qEarlier_spec k hk, List.countP_map, List.countP_filter]
  apply List.countP_congr
  intro e _
  by_cases h : e.2 = k
  · simp [h]
  · simp [h]

/-- The listed masks on `k` vertices, from the valid masks below `2 ^ k`: completeness. -/
theorem shoreRun_complete (m : Nat) (hm : cutpart m 32 ≤ 3) :
    ∀ k, k ≤ 32 → (m &&& (2 ^ k - 1), cutpart (m &&& (2 ^ k - 1)) k) ∈ shoreRun k
  | 0, _ => by
      have h0 : (2 : Nat) ^ 0 - 1 = 0 := rfl
      rw [h0, Nat.and_zero, cutpart_zero]
      simp [shoreRun, shoreRunFrom]
  | k + 1, hk => by
      have ih := shoreRun_complete m hm k (by omega)
      have hsucc : shoreRun (k + 1) = shoreStep k (shoreRun k) := by
        simp only [shoreRun, shoreRunFrom, Nat.zero_add]
      rw [hsucc]
      unfold shoreStep
      apply List.mem_flatMap.mpr
      refine ⟨_, ih, ?_⟩
      have hr' := and_succ_split m k
      have hcongr : ∀ i, i < k + 1 → (m &&& (2 ^ (k + 1) - 1)).testBit i = m.testBit i := by
        intro i hi
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
        simp [hi]
      have hle : cutpart (m &&& (2 ^ (k + 1) - 1)) (k + 1) ≤ 3 := by
        rw [cutpart_congr _ m (k + 1) hcongr]
        exact Nat.le_trans (cutpart_mono m (k + 1) 32 (by omega)) hm
      have hk32 : k < 32 := by omega
      rcases and_pow_cases m k with h0 | h1
      · have e : m &&& (2 ^ (k + 1) - 1) = m &&& (2 ^ k - 1) := by
          rw [hr', h0, Nat.or_zero]
        rw [e] at hle ⊢
        have hc := cutpart_succ (m &&& (2 ^ k - 1)) k hk32
        rw [hc] at hle ⊢
        exact List.mem_filter.mpr ⟨List.mem_cons_self, by simpa using hle⟩
      · have e : m &&& (2 ^ (k + 1) - 1) = (m &&& (2 ^ k - 1)) ||| 2 ^ k := by
          rw [hr', h1]
        rw [e] at hle ⊢
        have hc1 := cutpart_succ ((m &&& (2 ^ k - 1)) ||| 2 ^ k) k hk32
        have hc2 : cutpart ((m &&& (2 ^ k - 1)) ||| 2 ^ k) k = cutpart (m &&& (2 ^ k - 1)) k := by
          apply cutpart_congr
          intro i hi
          rw [Nat.testBit_or, Nat.testBit_two_pow]
          simp [show k ≠ i by omega]
        rw [hc1, hc2] at hle ⊢
        exact List.mem_filter.mpr
          ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _), by simpa using hle⟩

/-- The masks with cut at most three, with their cut (empty and full sets included). -/
def shoreList : List (Nat × Nat) :=
  [
    (0, 0), (2147483648, 3), (1073741824, 2), (3221225472, 3), (536870912, 3), (268435456, 3), (134217728, 3), (67108864, 3), (33554432, 3), (16777216, 3),
    (8388608, 3), (4194304, 3), (2097152, 3), (1048576, 2), (9437184, 3), (524288, 3), (262144, 3), (131072, 3), (65536, 3), (32768, 3), (16384, 3), (8192, 3),
    (4096, 3), (2048, 3), (1024, 3), (512, 2), (134218240, 3), (524800, 3), (256, 3), (128, 3), (64, 3), (1073741888, 3), (4227858752, 3), (4227859264, 3),
    (32, 3), (16, 3), (8, 3), (4, 2), (16777220, 3), (20, 3), (2, 3), (1048578, 3), (16517122, 3), (16517634, 3), (4294967294, 3), (1, 3), (4278449661, 3),
    (4278450173, 3), (4293918717, 3), (4294967293, 3), (4294967275, 3), (4278190075, 3), (4294967291, 2), (4294967287, 3), (4294967279, 3), (4294967263, 3),
    (67108031, 3), (67108543, 3), (3221225407, 3), (4294967231, 3), (4294967167, 3), (4294967039, 3), (4294442495, 3), (4160749055, 3), (4294966783, 2), (4294966271, 3),
    (4294965247, 3), (4294963199, 3), (4294959103, 3), (4294950911, 3), (4294934527, 3), (4294901759, 3), (4294836223, 3), (4294705151, 3), (4294443007, 3),
    (4285530111, 3), (4293918719, 2), (4292870143, 3), (4290772991, 3), (4286578687, 3), (4278190079, 3), (4261412863, 3), (4227858431, 3), (4160749567, 3),
    (4026531839, 3), (3758096383, 3), (1073741823, 3), (3221225471, 2), (2147483647, 3), (4294967295, 0)]

theorem shoreRun_32 : shoreRun 32 = shoreList := by
  decide +kernel

theorem shore_mem (m : Nat) (hm : m < 2 ^ 32) (hc : cutpart m 32 ≤ 3) :
    (m, cutpart m 32) ∈ shoreList := by
  have h := shoreRun_complete m hc 32 (Nat.le_refl 32)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hm, shoreRun_32] at h
  exact h

end SnarkBounds.CC4SevenQShore
