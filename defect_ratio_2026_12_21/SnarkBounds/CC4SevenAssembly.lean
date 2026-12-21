module

public import SnarkBounds.PaperStatements
public import SnarkBounds.CC4SevenQCutAdmissible
public import SnarkBounds.CC4SevenChargeGlobal
public import SnarkBounds.CC4SevenAttain
public import SnarkBounds.CC4SevenExactFour

@[expose] public section


/-!
# Unconditional cc=4 paper theorems

This module discharges the four obligations `CC4SevenOpen*` of `CC4SevenEighths.lean` and
instantiates the conditional paper statements of `PaperStatements.lean`:

* `cc4SevenOpenQCutAdmissible_proved` (`CC4SevenQCutAdmissible.lean`);
* `SnarkBounds.CC4SevenCharge.cc4Seven_uncoveredLower_proved` (`CC4SevenChargeGlobal.lean`);
* `cc4SevenOpenAttained_proved` (`CC4SevenAttain.lean`);
* `cc4SevenOpenExactFour_proved` (`CC4SevenExactFour.lean`).

The theorems below are the paper statements `CC4SevenTransferStatement` (`thm:cc4-transfer`),
`CC4SevenIntervalStatement` (`thm:cc4-interval`) and `CC4SevenEndpointStatement`
(`cor:c4endpoint`), with no hypotheses.  They are named `cc4Seven_*`; the earlier `[82/93,1)`
construction (`cc4_interval`, which depended on a sorry) has been removed.
The Section 7 theorem `thm:cc4-interval` of `defect_ratio.tex` is `cc4Seven_paperInterval`.
-/

namespace SnarkBounds

/-- `thm:cc4-transfer`, unconditional. -/
theorem cc4Seven_transfer : CC4SevenTransferStatement :=
  cc4Seven_transfer_of_open cc4SevenOpenQCutAdmissible_proved
    CC4SevenCharge.cc4Seven_uncoveredLower_proved cc4SevenOpenAttained_proved

/-- `thm:cc4-interval`, unconditional. -/
theorem cc4Seven_interval : CC4SevenIntervalStatement :=
  cc4Seven_interval_of_open cc4SevenOpenQCutAdmissible_proved cc4SevenOpenExactFour_proved
    CC4SevenCharge.cc4Seven_uncoveredLower_proved cc4SevenOpenAttained_proved

/-- `cor:c4endpoint`, unconditional. -/
theorem cc4Seven_endpoint : CC4SevenEndpointStatement :=
  cc4Seven_endpoint_of_open cc4SevenOpenQCutAdmissible_proved cc4SevenOpenExactFour_proved
    CC4SevenCharge.cc4Seven_uncoveredLower_proved cc4SevenOpenAttained_proved

/-- `thm:cc4-interval` of `defect_ratio.tex` (Section 7), unconditional, in the paper's form.
For every circular word `W` over `{Q,N}` with at least two letters, `G(W)` is cubic, has
girth five, is cyclically exactly four-edge-connected, and has colouring defect `6a`, where `a`
is the number of letters `Q`. Every rational `p/q` in `[7/8,1)` is `m_3` of infinitely many
such graphs, namely the explicit family `cc4SevenFamilyGraph` (`CC4SevenIntervalStatement`). -/
theorem cc4Seven_paperInterval :
    (∀ (n : Nat) [NeZero n], 2 ≤ n → ∀ W : Fin n → CC4SevenLetter,
      IsCubic (fourPoleCircularGraph cc4SevenPole W) ∧
      (fourPoleCircularGraph cc4SevenPole W).girth = 5 ∧
      CyclicallyExactly (fourPoleCircularGraph cc4SevenPole W) 4 ∧
      ColouringDefectEq (fourPoleCircularGraph cc4SevenPole W) (6 * cc4SevenQCount W)) ∧
    CC4SevenIntervalStatement := by
  refine ⟨fun n _ hn W => ?_, cc4Seven_interval⟩
  obtain ⟨hc, _, _⟩ := cc4Seven_closure cc4SevenOpenQCutAdmissible_proved hn W
  obtain ⟨hcc, hg⟩ := cc4SevenOpenExactFour_proved n hn W
  obtain ⟨_, hd, _⟩ := cc4Seven_transfer n hn W
  exact ⟨hc, hg, hcc, hd⟩

end SnarkBounds
