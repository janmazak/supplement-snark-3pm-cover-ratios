module

public import SnarkBounds.CC5TransferCoordinates
public import SnarkBounds.CC5Popcount

@[expose] public section


/-
CC5 transfer matching-profile tables (146 rows) with closed validity checks.

Dedup note: this leaf does NOT redeclare the 4096-entry transfer potential,
the 12-bit encode/decode helpers, or the terminal-coordinate maps. Those live
in SnarkBounds.CC5TransferCoordinates and are reused here directly:
potential via certTransferPotential, boundary packing via certBoundary12Pack,
edges via certEdgePairs, terminals via certTerminalVertex/certTerminalBitIndex.
Only the 146-row matching-profile data (edge bits, masks, profile costs) and
the profile/transition validity checks live in this leaf.

Downstream: these tables unblock cc5Lift_restricted_charged_uncovered_lower
(SnarkBounds.CC5Matching, 22 * n <= sum chargedUncovered) via the chain
146 profiles -> compatibility/transition cost ->
11 <= 2 * cost + potSrc - potDst -> reflection of arbitrary restricted
block states -> telescope to 22 * n.
-/

set_option maxRecDepth 200000

namespace SnarkBounds

def certMatchingEdgeBits : Array UInt64 := #[
  4857398405, 5008393349, 4591060037, 2259027013, 8937407494, 2226521094, 4857398298, 5008393242,
  9203745842, 4975887410, 9204143236, 4976284804, 8937804868, 2226918468, 4857795672, 5008790616,
  5654127749, 26323657861, 3322094725, 26057319493, 19346433093, 19497428037, 19464922118, 5654127642,
  26323657754, 3322094618, 10000475186, 3289588786, 26442146866, 4861338785, 5012333729, 4595000330,
  2262967306, 8941347874, 2230461474, 5658265761, 26327795873, 3326232737, 26061457418, 19350571018,
  19501565962, 19469060130, 10000894084, 3290007684, 26442565764, 19465340996, 5654546520, 26324076632,
  3322513496, 4861757576, 5012752520, 4595419208, 2263386184, 9208105120, 4980246688, 5658663048,
  26328193160, 3326630024, 26061854792, 19350968392, 19501963336, 10005010592, 3294124192, 26446682272,
  5654331781, 26323861893, 3322298757, 26057523525, 19346637125, 19497632069, 19465126150, 5654331674,
  26323861786, 3322298650, 10000679218, 3289792818, 26442350898, 9204171140, 4976312708, 8937832772,
  2226946372, 4857823576, 5008818520, 10001076612, 3290190212, 26442748292, 19465523524, 5654729048,
  26324259160, 3322696024, 5658272161, 26327802273, 3326239137, 26061463818, 19350577418, 19501572362,
  19469066530, 10000900484, 3290014084, 26442572164, 19465347396, 5654552920, 26324083032, 3322519896,
  4861763976, 5012758920, 4595425608, 2263392584, 9208111520, 4980253088, 4857271941, 5008266885,
  4590933573, 2258900549, 8937281030, 2226394630, 4857271834, 5008266778, 9203619378, 4975760946,
  5654022789, 26323552901, 3321989765, 26057214533, 19346328133, 19497323077, 19464817158, 5654022682,
  26323552794, 3321989658, 10000370226, 3289483826, 26442041906, 4861233825, 5012228769, 4594895370,
  2262862346, 8941242914, 2230356514, 5658139297, 26327669409, 3326106273, 26061330954, 19350444554,
  19501439498, 19468933666,
]

theorem certMatchingEdgeBits_size : certMatchingEdgeBits.size = 146 := by rfl

def certMatchingMasks : Array UInt32 := #[
  31, 7, 11, 19, 7, 31, 31, 7, 19, 11, 21, 13, 1, 25, 25, 1,
  13, 21, 21, 1, 25, 1, 13, 13, 21, 21, 1, 25, 1, 25, 1, 13,
  21, 1, 25, 11, 19, 19, 7, 31, 7, 11, 7, 31, 7, 11, 11, 19,
  19, 31, 7, 11, 19, 19, 11, 13, 21, 21, 1, 25, 1, 1, 25, 1,
  14, 22, 22, 2, 26, 2, 14, 14, 22, 22, 2, 26, 2, 22, 14, 2,
  26, 26, 2, 4, 28, 4, 8, 8, 16, 16, 8, 16, 16, 4, 28, 4,
  8, 4, 28, 4, 8, 8, 16, 16, 28, 4, 8, 16, 16, 8, 28, 4,
  8, 16, 4, 28, 28, 4, 16, 8, 14, 22, 22, 2, 26, 2, 14, 14,
  22, 22, 2, 26, 2, 26, 2, 14, 22, 2, 26, 8, 16, 16, 4, 28,
  4, 8,
]

theorem certMatchingMasks_size : certMatchingMasks.size = 146 := by rfl

def certProfileCostDataPart00 : Array UInt8 := #[
  5, 3, 3, 4, 4, 5, 5, 3, 4, 5, 6, 4, 4, 2, 2, 3,
  3, 4, 4, 3, 2, 4, 3, 4, 2, 4, 4, 3, 2, 3, 3, 2,
  3, 4, 4, 4, 3, 3, 5, 3, 3, 4, 4, 2, 2, 3, 3, 3,
  4, 3, 4, 6, 3, 5, 6, 5, 4, 6, 5, 4, 3, 2, 3, 5,
  4, 2, 3, 3, 4, 4, 4, 2, 2, 2, 2, 3, 4, 2, 3, 3,
  5, 4, 3, 5, 4, 6, 5, 4, 2, 4, 3, 2, 5, 4, 3, 5,
  5, 3, 5, 6, 4, 5, 7, 5, 2, 3, 5, 3, 5, 3, 5, 6,
  3, 4, 3, 5, 2, 4, 5, 5, 3, 2, 3, 3, 3, 4, 3, 5,
  4, 2, 3, 4, 2, 2, 2, 3, 4, 4, 4, 2, 5, 3, 4, 4,
  5, 4, 4, 6, 2, 4, 3, 2, 4, 6, 5, 4, 6, 5, 4, 6,
  6, 4, 4, 5, 2, 3, 5, 3, 4, 5, 7, 5, 6, 4, 5, 6,
  4, 3, 2, 4, 3, 2, 3, 3, 2, 4, 5, 5, 4, 4, 3, 5,
  4, 2, 2, 3, 4, 5, 5, 3, 5, 6, 6, 4, 6, 4, 4, 5,
  2, 3, 3, 2, 2, 4, 3, 4, 3, 5, 4, 4, 4, 5, 5, 4,
  2, 3, 3, 3, 3, 3, 5, 3, 4, 4, 5, 3, 4, 5, 5, 5,
  3, 2, 3, 5, 3, 5, 6, 5, 4, 6, 6, 5, 5, 4, 5, 7,
]

theorem certProfileCostDataPart00_size : certProfileCostDataPart00.size = 256 := by rfl

def certProfileCostDataPart01 : Array UInt8 := #[
  3, 4, 4, 3, 2, 4, 3, 4, 2, 4, 4, 3, 2, 3, 3, 2,
  4, 6, 3, 4, 4, 5, 4, 6, 4, 5, 3, 5, 3, 5, 2, 3,
  4, 3, 3, 4, 3, 4, 3, 5, 2, 4, 2, 4, 3, 2, 2, 3,
  3, 4, 4, 6, 4, 6, 5, 6, 3, 5, 4, 5, 2, 3, 3, 5,
  2, 4, 3, 4, 4, 5, 2, 4, 2, 3, 3, 2, 2, 4, 4, 4,
  4, 5, 4, 6, 5, 7, 4, 5, 3, 5, 2, 3, 4, 5, 4, 6,
  3, 4, 3, 5, 2, 4, 5, 5, 3, 2, 4, 3, 4, 4, 3, 5,
  4, 6, 5, 6, 4, 5, 5, 7, 2, 3, 3, 5, 4, 6, 5, 6,
  2, 4, 2, 3, 2, 3, 3, 2, 4, 5, 2, 4, 3, 5, 3, 4,
  4, 5, 4, 5, 3, 5, 2, 3, 5, 7, 4, 5, 5, 6, 4, 6,
  4, 3, 2, 4, 3, 2, 4, 3, 2, 4, 5, 5, 4, 4, 3, 5,
  3, 5, 4, 5, 2, 3, 3, 5, 4, 5, 5, 7, 4, 6, 5, 6,
  2, 3, 3, 2, 2, 4, 4, 4, 3, 5, 4, 4, 4, 5, 5, 4,
  3, 5, 2, 3, 4, 5, 4, 6, 5, 6, 4, 6, 5, 7, 4, 5,
  3, 2, 2, 3, 4, 4, 3, 5, 3, 4, 3, 5, 5, 4, 4, 5,
  2, 3, 3, 5, 4, 6, 5, 6, 4, 6, 5, 6, 4, 5, 5, 7,
]

theorem certProfileCostDataPart01_size : certProfileCostDataPart01.size = 256 := by rfl

def certProfileCostDataPart02 : Array UInt8 := #[
  3, 4, 4, 4, 3, 3, 5, 3, 3, 4, 4, 2, 2, 3, 3, 3,
  4, 3, 3, 4, 3, 4, 3, 5, 2, 4, 2, 4, 3, 2, 2, 3,
  4, 3, 5, 4, 4, 3, 6, 5, 3, 2, 5, 4, 3, 2, 4, 3,
  4, 4, 4, 6, 3, 5, 6, 6, 2, 4, 6, 5, 3, 3, 3, 5,
  3, 3, 4, 3, 3, 2, 5, 4, 4, 3, 3, 2, 3, 4, 4, 3,
  3, 4, 3, 5, 2, 4, 5, 5, 3, 5, 3, 3, 3, 4, 3, 5,
  5, 3, 6, 6, 5, 5, 7, 5, 3, 3, 5, 3, 5, 3, 6, 6,
  3, 5, 5, 6, 4, 5, 5, 7, 2, 3, 3, 5, 3, 5, 6, 6,
  3, 2, 3, 2, 4, 3, 3, 2, 3, 2, 5, 4, 4, 4, 4, 3,
  4, 4, 2, 4, 3, 5, 3, 3, 2, 4, 5, 5, 4, 4, 3, 5,
  4, 2, 5, 6, 3, 3, 5, 3, 5, 5, 7, 5, 5, 3, 6, 6,
  2, 4, 4, 5, 2, 3, 3, 5, 4, 5, 5, 7, 3, 5, 5, 6,
  2, 3, 3, 3, 3, 3, 5, 3, 4, 4, 5, 3, 4, 5, 5, 5,
  3, 2, 2, 3, 4, 4, 3, 5, 4, 4, 3, 5, 5, 4, 4, 5,
  3, 2, 4, 3, 4, 3, 6, 6, 4, 3, 6, 5, 5, 4, 6, 5,
  3, 3, 3, 5, 3, 5, 6, 6, 3, 5, 6, 6, 5, 5, 5, 7,
]

theorem certProfileCostDataPart02_size : certProfileCostDataPart02.size = 256 := by rfl

def certProfileCostDataPart03 : Array UInt8 := #[
  4, 3, 4, 6, 3, 5, 6, 5, 4, 6, 5, 4, 3, 2, 3, 5,
  3, 4, 4, 6, 4, 6, 5, 6, 3, 5, 4, 5, 2, 3, 3, 5,
  4, 4, 4, 6, 3, 5, 6, 6, 2, 4, 6, 5, 3, 3, 3, 5,
  6, 6, 6, 8, 5, 7, 8, 8, 4, 6, 8, 7, 5, 5, 5, 7,
  3, 4, 3, 5, 2, 4, 5, 5, 3, 5, 3, 3, 3, 4, 3, 5,
  5, 6, 5, 7, 4, 6, 7, 7, 5, 7, 5, 5, 5, 6, 5, 7,
  6, 5, 6, 8, 5, 7, 8, 7, 3, 5, 6, 5, 6, 5, 6, 8,
  5, 6, 6, 8, 5, 7, 7, 8, 3, 5, 5, 6, 5, 6, 6, 8,
  4, 3, 2, 4, 3, 5, 3, 3, 2, 4, 5, 5, 4, 4, 3, 5,
  6, 5, 4, 6, 5, 7, 5, 5, 4, 6, 7, 7, 6, 6, 5, 7,
  5, 4, 6, 8, 3, 5, 6, 5, 5, 7, 8, 7, 6, 5, 6, 8,
  4, 5, 5, 7, 3, 5, 5, 6, 5, 7, 7, 8, 5, 6, 6, 8,
  3, 2, 3, 5, 3, 5, 6, 5, 4, 6, 6, 5, 5, 4, 5, 7,
  2, 3, 3, 5, 4, 6, 5, 6, 4, 6, 5, 6, 4, 5, 5, 7,
  3, 3, 3, 5, 3, 5, 6, 6, 3, 5, 6, 6, 5, 5, 5, 7,
  5, 5, 5, 7, 5, 7, 8, 8, 5, 7, 8, 8, 7, 7, 7, 9,
]

theorem certProfileCostDataPart03_size : certProfileCostDataPart03.size = 256 := by rfl

def certProfileCostDataPart04 : Array UInt8 := #[
  4, 2, 3, 3, 4, 4, 4, 2, 2, 2, 2, 3, 4, 2, 3, 3,
  2, 4, 3, 4, 4, 5, 2, 4, 2, 3, 3, 2, 2, 4, 4, 4,
  3, 3, 4, 3, 3, 2, 5, 4, 4, 3, 3, 2, 3, 4, 4, 3,
  3, 4, 3, 5, 2, 4, 5, 5, 3, 5, 3, 3, 3, 4, 3, 5,
  4, 4, 3, 2, 5, 4, 5, 6, 3, 2, 3, 4, 5, 5, 4, 3,
  4, 5, 2, 4, 4, 6, 5, 6, 2, 4, 3, 4, 5, 6, 3, 5,
  4, 2, 5, 5, 5, 5, 7, 5, 3, 3, 5, 3, 5, 3, 6, 6,
  2, 4, 4, 5, 6, 6, 5, 7, 4, 4, 3, 5, 3, 5, 5, 6,
  2, 2, 4, 3, 3, 2, 3, 4, 4, 3, 4, 3, 4, 4, 3, 2,
  2, 3, 3, 5, 2, 4, 3, 4, 3, 5, 4, 4, 4, 5, 2, 4,
  2, 3, 3, 3, 3, 3, 5, 3, 4, 4, 5, 3, 4, 2, 5, 5,
  3, 2, 2, 3, 4, 4, 3, 5, 3, 4, 3, 5, 2, 4, 4, 5,
  4, 2, 3, 3, 5, 5, 5, 3, 4, 4, 4, 2, 6, 4, 5, 5,
  2, 4, 4, 4, 5, 6, 3, 5, 4, 5, 2, 4, 4, 6, 6, 6,
  3, 4, 4, 3, 4, 3, 6, 5, 3, 2, 5, 4, 5, 6, 6, 5,
  3, 4, 3, 5, 3, 5, 6, 6, 2, 4, 5, 5, 5, 6, 5, 7,
]

theorem certProfileCostDataPart04_size : certProfileCostDataPart04.size = 256 := by rfl

def certProfileCostDataPart05 : Array UInt8 := #[
  5, 4, 3, 5, 4, 6, 5, 4, 2, 4, 3, 2, 5, 4, 3, 5,
  4, 5, 4, 6, 5, 7, 4, 5, 3, 5, 2, 3, 4, 5, 4, 6,
  3, 4, 3, 5, 2, 4, 5, 5, 3, 5, 3, 3, 3, 4, 3, 5,
  5, 6, 5, 7, 4, 6, 7, 7, 5, 7, 5, 5, 5, 6, 5, 7,
  4, 5, 2, 4, 4, 6, 5, 6, 2, 4, 3, 4, 5, 6, 3, 5,
  6, 7, 4, 6, 6, 8, 7, 8, 4, 6, 5, 6, 7, 8, 5, 7,
  5, 4, 5, 7, 5, 7, 8, 7, 4, 5, 6, 5, 6, 5, 6, 8,
  4, 5, 5, 7, 6, 8, 7, 8, 4, 6, 5, 6, 5, 6, 6, 8,
  2, 3, 3, 5, 2, 4, 4, 4, 3, 5, 4, 4, 4, 5, 2, 4,
  4, 5, 5, 7, 4, 6, 5, 6, 5, 7, 6, 6, 6, 7, 4, 6,
  3, 2, 3, 5, 3, 5, 6, 5, 4, 6, 6, 5, 5, 4, 5, 7,
  2, 3, 3, 5, 4, 6, 5, 6, 4, 6, 5, 6, 4, 5, 5, 7,
  5, 4, 3, 5, 5, 7, 6, 5, 4, 6, 5, 4, 7, 6, 5, 7,
  4, 5, 4, 6, 6, 8, 5, 6, 5, 7, 4, 5, 6, 7, 6, 8,
  3, 4, 3, 5, 3, 5, 6, 6, 2, 4, 5, 5, 5, 6, 5, 7,
  5, 6, 5, 7, 5, 7, 8, 8, 4, 6, 7, 7, 7, 8, 7, 9,
]

theorem certProfileCostDataPart05_size : certProfileCostDataPart05.size = 256 := by rfl

def certProfileCostDataPart06 : Array UInt8 := #[
  5, 3, 5, 6, 4, 5, 7, 5, 2, 3, 5, 3, 5, 3, 5, 6,
  3, 4, 3, 5, 2, 4, 5, 5, 3, 2, 4, 3, 4, 4, 3, 5,
  5, 3, 6, 6, 5, 5, 7, 5, 3, 3, 5, 3, 5, 3, 6, 6,
  6, 5, 6, 8, 5, 7, 8, 7, 3, 5, 6, 5, 6, 5, 6, 8,
  4, 2, 5, 5, 5, 5, 7, 5, 3, 3, 5, 3, 5, 3, 6, 6,
  5, 4, 5, 7, 5, 7, 8, 7, 4, 5, 6, 5, 6, 5, 6, 8,
  7, 5, 7, 8, 7, 8, 10, 8, 5, 6, 8, 6, 8, 6, 8, 9,
  5, 5, 5, 7, 5, 7, 8, 8, 4, 5, 7, 7, 6, 6, 6, 8,
  2, 3, 3, 3, 3, 4, 5, 4, 4, 4, 5, 3, 4, 2, 5, 5,
  3, 2, 3, 5, 3, 5, 6, 5, 4, 6, 6, 5, 5, 4, 5, 7,
  5, 4, 5, 6, 5, 6, 8, 7, 5, 6, 8, 7, 7, 5, 7, 8,
  3, 3, 3, 5, 3, 5, 6, 7, 3, 5, 7, 6, 5, 5, 5, 7,
  5, 4, 5, 6, 5, 6, 8, 6, 4, 5, 7, 5, 7, 5, 7, 8,
  3, 4, 3, 5, 3, 5, 6, 6, 2, 4, 5, 5, 5, 6, 5, 7,
  5, 3, 6, 6, 6, 6, 8, 6, 5, 5, 7, 5, 7, 5, 8, 8,
  6, 5, 6, 8, 6, 8, 9, 8, 5, 7, 8, 7, 8, 7, 8, 10,
]

theorem certProfileCostDataPart06_size : certProfileCostDataPart06.size = 256 := by rfl

def certProfileCostDataPart07 : Array UInt8 := #[
  3, 4, 3, 5, 2, 4, 5, 5, 3, 2, 3, 3, 3, 4, 3, 5,
  4, 6, 5, 6, 4, 5, 5, 7, 2, 3, 3, 5, 4, 6, 5, 6,
  3, 5, 5, 6, 4, 5, 5, 7, 2, 3, 3, 5, 3, 5, 6, 6,
  5, 6, 6, 8, 5, 7, 7, 8, 3, 5, 5, 6, 5, 6, 6, 8,
  2, 4, 4, 5, 6, 6, 5, 7, 4, 4, 3, 5, 3, 5, 5, 6,
  4, 5, 5, 7, 6, 8, 7, 8, 4, 6, 5, 6, 5, 6, 6, 8,
  5, 5, 5, 7, 5, 7, 8, 8, 4, 5, 7, 7, 6, 6, 6, 8,
  5, 7, 7, 8, 7, 8, 8, 10, 5, 6, 6, 8, 6, 8, 8, 9,
  3, 2, 2, 3, 4, 4, 4, 5, 3, 4, 3, 5, 2, 4, 4, 5,
  2, 3, 3, 5, 4, 6, 5, 6, 4, 6, 5, 6, 4, 5, 5, 7,
  3, 3, 3, 5, 3, 5, 7, 6, 3, 5, 6, 6, 5, 5, 5, 7,
  3, 5, 5, 6, 5, 6, 7, 8, 5, 6, 6, 8, 5, 7, 7, 8,
  3, 4, 3, 5, 3, 5, 6, 6, 2, 4, 5, 5, 5, 6, 5, 7,
  4, 6, 5, 6, 5, 6, 6, 8, 4, 5, 5, 7, 6, 8, 7, 8,
  3, 5, 6, 6, 5, 6, 6, 8, 4, 5, 5, 7, 5, 7, 8, 8,
  5, 6, 6, 8, 6, 8, 8, 9, 5, 7, 7, 8, 7, 8, 8, 10,
]

theorem certProfileCostDataPart07_size : certProfileCostDataPart07.size = 256 := by rfl

def certProfileCostDataPart08 : Array UInt8 := #[
  4, 2, 3, 4, 2, 2, 2, 3, 4, 4, 4, 2, 5, 3, 4, 4,
  2, 4, 2, 3, 2, 3, 3, 2, 4, 5, 2, 4, 3, 5, 3, 4,
  3, 2, 3, 2, 4, 3, 3, 2, 3, 2, 5, 4, 4, 4, 4, 3,
  4, 3, 2, 4, 3, 5, 3, 3, 2, 4, 5, 5, 4, 4, 3, 5,
  2, 2, 4, 3, 3, 2, 3, 4, 4, 3, 4, 3, 4, 4, 3, 2,
  2, 3, 3, 5, 2, 4, 4, 4, 3, 5, 4, 4, 4, 5, 2, 4,
  2, 3, 3, 3, 3, 4, 5, 4, 4, 4, 5, 3, 4, 2, 5, 5,
  3, 2, 2, 3, 4, 4, 4, 5, 3, 4, 3, 5, 2, 4, 4, 5,
  4, 4, 3, 2, 4, 3, 4, 3, 6, 5, 6, 5, 5, 5, 4, 3,
  4, 5, 2, 4, 3, 5, 4, 4, 5, 7, 6, 6, 5, 6, 3, 5,
  4, 2, 5, 5, 4, 4, 5, 3, 6, 6, 7, 5, 5, 3, 6, 6,
  2, 4, 4, 5, 3, 4, 3, 5, 5, 6, 5, 7, 3, 5, 5, 6,
  5, 3, 4, 4, 4, 4, 4, 2, 5, 5, 5, 3, 7, 5, 6, 6,
  3, 5, 4, 4, 4, 5, 2, 4, 5, 6, 3, 5, 5, 7, 5, 6,
  4, 3, 4, 3, 3, 2, 5, 4, 4, 3, 6, 5, 6, 5, 6, 5,
  4, 4, 3, 5, 2, 4, 5, 5, 3, 5, 6, 6, 6, 6, 5, 7,
]

theorem certProfileCostDataPart08_size : certProfileCostDataPart08.size = 256 := by rfl

def certProfileCostDataPart09 : Array UInt8 := #[
  5, 4, 4, 6, 2, 4, 3, 2, 4, 6, 5, 4, 6, 5, 4, 6,
  4, 5, 4, 5, 3, 5, 2, 3, 5, 7, 4, 5, 5, 6, 4, 6,
  4, 4, 2, 4, 3, 5, 3, 3, 2, 4, 5, 5, 4, 4, 3, 5,
  6, 5, 4, 6, 5, 7, 5, 5, 4, 6, 7, 7, 6, 6, 5, 7,
  2, 3, 3, 5, 2, 4, 3, 4, 3, 5, 4, 4, 4, 5, 2, 4,
  4, 5, 5, 7, 4, 6, 5, 6, 5, 7, 6, 6, 6, 7, 4, 6,
  3, 2, 3, 5, 3, 5, 6, 5, 4, 6, 6, 5, 5, 4, 5, 7,
  2, 3, 3, 5, 4, 6, 5, 6, 4, 6, 5, 6, 4, 5, 5, 7,
  4, 5, 2, 4, 3, 5, 4, 4, 5, 7, 6, 6, 5, 6, 3, 5,
  6, 7, 4, 6, 5, 7, 6, 6, 7, 9, 8, 8, 7, 8, 5, 7,
  5, 4, 5, 7, 4, 6, 6, 5, 6, 8, 8, 7, 6, 5, 6, 8,
  4, 5, 5, 7, 4, 6, 5, 6, 6, 8, 7, 8, 5, 6, 6, 8,
  6, 5, 4, 6, 4, 6, 5, 4, 5, 7, 6, 5, 8, 7, 6, 8,
  5, 6, 4, 6, 5, 7, 4, 5, 6, 8, 5, 6, 7, 8, 6, 8,
  4, 4, 3, 5, 2, 4, 5, 5, 3, 5, 6, 6, 6, 6, 5, 7,
  6, 6, 5, 7, 4, 6, 7, 7, 5, 7, 8, 8, 8, 8, 7, 9,
]

theorem certProfileCostDataPart09_size : certProfileCostDataPart09.size = 256 := by rfl

def certProfileCostDataPart10 : Array UInt8 := #[
  6, 4, 4, 5, 2, 3, 5, 3, 4, 5, 7, 5, 6, 4, 5, 6,
  4, 3, 2, 4, 3, 2, 4, 3, 2, 4, 5, 5, 4, 4, 3, 5,
  4, 2, 5, 6, 3, 3, 5, 3, 5, 5, 7, 5, 5, 3, 6, 6,
  5, 4, 6, 8, 3, 5, 6, 5, 5, 7, 8, 7, 6, 5, 6, 8,
  2, 3, 3, 3, 3, 3, 5, 3, 4, 4, 5, 3, 4, 2, 5, 5,
  3, 2, 3, 5, 3, 5, 6, 5, 4, 6, 6, 5, 5, 4, 5, 7,
  5, 4, 5, 6, 5, 6, 8, 7, 5, 6, 8, 7, 7, 5, 7, 8,
  3, 3, 3, 5, 3, 5, 7, 6, 3, 5, 6, 6, 5, 5, 5, 7,
  4, 2, 5, 5, 4, 4, 5, 3, 6, 6, 7, 5, 5, 3, 6, 6,
  5, 4, 5, 7, 4, 6, 6, 5, 6, 8, 8, 7, 6, 5, 6, 8,
  7, 5, 7, 8, 5, 6, 8, 6, 7, 8, 10, 8, 8, 6, 8, 9,
  5, 5, 5, 7, 3, 5, 7, 6, 5, 7, 8, 8, 6, 6, 6, 8,
  6, 4, 5, 6, 4, 5, 7, 5, 5, 6, 8, 6, 8, 6, 7, 8,
  4, 4, 3, 5, 2, 4, 5, 5, 3, 5, 6, 6, 6, 6, 5, 7,
  5, 3, 6, 6, 5, 5, 7, 5, 6, 6, 8, 6, 7, 5, 8, 8,
  6, 5, 6, 8, 5, 7, 8, 7, 6, 8, 9, 8, 8, 7, 8, 10,
]

theorem certProfileCostDataPart10_size : certProfileCostDataPart10.size = 256 := by rfl

def certProfileCostDataPart11 : Array UInt8 := #[
  4, 3, 2, 4, 3, 2, 3, 3, 2, 4, 5, 5, 4, 4, 3, 5,
  3, 5, 4, 5, 2, 3, 3, 5, 4, 5, 5, 7, 4, 6, 5, 6,
  2, 4, 4, 5, 2, 3, 3, 5, 4, 5, 5, 7, 3, 5, 5, 6,
  4, 5, 5, 7, 3, 5, 5, 6, 5, 7, 7, 8, 5, 6, 6, 8,
  3, 2, 2, 3, 4, 4, 3, 5, 3, 4, 3, 5, 2, 4, 4, 5,
  2, 3, 3, 5, 4, 6, 5, 6, 4, 6, 5, 6, 4, 5, 5, 7,
  3, 3, 3, 5, 3, 5, 6, 7, 3, 5, 7, 6, 5, 5, 5, 7,
  3, 5, 5, 6, 5, 6, 7, 8, 5, 6, 6, 8, 5, 7, 7, 8,
  2, 4, 4, 5, 3, 4, 3, 5, 5, 6, 5, 7, 3, 5, 5, 6,
  4, 5, 5, 7, 4, 6, 5, 6, 6, 8, 7, 8, 5, 6, 6, 8,
  5, 5, 5, 7, 3, 5, 7, 6, 5, 7, 8, 8, 6, 6, 6, 8,
  5, 7, 7, 8, 5, 6, 6, 8, 7, 8, 8, 10, 6, 8, 8, 9,
  4, 4, 3, 5, 2, 4, 5, 5, 3, 5, 6, 6, 6, 6, 5, 7,
  4, 6, 5, 6, 4, 5, 5, 7, 5, 6, 6, 8, 6, 8, 7, 8,
  3, 5, 5, 6, 4, 5, 5, 7, 5, 6, 6, 8, 5, 7, 7, 8,
  5, 6, 6, 8, 5, 7, 7, 8, 6, 8, 8, 9, 7, 8, 8, 10,
]

theorem certProfileCostDataPart11_size : certProfileCostDataPart11.size = 256 := by rfl

def certProfileCostDataPart12 : Array UInt8 := #[
  4, 2, 2, 3, 4, 5, 5, 3, 5, 6, 6, 4, 6, 4, 4, 5,
  2, 3, 3, 2, 2, 4, 4, 4, 3, 5, 4, 4, 4, 5, 5, 4,
  2, 3, 3, 3, 3, 3, 5, 3, 4, 4, 5, 3, 4, 5, 5, 5,
  3, 2, 3, 5, 3, 5, 6, 5, 4, 6, 6, 5, 5, 4, 5, 7,
  4, 2, 3, 3, 5, 5, 5, 3, 4, 4, 4, 2, 6, 4, 5, 5,
  5, 4, 3, 5, 5, 7, 6, 5, 4, 6, 5, 4, 7, 6, 5, 7,
  5, 4, 5, 6, 5, 6, 8, 6, 4, 5, 7, 5, 7, 5, 7, 8,
  3, 4, 3, 5, 3, 5, 6, 6, 2, 4, 5, 5, 5, 6, 5, 7,
  5, 3, 4, 4, 4, 4, 4, 2, 5, 5, 5, 3, 7, 5, 6, 6,
  6, 5, 4, 6, 4, 6, 5, 4, 5, 7, 6, 5, 8, 7, 6, 8,
  6, 4, 5, 6, 4, 5, 7, 5, 5, 6, 8, 6, 8, 6, 7, 8,
  4, 4, 3, 5, 2, 4, 5, 5, 3, 5, 6, 6, 6, 6, 5, 7,
  6, 4, 4, 5, 6, 7, 7, 5, 7, 8, 8, 6, 8, 6, 6, 7,
  4, 5, 5, 4, 4, 6, 5, 6, 5, 7, 6, 6, 6, 7, 7, 6,
  4, 5, 5, 5, 5, 5, 7, 5, 6, 6, 7, 5, 6, 7, 7, 7,
  5, 4, 5, 7, 5, 7, 8, 7, 6, 8, 8, 7, 7, 6, 7, 9,
]

theorem certProfileCostDataPart12_size : certProfileCostDataPart12.size = 256 := by rfl

def certProfileCostDataPart13 : Array UInt8 := #[
  2, 3, 3, 2, 2, 4, 3, 4, 3, 5, 4, 4, 4, 5, 5, 4,
  3, 5, 2, 3, 4, 5, 4, 6, 5, 6, 4, 6, 5, 7, 4, 5,
  3, 2, 2, 3, 4, 4, 3, 5, 4, 4, 3, 5, 5, 4, 4, 5,
  2, 3, 3, 5, 4, 6, 5, 6, 4, 6, 5, 6, 4, 5, 5, 7,
  2, 4, 4, 4, 5, 6, 3, 5, 4, 5, 2, 4, 4, 6, 6, 6,
  4, 5, 4, 6, 6, 8, 5, 6, 5, 7, 4, 5, 6, 7, 6, 8,
  3, 4, 3, 5, 3, 5, 6, 6, 2, 4, 5, 5, 5, 6, 5, 7,
  4, 6, 5, 6, 5, 6, 6, 8, 4, 5, 5, 7, 6, 8, 7, 8,
  3, 5, 4, 4, 4, 5, 2, 4, 5, 6, 3, 5, 5, 7, 5, 6,
  5, 6, 4, 6, 5, 7, 4, 5, 6, 8, 5, 6, 7, 8, 6, 8,
  4, 4, 3, 5, 2, 4, 5, 5, 3, 5, 6, 6, 6, 6, 5, 7,
  4, 6, 5, 6, 4, 5, 5, 7, 5, 6, 6, 8, 6, 8, 7, 8,
  4, 5, 5, 4, 4, 6, 5, 6, 5, 7, 6, 6, 6, 7, 7, 6,
  5, 7, 4, 5, 6, 7, 6, 8, 7, 8, 6, 8, 7, 9, 6, 7,
  5, 4, 4, 5, 6, 6, 5, 7, 5, 6, 5, 7, 7, 6, 6, 7,
  4, 5, 5, 7, 6, 8, 7, 8, 6, 8, 7, 8, 6, 7, 7, 9,
]

theorem certProfileCostDataPart13_size : certProfileCostDataPart13.size = 256 := by rfl

def certProfileCostDataPart14 : Array UInt8 := #[
  2, 3, 3, 3, 3, 3, 5, 3, 4, 4, 5, 3, 4, 5, 5, 5,
  3, 2, 2, 3, 4, 4, 3, 5, 3, 4, 3, 5, 5, 4, 4, 5,
  3, 2, 4, 3, 4, 3, 6, 6, 4, 3, 6, 5, 5, 4, 6, 5,
  3, 3, 3, 5, 3, 5, 6, 6, 3, 5, 6, 6, 5, 5, 5, 7,
  3, 4, 4, 3, 4, 3, 6, 5, 3, 2, 5, 4, 5, 6, 6, 5,
  3, 4, 3, 5, 3, 5, 6, 6, 2, 4, 5, 5, 5, 6, 5, 7,
  5, 3, 6, 6, 6, 6, 8, 6, 5, 5, 7, 5, 7, 5, 8, 8,
  3, 5, 6, 6, 5, 6, 6, 8, 4, 5, 5, 7, 5, 7, 8, 8,
  4, 3, 4, 3, 3, 2, 5, 4, 4, 3, 6, 5, 6, 5, 6, 5,
  4, 4, 3, 5, 2, 4, 5, 5, 3, 5, 6, 6, 6, 6, 5, 7,
  5, 3, 6, 6, 5, 5, 7, 5, 6, 6, 8, 6, 7, 5, 8, 8,
  3, 5, 5, 6, 4, 5, 5, 7, 5, 6, 6, 8, 5, 7, 7, 8,
  4, 5, 5, 5, 5, 5, 7, 5, 6, 6, 7, 5, 6, 7, 7, 7,
  5, 4, 4, 5, 6, 6, 5, 7, 5, 6, 5, 7, 7, 6, 6, 7,
  5, 4, 6, 5, 6, 5, 8, 8, 6, 5, 8, 7, 7, 6, 8, 7,
  5, 5, 5, 7, 5, 7, 8, 8, 5, 7, 8, 8, 7, 7, 7, 9,
]

theorem certProfileCostDataPart14_size : certProfileCostDataPart14.size = 256 := by rfl

def certProfileCostDataPart15 : Array UInt8 := #[
  3, 2, 3, 5, 3, 5, 6, 5, 4, 6, 6, 5, 5, 4, 5, 7,
  2, 3, 3, 5, 4, 6, 5, 6, 4, 6, 5, 6, 4, 5, 5, 7,
  3, 3, 3, 5, 3, 5, 6, 6, 3, 5, 6, 6, 5, 5, 5, 7,
  5, 5, 5, 7, 5, 7, 8, 8, 5, 7, 8, 8, 7, 7, 7, 9,
  3, 4, 3, 5, 3, 5, 6, 6, 2, 4, 5, 5, 5, 6, 5, 7,
  5, 6, 5, 7, 5, 7, 8, 8, 4, 6, 7, 7, 7, 8, 7, 9,
  6, 5, 6, 8, 6, 8, 9, 8, 5, 7, 8, 7, 8, 7, 8, 10,
  5, 6, 6, 8, 6, 8, 8, 9, 5, 7, 7, 8, 7, 8, 8, 10,
  4, 4, 3, 5, 2, 4, 5, 5, 3, 5, 6, 6, 6, 6, 5, 7,
  6, 6, 5, 7, 4, 6, 7, 7, 5, 7, 8, 8, 8, 8, 7, 9,
  6, 5, 6, 8, 5, 7, 8, 7, 6, 8, 9, 8, 8, 7, 8, 10,
  5, 6, 6, 8, 5, 7, 7, 8, 6, 8, 8, 9, 7, 8, 8, 10,
  5, 4, 5, 7, 5, 7, 8, 7, 6, 8, 8, 7, 7, 6, 7, 9,
  4, 5, 5, 7, 6, 8, 7, 8, 6, 8, 7, 8, 6, 7, 7, 9,
  5, 5, 5, 7, 5, 7, 8, 8, 5, 7, 8, 8, 7, 7, 7, 9,
  7, 7, 7, 9, 7, 9, 10, 10, 7, 9, 10, 10, 9, 9, 9, 11,
]

theorem certProfileCostDataPart15_size : certProfileCostDataPart15.size = 256 := by rfl

/-- Profile costs by state (4096 entries), in sixteen 256-entry parts. -/
def certProfileCostData : Array UInt8 :=
certProfileCostDataPart00 ++
  certProfileCostDataPart01 ++
  certProfileCostDataPart02 ++
  certProfileCostDataPart03 ++
  certProfileCostDataPart04 ++
  certProfileCostDataPart05 ++
  certProfileCostDataPart06 ++
  certProfileCostDataPart07 ++
  certProfileCostDataPart08 ++
  certProfileCostDataPart09 ++
  certProfileCostDataPart10 ++
  certProfileCostDataPart11 ++
  certProfileCostDataPart12 ++
  certProfileCostDataPart13 ++
  certProfileCostDataPart14 ++
  certProfileCostDataPart15

theorem certProfileCostData_size : certProfileCostData.size = 4096 := by
  simp only [certProfileCostData, Array.size_append, certProfileCostDataPart00_size, certProfileCostDataPart01_size, certProfileCostDataPart02_size, certProfileCostDataPart03_size, certProfileCostDataPart04_size, certProfileCostDataPart05_size, certProfileCostDataPart06_size, certProfileCostDataPart07_size, certProfileCostDataPart08_size, certProfileCostDataPart09_size, certProfileCostDataPart10_size, certProfileCostDataPart11_size, certProfileCostDataPart12_size, certProfileCostDataPart13_size, certProfileCostDataPart14_size, certProfileCostDataPart15_size]

/-- Edge rows viewed through the verified certificate list from
SnarkBounds.CC5TransferCoordinates: row `i` is `certEdgePairs.get? i`.
No edge literal is redeclared here. -/
def cc5TableEdgeAt (i : Nat) : Option (Prod Nat Nat) :=
  certEdgePairs[i]?

/-- Terminal bit of a pole vertex, reusing the verified terminal maps
`certTerminalVertex` and `certTerminalBitIndex` directly. -/
def terminalBitPos (v : Fin 25) : Option (Fin 5) :=
  if v == certTerminalVertex .u then some (certTerminalBitIndex .u)
  else if v == certTerminalVertex .v then some (certTerminalBitIndex .v)
  else if v == certTerminalVertex .w then some (certTerminalBitIndex .w)
  else if v == certTerminalVertex .x then some (certTerminalBitIndex .x)
  else if v == certTerminalVertex .y then some (certTerminalBitIndex .y)
  else none

def vertexDegreeInMatching (v : Fin 25) (edgeBits : UInt64) : Nat :=
  Id.run do
    let mut deg := 0
    for i in [0:35] do
      if (edgeBits >>> (i.toUInt64)) &&& (1 : UInt64) != 0 then
        match certEdgePairs[i]? with
        | some (a, b) =>
          if v.val == a || v.val == b then
            deg := deg + 1
        | none => pure ()
    return deg

def isDPoleMatchingValid (edgeBits : UInt64) (terminalMask : UInt32) : Bool :=
  Id.run do
    for v in (List.finRange 25) do
      let deg := vertexDegreeInMatching v edgeBits
      let expected :=
        match terminalBitPos v with
        | some pos => if (terminalMask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1
        | none => 1
      if deg != expected then
        return false
    return true

def oddMaskIndex (m : UInt32) : UInt32 :=
  match m with
  | 1 => 0 | 2 => 1 | 4 => 2 | 7 => 3
  | 8 => 4 | 11 => 5 | 13 => 6 | 14 => 7
  | 16 => 8 | 19 => 9 | 21 => 10 | 22 => 11
  | 25 => 12 | 26 => 13 | 28 => 14 | 31 => 15
  | _ => 0

def profileStateIndex (m0 m1 m2 : UInt32) : Nat :=
  (oddMaskIndex m0).toNat + 16 * (oddMaskIndex m1).toNat + 256 * (oddMaskIndex m2).toNat

def oddMasksW0 : Array UInt32 := #[1, 2, 8, 11, 16, 19, 25, 26]
def oddMasksW1 : Array UInt32 := #[4, 7, 13, 14, 21, 22, 28, 31]

/-- Input lane projection for one matching column pair.
Lane order follows the verified tables certInputLane/certLaneBlock_tables:
lanes read (block 1, bit 1), (block 1, bit 3), (block 0, bit 3),
(block 0, bit 4) of the LABELS order (u, v, w, x, y). -/
def inputLane4 (A B : UInt32) : UInt32 :=
  ((B >>> (1 : UInt32)) &&& (1 : UInt32)) ||| (((B >>> (3 : UInt32)) &&& (1 : UInt32)) <<< (1 : UInt32)) |||
  (((A >>> (3 : UInt32)) &&& (1 : UInt32)) <<< (2 : UInt32)) ||| (((A >>> (4 : UInt32)) &&& (1 : UInt32)) <<< (3 : UInt32))

/-- Output lane projection for one matching column pair.
Lane order follows the verified table certOutputLane: lanes read
(block 0, bit 0), (block 0, bit 1), (block 1, bit 4), (block 1, bit 0). -/
def outputLane4 (A B : UInt32) : UInt32 :=
  ((A >>> (0 : UInt32)) &&& (1 : UInt32)) ||| (((A >>> (1 : UInt32)) &&& (1 : UInt32)) <<< (1 : UInt32)) |||
  (((B >>> (4 : UInt32)) &&& (1 : UInt32)) <<< (2 : UInt32)) ||| (((B >>> (0 : UInt32)) &&& (1 : UInt32)) <<< (3 : UInt32))

def connectorCost (dstBits : UInt32) : Nat :=
  (if ((dstBits &&& (1 : UInt32)) == (0 : UInt32) && ((dstBits >>> (4 : UInt32)) &&& (1 : UInt32)) == (0 : UInt32) && ((dstBits >>> (8 : UInt32)) &&& (1 : UInt32)) == (0 : UInt32)) then 1 else 0) +
  (if (((dstBits >>> (1 : UInt32)) &&& (1 : UInt32)) == (0 : UInt32) && ((dstBits >>> (5 : UInt32)) &&& (1 : UInt32)) == (0 : UInt32) && ((dstBits >>> (9 : UInt32)) &&& (1 : UInt32)) == (0 : UInt32)) then 1 else 0) +
  (if (((dstBits >>> (2 : UInt32)) &&& (1 : UInt32)) == (0 : UInt32) && ((dstBits >>> (6 : UInt32)) &&& (1 : UInt32)) == (0 : UInt32) && ((dstBits >>> (10 : UInt32)) &&& (1 : UInt32)) == (0 : UInt32)) then 1 else 0) +
  (if (((dstBits >>> (3 : UInt32)) &&& (1 : UInt32)) == (0 : UInt32) && ((dstBits >>> (7 : UInt32)) &&& (1 : UInt32)) == (0 : UInt32) && ((dstBits >>> (11 : UInt32)) &&& (1 : UInt32)) == (0 : UInt32)) then 1 else 0)

end SnarkBounds
