module

public import SnarkBounds.CC4PaperCostCertificate
public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section

namespace SnarkBounds.CC4PaperCost

open CC4SevenBits CC4SevenQLocal CC4SevenQTriple

/-- The full words include the four dangling-edge bits. -/
def fullWords : List Nat := (List.range 208).map qEntry

private def fullConstraints : List (List Nat × Bool) :=
  qIncidence.map fun (i,j,k) => ([i,j,k], true)

private theorem fullChunk1 : levelsFrom fullConstraints 0 23 [0] = qS23 := by
  decide +kernel

private theorem fullChunk2 : levelsFrom fullConstraints 23 23 qS23 = qLocal := by
  decide +kernel

private theorem fullChunk3 : levelsFrom fullConstraints 46 4 qLocal = fullWords := by
  decide +kernel

theorem fullWords_complete (w : BitVec 50) (hw : qMatchingBV w = true) :
    w.toNat ∈ fullWords := by
  have constraints : ∀ c ∈ fullConstraints, consB w.toNat c = true := by
    intro c hc
    obtain ⟨⟨i,j,k⟩, hr, rfl⟩ := List.mem_map.mp hc
    have row := List.all_eq_true.mp hw (i,j,k) hr
    unfold exactlyOne at row
    simp only [BitVec.getLsbD] at row
    cases hi : w.toNat.testBit i <;> cases hj : w.toNat.testBit j <;>
      cases hk : w.toNat.testBit k <;> simp [consB, cntB, hi, hj, hk] at row ⊢
  have h0 : w.toNat &&& (2 ^ 0 - 1) ∈ [0] := by simp
  have h1 := chunk_mem fullConstraints w.toNat 0 23 [0] qS23 constraints h0 fullChunk1
  have h2 := chunk_mem fullConstraints w.toNat 23 23 qS23 qLocal constraints h1 fullChunk2
  have h3 := chunk_mem fullConstraints w.toNat 46 4 qLocal fullWords constraints h2 fullChunk3
  simpa only [show 46 + 4 = 50 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt w.isLt] using h3

/-- Pack the assigned edges into 48 successive bits, dropping the two incoming
dangling edges. -/
def assignedWord (w : Nat) : Nat := (w &&& M46) ||| ((w >>> 48) <<< 46)

/-- The assigned-edge projections of the complete list of matching words. -/
def assignedWords : List Nat :=
  [
    144243469357396, 93186072547668, 214544668463444, 38561501974868, 26741751976276, 108862701080916, 97042951082324, 216889718509908,
    149921404588372, 220222603694420, 111078894768468, 22816640487764, 144175236403540, 214612062523732, 22819492614484, 144178088530260,
    149853171634516, 40709462708564, 220289997754708, 149856023761236, 40712314835284, 144246539817268, 38564572434740, 26744822436148,
    149924475048244, 93185250562356, 214543846478132, 108861879095604, 97042129097012, 216888896524596, 220221781709108, 111078072783156,
    38037508108364, 26612895101004, 108338707214412, 216365724643404, 96914094207052, 216760861634636, 38037507097676, 26612894090316,
    108338706203724, 216365723632716, 96914093196364, 216760860623948, 38040578568236, 26615965560876, 108337885229100, 216364902658092,
    96913272221740, 216760039649324, 22817696187436, 144176292103212, 214613118223404, 37970331370540, 145997348799532, 26545718363180,
    146392485790764, 108407157490732, 96982544483372, 214612077904940, 22819507995692, 144178103911468, 108406117172268, 96981504164908,
    37972143178796, 145999160607788, 26547530171436, 146394297599020, 22817696156178, 144176292071954, 214613118192146, 37970331339282,
    145997348768274, 26545718331922, 146392485759506, 108407157459474, 96982544452114, 214612077873682, 22819507964434, 144178103880210,
    108406117141010, 96981504133650, 37972143147538, 145999160576530, 26547530140178, 146394297567762, 38040577526290, 26615964518930,
    108337884187154, 216364901616146, 96913271179794, 216760038607378, 22817697776402, 144176293692178, 214613119812370, 149854228923154,
    40710519997202, 220291055043346, 214612079493906, 22819509584658, 144178105500434, 220290014724882, 149856040731410, 40712331805458,
    37970333970570, 145997351399562, 26545720963210, 146392488390794, 108407160090762, 96982547083402, 149854229934218, 40710521008266,
    220291056054410, 108406119772298, 96981506764938, 37972145778826, 145999163207818, 26547532771466, 146394300199050, 220290015735946,
    149856041742474, 40712332816522, 38040580157578, 26615967150218, 108337886818442, 216364904247434, 96913273811082, 216760041238666,
    22817697776778, 144176293692554, 214613119812746, 149854228923530, 40710519997578, 220291055043722, 214612079494282, 22819509585034,
    144178105500810, 220290014725258, 149856040731786, 40712331805834, 38037508106817, 26612895099457, 108338707212865, 216365724641857,
    96914094205505, 216760861633089, 38037509727041, 26612896719681, 108338708833089, 216365726262081, 96914095825729, 216760863253313,
    144243469356225, 93186072546497, 214544668462273, 38561501973697, 26741751975105, 108862701079745, 97042951081153, 216889718508737,
    149921404587201, 220222603693249, 111078894767297, 22816640486593, 144175236402369, 214612062522561, 22819492613313, 144178088529089,
    149853171633345, 40709462707393, 220289997753537, 149856023760065, 40712314834113, 38040578566689, 26615965559329, 108337885227553,
    216364902656545, 96913272220193, 216760039647777, 37970333999905, 145997351428897, 26545720992545, 146392488420129, 108407160120097,
    96982547112737, 149854229963553, 40710521037601, 220291056083745, 108406119801633, 96981506794273, 37972145808161, 145999163237153,
    26547532800801, 146394300228385, 220290015765281, 149856041771809, 40712332845857, 144246539816097, 38564572433569, 26744822434977,
    149924475047073, 93185250561185, 214543846476961, 108861879094433, 97042129095841, 216888896523425, 220221781707937, 111078072781985]

theorem assignedWords_eq : assignedWords = fullWords.map assignedWord := by
  decide +kernel

theorem assignedWords_length : assignedWords.length = 208 := by
  rw [assignedWords_eq]
  simp [fullWords]

def packedExcess (a b c : Nat) : Nat :=
  pc48 (a &&& b) + pc48 ((a ||| b) &&& c)

/-- For a fixed first matching, check all pairs from its suffix. Repetition is
allowed. Each pair reuses its first overlap and union for all third choices. -/
def checkTail (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs =>
    let overlap := pc48 (a &&& b)
    let both := a ||| b
    (decide (6 ≤ overlap) || (b :: bs).all (fun c => decide (6 ≤ overlap + pc48 (both &&& c)))) &&
      checkTail a bs

def checkRow (i : Nat) : Bool :=
  match assignedWords.drop i with
  | [] => true
  | a :: tail => checkTail a (a :: tail)

def checkRows (start count : Nat) : Bool :=
  (List.range count).all fun i => checkRow (start + i)

theorem checkRows_sound (start count i : Nat) (hc : checkRows start count = true)
    (hi : start ≤ i) (hi' : i < start + count) : checkRow i = true := by
  have h := List.all_eq_true.mp hc (i - start) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hi] using h

private theorem checkTail_sound (a : Nat) (bs : List Nat) (h : checkTail a bs = true)
    (j k : Nat) (hjk : j ≤ k) (hk : k < bs.length) :
    6 ≤ packedExcess a (bs.getD j 0) (bs.getD k 0) := by
  induction bs generalizing j k with
  | nil => simp at hk
  | cons b tail ih =>
      simp only [checkTail, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      cases j with
      | zero =>
          rw [List.getD_cons_zero]
          rcases h.1 with hlarge | hall
          · unfold packedExcess
            omega
          · have hmem : (b :: tail).getD k 0 ∈ b :: tail := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
              exact List.getElem_mem hk
            exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
      | succ j =>
          cases k with
          | zero => omega
          | succ k =>
              rw [List.getD_cons_succ, List.getD_cons_succ]
              exact ih h.2 j k (by omega) (by simpa using hk)

theorem checkRow_sound {i j k : Nat} (h : checkRow i = true)
    (hij : i ≤ j) (hjk : j ≤ k) (hk : k < 208) :
    6 ≤ packedExcess (assignedWords.getD i 0) (assignedWords.getD j 0)
      (assignedWords.getD k 0) := by
  have hlen : k - i < (assignedWords.drop i).length := by
    rw [List.length_drop, assignedWords_length]
    omega
  have get (t : Nat) (ht : i ≤ t) : (assignedWords.drop i).getD (t - i) 0 =
      assignedWords.getD t 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_of_le ht]
  unfold checkRow at h
  cases hs : assignedWords.drop i with
  | nil => simp [hs] at hlen
  | cons a tail =>
      rw [hs] at h
      have ha := get i (Nat.le_refl i)
      simp only [Nat.sub_self, hs, List.getD_cons_zero] at ha
      have hb := get j hij
      have hc := get k (Nat.le_trans hij hjk)
      rw [hs] at hb hc
      have result := checkTail_sound a (a :: tail) h (j - i) (k - i) (by omega)
        (by simpa only [hs] using hlen)
      rw [hb, hc, ha] at result
      exact result

end SnarkBounds.CC4PaperCost
