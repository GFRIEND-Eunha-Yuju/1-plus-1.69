import Mathlib

namespace TailConstantAudit72

noncomputable section

-- The 16 integer coefficients in Tail70Base.gain, in source order.
def gainInts : List ℚ :=
  [169811322, 158540880, 155507861, 207169813, 98490564, 94572329,
   52213660, 30792166, 65195513, 35637923, 98855100, 46163702,
   21712685, 79385194, 39004695, 167501726]

def momentsDecimals : List ℚ :=
  [16.9811322, 15.8540880, 15.5507861, 20.7169813, 9.8490564, 9.4572329,
   5.2213660, 3.0792166, 6.5195513, 3.5637923, 9.8855100, 4.6163702,
   2.1712685, 7.9385194, 3.9004695, 16.7501726]

def gainDecimals : List ℚ := gainInts.map (fun q => q / 10000000)

theorem gain_decimal_match : gainDecimals = momentsDecimals := by
  norm_num [gainDecimals, gainInts, momentsDecimals]

-- The signs in gain and moments are both + for positions 1--6 and - for 7--16.
def signedGain : List ℚ :=
  [169811322, 158540880, 155507861, 207169813, 98490564, 94572329,
   -52213660, -30792166, -65195513, -35637923, -98855100, -46163702,
   -21712685, -79385194, -39004695, -167501726].map (fun q => q / 10000000)

def signedMoments : List ℚ :=
  [16.9811322, 15.8540880, 15.5507861, 20.7169813, 9.8490564, 9.4572329,
   -5.2213660, -3.0792166, -6.5195513, -3.5637923, -9.8855100, -4.6163702,
   -2.1712685, -7.9385194, -3.9004695, -16.7501726]

theorem signed_source_match : signedGain = signedMoments := by
  norm_num [signedGain, signedMoments]

-- Reserve70.hold is the integer numerator divided by 10^7 by Reserve70.exact.
def reserveHoldDecimals : List ℚ :=
  [11384540 / 10000000, 12798297 / 10000000, 39622642 / 10000000]
def reserveWeights : List ℚ := [1.1384540, 1.2798297, 3.9622642]

theorem reserve_hold_scale : reserveHoldDecimals = reserveWeights := by
  norm_num [reserveHoldDecimals, reserveWeights]

-- The preceding R66 reserve, retained here only as a provenance comparison.
def oldHoldDecimals : List ℚ :=
  [11823903 / 10000000, 12578616 / 10000000, 39622642 / 10000000]
def oldReserveWeights : List ℚ := [1.1823903, 1.2578616, 3.9622642]

theorem old_reserve_hold_scale : oldHoldDecimals = oldReserveWeights := by
  norm_num [oldHoldDecimals, oldReserveWeights]

-- The row-density ledger used in the previous audit.
def row04 : ℚ := 0.11933475260758
def row24 : ℚ := 0.0596166679431
def row46 : ℚ := 0.0063447166581

def oldReserve : ℚ := row04 * 1.1823903 + row24 * 1.2578616 + row46 * 3.9622642
def newReserve : ℚ := row04 * 1.1384540 + row24 * 1.2798297 + row46 * 3.9622642

theorem old_reserve_exact : oldReserve = 120614607467606021727 / 500000000000000000000 := by
  norm_num [oldReserve, row04, row24, row46]

theorem new_reserve_exact : newReserve = 23729575236726044141 / 100000000000000000000 := by
  norm_num [newReserve, row04, row24, row46]

theorem reserve_delta_exact : oldReserve - newReserve =
    983365641987900511 / 250000000000000000000 := by
  norm_num [oldReserve, newReserve, row04, row24, row46]

-- Every coefficient in this charge is taken from Tail70.moments.  In particular,
-- the tri(1,2) coefficient is 2.1712685, matching 21712685 in Tail70Base.gain.
def mixedSource : ℚ :=
  3.0792166 * 0.139615683480967 +
  3.5637923 * 0.034966124298198 +
  9.8855100 * 0.046502305868881 +
  4.6163702 * 0.008836846216273 +
  2.1712685 * 0.027059116485093 +
  7.9385194 * 0.045980433897535 +
  3.9004695 * 0.026649175398349

def mixedOldLedgerLabel : ℚ :=
  3.0792166 * 0.139615683480967 +
  3.5637923 * 0.034966124298198 +
  9.8855100 * 0.046502305868881 +
  4.6163702 * 0.008836846216273 +
  0.21712685 * 0.027059116485093 +
  7.9385194 * 0.045980433897535 +
  3.9004695 * 0.026649175398349

theorem source_is_old_ledger_copy : mixedSource =
    494601739866778293221 / 312500000000000000000 := by
  norm_num [mixedSource]

theorem old_ledger_label_is_lower_by : mixedSource - mixedOldLedgerLabel =
    1057546930714436708469 / 20000000000000000000000 := by
  norm_num [mixedSource, mixedOldLedgerLabel]

-- This is the exact tailNet expression written by the ledger, with the source
-- coefficient restored.  The other summands are retained verbatim for audit.
def tailBase : ℚ :=
   (16.9811322 * 0.213078564641308302 +
    15.8540880 * 0.28461935413932 +
    15.5507861 * 0.25003797069841 +
    20.7169813 * 0.09379994996 +
    9.8490564 * 0.16202848347 +
    9.4572329 * 0.06838314748) -
   (5.3207549 * 0.213078564641308302 +
    4.9861635 * 0.28461935413932 +
    5.4753144 * 0.25003797069841 +
    10.6415096 * 0.09379994996 +
    0.5660375 * 0.16202848347 +
    0.9666669 * 0.06838314748)

def tailNetSource : ℚ :=
  tailBase + newReserve - mixedSource -
    5.2213660 * 0.324675635938 - 16.7501726 * 0.001956225477

def tailNetOldLedgerLabel : ℚ :=
  tailBase + newReserve - mixedOldLedgerLabel -
    5.2213660 * 0.324675635938 - 16.7501726 * 0.001956225477

def finalSource : ℚ :=
  tailNetSource + 55.756884337294 -
    (6.5195513 + 5.3207547) * 0.020758875562

def finalOldLedgerLabel : ℚ :=
  tailNetOldLedgerLabel + 55.756884337294 -
    (6.5195513 + 5.3207547) * 0.020758875562

theorem tail_base_exact : tailBase =
    55634262253113313966396723 / 5000000000000000000000000 := by
  norm_num [tailBase]

theorem tail_net_source_exact : tailNetSource =
    40267025972584570290910723 / 5000000000000000000000000 := by
  norm_num [tailNetSource, tailBase, newReserve, mixedSource, row04, row24, row46]

theorem tail_net_old_ledger_label_exact : tailNetOldLedgerLabel =
    40531412705263179468027973 / 5000000000000000000000000 := by
  norm_num [tailNetOldLedgerLabel, tailBase, newReserve, mixedOldLedgerLabel,
    row04, row24, row46]

theorem final_source_exact : finalSource =
    317822490464704560430910723 / 5000000000000000000000000 := by
  norm_num [finalSource, tailNetSource, tailBase, newReserve, mixedSource,
    row04, row24, row46]

theorem final_old_ledger_label_exact : finalOldLedgerLabel =
    318086877197383169608027973 / 5000000000000000000000000 := by
  norm_num [finalOldLedgerLabel, tailNetOldLedgerLabel, tailBase, newReserve,
    mixedOldLedgerLabel, row04, row24, row46]

theorem ledger_label_difference : tailNetOldLedgerLabel - tailNetSource =
    1057546930714436708469 / 20000000000000000000000 := by
  norm_num [tailNetOldLedgerLabel, tailNetSource, tailBase, newReserve,
    mixedOldLedgerLabel, mixedSource, row04, row24, row46]

#eval oldReserve
#eval newReserve
#eval mixedSource
#eval mixedOldLedgerLabel
#eval tailNetSource
#eval tailNetOldLedgerLabel
#eval finalSource
#eval finalOldLedgerLabel

end
end TailConstantAudit72

namespace TailConstantAudit72

noncomputable section

theorem old_reserve_is_larger : 0 < oldReserve - newReserve := by
  norm_num [oldReserve, newReserve, row04, row24, row46]

def sourceSigns : List ℤ := [1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]
def ledgerSigns : List ℤ := [1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

theorem source_and_ledger_signs_match : sourceSigns = ledgerSigns := by
  rfl

theorem rounded_triple_allowance_is_safe :
    (0.0207588755618 : ℚ) ≤ 0.020758875562 := by
  norm_num

theorem target_coefficient :
    (66042479488916429880849833 / 700000000000000000000000 : ℚ) -
      18 * 1.699998 =
      44622504688916429880849833 / 700000000000000000000000 := by
  norm_num

theorem source_target_gap :
    ((66042479488916429880849833 / 700000000000000000000000 : ℚ) - 18 * 1.699998) -
      finalSource =
      6367801192889571026116589 / 35000000000000000000000000 := by
  norm_num [finalSource, tailNetSource, tailBase, newReserve, mixedSource,
    row04, row24, row46]

theorem old_label_target_gap :
    ((66042479488916429880849833 / 700000000000000000000000 : ℚ) - 18 * 1.699998) -
      finalOldLedgerLabel =
      4517094064139306786295839 / 35000000000000000000000000 := by
  norm_num [finalOldLedgerLabel, tailNetOldLedgerLabel, tailBase, newReserve,
    mixedOldLedgerLabel, row04, row24, row46]

end
end TailConstantAudit72
