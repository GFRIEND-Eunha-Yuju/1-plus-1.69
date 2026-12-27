import Strong66

/-! Exact rational audit of the R71 numerical ledger.

    Every decimal below is parsed by Lean as an exact rational.  The file
    deliberately separates the old copied reserve, the Reserve70 coefficients,
    and the 10x transcription direction in the fifth Tail70 charge. The Lean source coefficient is 2.1712685, while 0.21712685 is the lower copied ledger label.  It is an
    arithmetic audit only.  It does not assert the missing analytic estimates.
-/
namespace Article169.RationalLedger71

noncomputable section

 def Rq : ℚ := 66042479488916429880849833 / 700000000000000000000000
 def erCurrent : ℚ := 1.710929119554
 def erTarget : ℚ := 1.699998

 def oldReserve : ℚ :=
   0.11933475260758 * 1.1823903 +
   0.0596166679431 * 1.2578616 +
   0.0063447166581 * 3.9622642
 def newReserve : ℚ :=
   0.11933475260758 * 1.1384540 +
   0.0596166679431 * 1.2798297 +
   0.0063447166581 * 3.9622642

 def correctMixedCharge : ℚ :=
   3.0792166 * 0.139615683480967 +
   3.5637923 * 0.034966124298198 +
   9.8855100 * 0.046502305868881 +
   4.6163702 * 0.008836846216273 +
   2.1712685 * 0.027059116485093 +
   7.9385194 * 0.045980433897535 +
   3.9004695 * 0.026649175398349
 def copiedMixedCharge : ℚ :=
   3.0792166 * 0.139615683480967 +
   3.5637923 * 0.034966124298198 +
   9.8855100 * 0.046502305868881 +
   4.6163702 * 0.008836846216273 +
   0.21712685 * 0.027059116485093 +
   7.9385194 * 0.045980433897535 +
   3.9004695 * 0.026649175398349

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

 def tailNetCorrect : ℚ :=
   tailBase + newReserve - correctMixedCharge -
     5.2213660 * 0.324675635938 - 16.7501726 * 0.001956225477
 def tailNetCopied : ℚ :=
   tailBase + newReserve - copiedMixedCharge -
     5.2213660 * 0.324675635938 - 16.7501726 * 0.001956225477

 def finalCorrect : ℚ :=
   tailNetCorrect + 55.756884337294 -
     (6.5195513 + 5.3207547) * 0.020758875562
 def finalCopied : ℚ :=
   tailNetCopied + 55.756884337294 -
     (6.5195513 + 5.3207547) * 0.020758875562

 theorem R_imported : Article169.R = (Rq : ℝ) := by
   norm_num [Article169.R, Rq]

 theorem R_value : Rq = 66042479488916429880849833 / 700000000000000000000000 := by
   rfl

 theorem current_sieve_coefficient :
     Rq - 18 * erCurrent =
       44484772582536029880849833 / 700000000000000000000000 := by
   norm_num [Rq, erCurrent]

 theorem target_sieve_coefficient :
     Rq - 18 * erTarget =
       44622504688916429880849833 / 700000000000000000000000 := by
   norm_num [Rq, erTarget]

 theorem current_18er : 18 * erCurrent = 7699181037993 / 250000000000 := by
   norm_num [erCurrent]

 theorem target_18er : 18 * erTarget = 7649991 / 250000 := by
   norm_num [erTarget]

 theorem target_gap :
     (Rq - 18 * erTarget) - (Rq - 18 * erCurrent) =
       49190037993 / 250000000000 := by
   norm_num [Rq, erCurrent, erTarget]

 theorem old_reserve_value : oldReserve =
     120614607467606021727 / 500000000000000000000 := by
   norm_num [oldReserve]

 theorem new_reserve_value : newReserve =
     23729575236726044141 / 100000000000000000000 := by
   norm_num [newReserve]

 theorem reserve_old_minus_new : oldReserve - newReserve =
     983365641987900511 / 250000000000000000000 := by
   norm_num [oldReserve, newReserve]

 theorem mixed_charge_value : correctMixedCharge =
     494601739866778293221 / 312500000000000000000 := by
   norm_num [correctMixedCharge]

 theorem copied_mixed_charge_value : copiedMixedCharge =
     1223878576830374962307 / 800000000000000000000 := by
   norm_num [copiedMixedCharge]

 theorem mixed_charge_typo : correctMixedCharge - copiedMixedCharge =
     1057546930714436708469 / 20000000000000000000000 := by
   norm_num [copiedMixedCharge, correctMixedCharge]

 theorem tail_base_value : tailBase =
     55634262253113313966396723 / 5000000000000000000000000 := by
   norm_num [tailBase]

 theorem tail_net_correct_value : tailNetCorrect =
     40267025972584570290910723 / 5000000000000000000000000 := by
   norm_num [tailNetCorrect, tailBase, newReserve, correctMixedCharge]

 theorem tail_net_copied_value : tailNetCopied =
     40531412705263179468027973 / 5000000000000000000000000 := by
   norm_num [tailNetCopied, tailBase, newReserve, copiedMixedCharge]

 theorem final_correct_value : finalCorrect =
     317822490464704560430910723 / 5000000000000000000000000 := by
   norm_num [finalCorrect, tailNetCorrect, tailBase, newReserve, correctMixedCharge]

 theorem final_copied_value : finalCopied =
     318086877197383169608027973 / 5000000000000000000000000 := by
   norm_num [finalCopied, tailNetCopied, tailBase, newReserve, copiedMixedCharge]

 theorem corrected_gap :
     (Rq - 18 * erTarget) - finalCorrect =
       6367801192889571026116589 / 35000000000000000000000000 := by
   norm_num [Rq, erTarget, finalCorrect, tailNetCorrect, tailBase, newReserve,
     correctMixedCharge]

 theorem copied_gap :
     (Rq - 18 * erTarget) - finalCopied =
       4517094064139306786295839 / 35000000000000000000000000 := by
   norm_num [Rq, erTarget, finalCopied, tailNetCopied, tailBase, newReserve,
     copiedMixedCharge]

 theorem typo_recovery : finalCopied - finalCorrect =
     1057546930714436708469 / 20000000000000000000000 := by
   norm_num [finalCorrect, finalCopied, tailNetCorrect, tailNetCopied,
     tailBase, newReserve, correctMixedCharge, copiedMixedCharge]

 theorem corrected_gap_positive : 0 < (Rq - 18 * erTarget) - finalCorrect := by
   norm_num [Rq, erTarget, finalCorrect, tailNetCorrect, tailBase, newReserve,
     correctMixedCharge]

end
end Article169.RationalLedger71

#print axioms Article169.RationalLedger71.R_imported
#print axioms Article169.RationalLedger71.target_gap
#print axioms Article169.RationalLedger71.reserve_old_minus_new
#print axioms Article169.RationalLedger71.mixed_charge_typo
#print axioms Article169.RationalLedger71.corrected_gap
