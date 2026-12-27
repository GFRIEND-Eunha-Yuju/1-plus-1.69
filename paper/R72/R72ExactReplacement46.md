# Exact replacement audit for [4,6]

This file audits the existing split-row certificate against the Track-G replacement price for [4,6].

The source row defines T = 0 and uses

  rowValue = (P + T - N) / (2^64)^3.

The exact value of the current certificate is

  26371042191792646151169513013391099028193103188449176083 /
  392318858461667547739736838950479151006397215279002157056

  = 0.0672183904062039676...

The Track-G replacement price is

  16892263231 / 250000000000 = 0.067569052924.

The exact pre-error shortfall is positive. After the fixed transfer error etaIntFix = 5 / 10^7 is paid, the exact deficit is

  33634687040103623321272437476993794163144851540913475123425789 /
  95780971304118053647396689196894323976171195136475136000000000000.

It is larger than 3511625 / 10^10. Lean proves that every additional nonnegative error makes the usable lower bound smaller, and any proposed extra credit must be at least this exact deficit.

Therefore the existing [4,6] row certificate cannot instantiate the Track-G replacement by changing only a real error bound. A new main-term lower certificate or a genuine positive credit is required. This audit does not claim the full 1+1.699998 theorem.

Fresh verification used Lean 4.36.0. The kernel replay and print-axioms output use only propext, Classical.choice, and Quot.sound.

The theorem exact_replacement_budget records the identity rowValue + replacementDeficit = requiredIntegral. The theorem credit_must_cover_deficit_plus_error shows that an additional nonnegative error e requires credit at least replacementDeficit + e.
