import Mathlib

namespace TailBaseProvenance73

noncomputable section

/-- The five B-coefficients used by RationalLedger71.tailBase. -/
def b01 : ℚ := 4.9861635
def b02 : ℚ := 5.4753144
def b11 : ℚ := 10.6415096
def b12 : ℚ := 0.5660375
def b22 : ℚ := 0.9666669

/-- The corresponding exact integer tariff counts in R64A01.tariff_counts. -/
theorem b01_from_tariff_count : b01 = (49861635 : ℚ) / 10000000 := by norm_num [b01]
theorem b02_from_tariff_count : b02 = (54753144 : ℚ) / 10000000 := by norm_num [b02]
theorem b11_from_tariff_count : b11 = (106415096 : ℚ) / 10000000 := by norm_num [b11]
theorem b12_from_tariff_count : b12 = (5660375 : ℚ) / 10000000 := by norm_num [b12]
theorem b22_from_tariff_count : b22 = (9666669 : ℚ) / 10000000 := by norm_num [b22]

/-- The five literal constants are also the exact differences between the
    script's gross coefficients and the R66 net coefficients.  These are
    arithmetic identities, independent of the source theorem above. -/
theorem b01_difference : (15.4539938 : ℚ) - 10.4678303 = b01 := by norm_num [b01]
theorem b02_difference : (15.5507861 : ℚ) - 10.0754717 = b02 := by norm_num [b02]
theorem b11_difference : (20.7169813 : ℚ) - 10.0754717 = b11 := by norm_num [b11]
theorem b12_difference : (9.8490564 : ℚ) - 9.2830189 = b12 := by norm_num [b12]
theorem b22_difference : (9.4572329 : ℚ) - 8.4905660 = b22 := by norm_num [b22]

/-- Exact ledger densities paired with the five B-coefficients. -/
def l01 : ℚ := 0.28461935413932
def l02 : ℚ := 0.25003797069841
def l11 : ℚ := 0.09379994996
def l12 : ℚ := 0.16202848347
def l22 : ℚ := 0.06838314748

def b01Contribution : ℚ := b01 * l01
def b02Contribution : ℚ := b02 * l02
def b11Contribution : ℚ := b11 * l11
def b12Contribution : ℚ := b12 * l12
def b22Contribution : ℚ := b22 * l22
def fiveBContribution : ℚ :=
  b01Contribution + b02Contribution + b11Contribution +
  b12Contribution + b22Contribution

theorem b01_contribution_value : b01Contribution = 70957931750152564941 / 50000000000000000000 := by
  norm_num [b01Contribution, b01, l01]

theorem b02_contribution_value : b02Contribution = 171129562688972791263 / 125000000000000000000 := by
  norm_num [b02Contribution, b02, l02]

theorem b11_contribution_value : b11Contribution = 31192908374339363 / 31250000000000000 := by
  norm_num [b11Contribution, b11, l11]

theorem b12_contribution_value : b12Contribution = 733713581697201 / 8000000000000000 := by
  norm_num [b12Contribution, b12, l12]

theorem b22_contribution_value : b22Contribution = 16525931296683603 / 250000000000000000 := by
  norm_num [b22Contribution, b22, l22]

theorem five_b_contribution_value : fiveBContribution = 986046531848144445481 / 250000000000000000000 := by
  norm_num [fiveBContribution, b01Contribution, b02Contribution,
    b11Contribution, b12Contribution, b22Contribution,
    b01, b02, b11, b12, b22, l01, l02, l11, l12, l22]

/-- A finite rational ledger expression for the current `tailBase`.  This is
    an arithmetic reconstruction of the file's definition, not a new analytic
    theorem about the densities. -/
def tailBase : ℚ :=
  (16.9811322 * 0.213078564641308302 +
   15.8540880 * 0.28461935413932 +
   15.5507861 * 0.25003797069841 +
   20.7169813 * 0.09379994996 +
   9.8490564 * 0.16202848347 +
   9.4572329 * 0.06838314748) -
  (5.3207549 * 0.213078564641308302 +
   b01 * l01 + b02 * l02 + b11 * l11 + b12 * l12 + b22 * l22)

theorem tailBase_value : tailBase = 55634262253113313966396723 / 5000000000000000000000000 := by
  norm_num [tailBase, b01, b02, b11, b12, b22, l01, l02, l11, l12, l22]

#eval b01Contribution
#eval b02Contribution
#eval b11Contribution
#eval b12Contribution
#eval b22Contribution
#eval fiveBContribution
#eval tailBase

end
end TailBaseProvenance73
