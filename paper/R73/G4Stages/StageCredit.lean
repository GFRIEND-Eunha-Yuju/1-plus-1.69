import GoldbachBelowTwo.Upper170.ExcludedStageRS

namespace GoldbachBelowTwo.Upper170.TrackG

open Finset

/-- The four RS subtotals in stage order, with the no-G8 fifth-stage cost. -/
noncomputable def g4StageCredit (k : ℕ) : ℝ :=
  (if k = 0 then 31489324427750 else if k = 1 then 22151785559228 else
    if k = 2 then 7498788642322 else if k = 3 then 880630758098 else
    if k = 4 then -1 else 0) / 10 ^ (15 : ℕ)

theorem g4StageCredit_sum :
    ∑ k ∈ range 5, g4StageCredit k = 62020529387397 / 10 ^ (15 : ℕ) := by
  norm_num [Finset.sum_range_succ, g4StageCredit]

theorem g4StageCredit_deficit :
    (Bad170D.creditsRS.sum : ℝ) / 10 ^ (15 : ℕ) - ∑ k ∈ range 5, g4StageCredit k =
      2551067489 / 10 ^ (15 : ℕ) := by
  rw [g4StageCredit_sum, Bad170D.creditsRS_sum]
  norm_num

theorem g4StageCredit_strict_3500_iff (leafCredit : ℝ) :
    ((Bad170D.creditsRS.sum + 3500000000000 : ℕ) : ℝ) / 10 ^ (15 : ℕ) <
        (∑ k ∈ range 5, g4StageCredit k) + leafCredit ↔
      3502551067489 / 10 ^ (15 : ℕ) < leafCredit := by
  rw [g4StageCredit_sum, Bad170D.creditsRS_sum]
  norm_num
  constructor <;> intro h <;> linarith

end GoldbachBelowTwo.Upper170.TrackG
