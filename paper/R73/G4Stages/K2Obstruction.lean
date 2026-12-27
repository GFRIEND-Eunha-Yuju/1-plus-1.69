import R6CompactBoxes
import LittleO

namespace GoldbachBelowTwo.Upper170.TrackG

noncomputable section

open Finset

/-- Required gross score in the existing compact-box transfer. -/
def k2RequiredBoxScore : ℝ :=
  (7498788642322 / 10 ^ (15 : ℕ) + 1 / 10 ^ (60 : ℕ)) +
    5 / 10 ^ (55 : ℕ)

theorem k2RequiredBoxScore_pos : 0 < k2RequiredBoxScore := by
  norm_num [k2RequiredBoxScore]

/-- The certified empty table fails the exact compact score obligation. -/
theorem k2EmptyTable_score_fails :
    ¬ k2RequiredBoxScore ≤ ∑ index ∈ (∅ : Finset Empty), (0 : ℝ) := by
  simpa only [Finset.sum_empty, not_le] using k2RequiredBoxScore_pos

/-- Exact gap after provisionally counting the advertised exterior allowance. -/
theorem k2ExteriorAllowance_gap :
    k2RequiredBoxScore - 15 / 10 ^ (12 : ℕ) =
      7498788627322 / 10 ^ (15 : ℕ) + 1 / 10 ^ (60 : ℕ) +
        5 / 10 ^ (55 : ℕ) := by
  norm_num [k2RequiredBoxScore]

theorem k2ExteriorAllowance_score_fails :
    ¬ k2RequiredBoxScore ≤ (15 / 10 ^ (12 : ℕ) : ℝ) := by
  norm_num [k2RequiredBoxScore]

/-- The requested margin-quarter reserve follows from the existing small-letter proof. -/
theorem k2SmallLetter_marginQuarter :
    ∃ θ > (0 : ℝ), ∃ cutoff : ℕ, ∀ target ≥ cutoff, Even target →
      -((341 / 400000 : ℝ) * g4EulerScale target) ≤
        rankSixSmallSigned θ target :=
  eventually_rankSixSmallSigned_ge_epsilon (341 / 400000) (by norm_num)

end
end GoldbachBelowTwo.Upper170.TrackG
