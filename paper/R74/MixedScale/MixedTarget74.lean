import MixedPool74
import R70A17

/-! Explicit sufficient error bounds for the pooled target alone.
Neither of the progression estimates below is assumed by the eventual result. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.MixedScale74
open Finset Filter Real Sift Charge55
variable {N : ℕ}

theorem target_of_error (hn : threshold ≤ N) (he : Even N)
    (h : totalErr N ≤ 0.00352135398346719 * H N) :
    Joint.Pooled N 1.699998 := by
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [raw hn he, h, hp, div_nonneg hp.le (log_natCast_nonneg N), hm, hr]

theorem target_of_sampled (hn : threshold ≤ N) (he : Even N)
    (h : R70A17.Sampled N 0.00076219783191930) :
    Joint.Pooled N 1.699998 := by
  apply target_of_error hn he
  have hs := R70A17.sampled_error hn (r := 0.00076219783191930)
    (by norm_num) (by norm_num) h
  linarith only [hs, P13.hpos (above hn)]

theorem target_of_flat (hn : threshold ≤ N) (he : Even N)
    (h : ∀ m : ℕ, m ≤ N - 2 → R70A17.start N ≤ (m : ℝ) →
      R70A17.discrepancy N m ≤ 0.00228659349575791 * N / log N) :
    Joint.Pooled N 1.699998 := by
  apply target_of_error hn he
  have hs := R70A17.flat_error hn (r := 0.00228659349575791) (by norm_num) h
  linarith only [hs, P13.hpos (above hn)]

theorem target : ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.699998 :=
  eventual.mono fun _ h he => (h he).2

end Article169.MixedScale74
