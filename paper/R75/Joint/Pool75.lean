import Next75A17

/-! Keep the positive corrections in the finite estimate. The effective
criterion and the eventual statement have different quantifiers. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Pool75
open Finset Real Sift Charge55 Filter
variable {N : ℕ}

def correction (N : ℕ) : ℝ :=
  65.04547779206312064897 * (0.999999999999 * (H N / log N)) +
    5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
    35.7946184 * R74PairGrid.unused N

theorem nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ correction N := by
  have hF : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold correction
  linarith only [hF,hm,R74PairGrid.unused_nonneg hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem explicit_sieve (hn : threshold ≤ N) (he : Even N) :
    65.04547779206312064897 * H N + correction N -
      142.535878900000351520237 * totalErr N ≤ Budget64.S N := by
  unfold correction
  linarith only [Next75A17.finite hn he]

theorem explicit_count (hn : threshold ≤ N) (he : Even N) :
    65.04547779206312064896 * H N + correction N -
      142.535878900000351520237 * totalErr N - Sharp54.bill N < 18 * (D b170 N:ℝ) := by
  have hs := explicit_sieve hn he
  unfold Budget64.S at hs
  unfold Sharp54.bill
  linarith only [hs, Sharp54.account hn, P13.hpos (above hn)]

theorem floor (hn : threshold ≤ N) (he : Even N) :
    65.04547779206312064897 * H N - 55.334241100001585040524 * totalErr N ≤ Budget64.S N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [Next75A17.floor hn he,R70A12.marked_le N,hf,hp,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem pooled_of_error (hn : threshold ≤ N) (he : Even N)
    (h : totalErr N ≤ 0.023476286949247946 * H N) : Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := floor hn he
  unfold Budget64.S at hs
  unfold R
  linarith only [hs,h,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    65.04547779206312064896 * H N < Budget64.S N := by
  linarith only [explicit_sieve hn he, nonneg hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.627828970989860749 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := lower hn he hb
  unfold Budget64.S at hs
  unfold R
  linarith only [hs,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    65.04547779206312064896 * H N < Budget64.S N ∧
    Joint.Pooled N 1.627828970989860749 ∧ Budget64.rowFee N ≤ 1.627828970989860749 ∧
    Joint.Pooled N 1.699998 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨lower hn he hb, pooled hn he hb, (Budget64.exact_rows hn _).mp (pooled hn he hb),
    pooled_of_error hn he (by linarith only [Band55.small_error hn hb,P13.hpos (above hn)])⟩

#print axioms eventual
end Article169.Pool75
