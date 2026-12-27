import PooledSharp

namespace GoldbachBelowTwo.Upper170.TrackGPos

open GoldbachBelowTwo.Distribution Lower170
open GoldbachBelowTwo.Distribution.TransferEuler.Inputs

def PooledCT4RateEvExact : Prop :=
  ∃ threshold : ℕ, ∀ N : ℕ, InRange N → threshold ≤ N →
    unrestrictedDensity (chartDs N) (lamCT4 N (PZ N) thetaZhu (Dlev6 N)) +
      (1 / 10 ^ 100 : ℝ) * (CN N / Real.log N) ≤
      (663 / 100 : ℝ) * (CN N / Real.log N)

def PooledCT4RateAt (threshold : ℕ) : Prop :=
  ∀ N : ℕ, InRange N → threshold ≤ N →
    unrestrictedDensity (chartDs N) (lamCT4 N (PZ N) thetaZhu (Dlev6 N)) +
      (1 / 10 ^ 100 : ℝ) * (CN N / Real.log N) ≤
      (663 / 100 : ℝ) * (CN N / Real.log N)

theorem pooledCT4RateAt_of_sharpPrice
    (hM : MertensRSPremise) {threshold : ℕ}
    (hPrice : ∀ N : ℕ, InRange N → threshold ≤ N →
      pooledCT4SharpPrice N ≤ (27799 / 1000000 : ℝ) * (CN N / Real.log N)) :
    PooledCT4RateAt threshold := by
  intro N hN hge
  set scale : ℝ := CN N / Real.log N
  have hscale : 0 ≤ scale := (div_pos (CN_pos N) (Real.log_pos (one_lt_N5 hN))).le
  have htail : (1 : ℝ) / 10 ^ (3000 : ℕ) ≤ 1 / 10 ^ (7 : ℕ) :=
    inv_pow10_le (by norm_num)
  have hrough : (1 : ℝ) / 10 ^ (100 : ℕ) ≤ 1 / 10 ^ (7 : ℕ) :=
    inv_pow10_le (by norm_num)
  have hdens := pooled_ct4_density_le_sharp hM hN
  have hsum := add_le_add_left
    (hdens.trans (add_le_add (add_le_add_right (hPrice N hN hge) _)
      (mul_le_mul_of_nonneg_right htail hscale))) ((1 / 10 ^ (100 : ℕ) : ℝ) * scale)
  refine hsum.trans ?_
  have hrough' := mul_le_mul_of_nonneg_right hrough hscale
  have hnum := mul_le_mul_of_nonneg_right
    (show (33011 / 5000 : ℝ) + 27799 / 1000000 + 2 / 10 ^ (7 : ℕ) ≤ 663 / 100 by norm_num)
    hscale
  linarith only [hrough', hnum]

theorem pooledCT4RateEvExact_of_sharpPrice
    (hM : MertensRSPremise) {threshold : ℕ}
    (hPrice : ∀ N : ℕ, InRange N → threshold ≤ N →
      pooledCT4SharpPrice N ≤ (27799 / 1000000 : ℝ) * (CN N / Real.log N)) :
    PooledCT4RateEvExact := by
  exact ⟨threshold, pooledCT4RateAt_of_sharpPrice hM hPrice⟩

theorem pooledCT4RateEvExact_of_sharpPrice_at_E7_14000
    (hM : MertensRSPremise)
    (hPrice : ∀ N : ℕ, InRange N → E 7 14000 ≤ N →
      pooledCT4SharpPrice N ≤ (27799 / 1000000 : ℝ) * (CN N / Real.log N)) :
    PooledCT4RateEvExact := by
  exact ⟨E 7 14000, pooledCT4RateAt_of_sharpPrice hM hPrice⟩

#print axioms pooledCT4RateAt_of_sharpPrice
#print axioms pooledCT4RateEvExact_of_sharpPrice
#print axioms pooledCT4RateEvExact_of_sharpPrice_at_E7_14000

end GoldbachBelowTwo.Upper170.TrackGPos
