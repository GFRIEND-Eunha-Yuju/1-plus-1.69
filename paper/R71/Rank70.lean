import Spill70
import R70A13
import R70A14
import R70A01
import R70A02
import R70A04

/-! Candidate counts before the rank-three and rank-four exclusions.
The outside gain is a subset of the spill. It must be added back to
the debit whenever it is used to improve the lower bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.Rank70
open Finset Filter Real Sift Base59 Charge55 Finish67
open private Article169.Recovery67.active_extra from Recovery67
variable {N : ℕ}

theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.04682451741667251 * BE11.base N - 9 * Charge55.totalErr N - 2 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,R70A14.anchors hn he,R70A13.pair_bound hn he,BN09.exceptional_card hn]

/-- Use the full lower mass after debiting the pairs, retaining the
logarithmic contribution from R66A01. -/
theorem normalized_lower (hn : threshold ≤ N) (he : Even N) :
    0.604145794023198 * H N + 0.60414579401715 * (H N / log N) -
      9 * totalErr N + 198 * (H N / 10^150) <
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hb : 12.9023389317 * (H N + 0.99999999999 * (H N / log N)) ≤ BE11.base N :=
    R66A01.base_lower hn he
  have hp := P13.hpos (above hn)
  linarith only [clean_lower hn he,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.604145794023198 * H N + 0.60414579401715 * (H N / log N) + 0.6 * Base58.triples N - 9 * totalErr N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := Coupled69.clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,normalized_lower hn he,R66A11.accounting N]

theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.604145794023198 * H N + 0.60414579401715 * (H N / log N) + 0.6 * Base58.triples N - 9 * totalErr N - charge N <
      ((Band59.short N).card:ℝ) := by
  have h := positive hn he
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [charge,spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [h,BQ19.support_card hn]


def debit (N : ℕ) := charge N + R70A15.outside N

theorem debit_le (hn : threshold ≤ N) :
    debit N ≤ R66A11.rankWeight N 3 + R66A11.rankWeight N 4 := by
  unfold debit charge
  linarith only [R70A15.outside_le_spill hn]

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.62 * H N + 0.6 * (H N/log N) - 35 * totalErr N <
      ((BQ19.positive N).card:ℝ) := by
  have ho : R70A15.outside N ≤ ∑ p ∈ Base57.clean N, Recovery67.extra N p :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ hp _ ↦ Recovery67.nonnegative hn hp
  have hs : 0.014804239400575 * H N - 23.9307399 * totalErr N <
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) :=
    (Spill70.gain hn he).trans_le ho
  have hp := Article169.Rank70.positive hn he
  have ht := R70A20.triples_with_log hn he
  have hp0 := P13.hpos (above hn)
  have he0 : 0 ≤ totalErr N := by unfold totalErr; positivity
  have hl0 := div_nonneg hp0.le (log_natCast_nonneg N)
  have ht' : 0.6 * (0.00749985584313 * (H N + 0.99999999999 * (H N / log N)) -
      3 * totalErr N) ≤ 0.6 * Base58.triples N := by
    linarith only [ht]
  have hcomb :
      0.62 * H N + 0.6 * (H N / log N) -
          35 * totalErr N ≤
      0.604145794023198 * H N + 0.60414579401715 * (H N / log N) +
          0.6 * Base58.triples N - 9 * totalErr N +
          (∑ p ∈ Base57.clean N, Recovery67.extra N p) := by
    linarith only [hs,ht',hp0.le,hl0,he0]
  exact hcomb.trans_lt hp

theorem raw (hn : threshold ≤ N) (he : Even N) :
    0.62 * H N + 0.6 * (H N/log N) - 35 * totalErr N -
      debit N < ((Band59.short N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold debit
  have ht := R70A20.triples_with_log hn he
  have ht' : 0.6 * (0.00749985584313 * (H N + 0.99999999999 * (H N / log N)) -
      3 * totalErr N) ≤ 0.6 * Base58.triples N := by linarith only [ht]
  have hg := Spill70.gain hn he
  have he0 : 0 ≤ totalErr N := by unfold totalErr; positivity
  linarith only [short_raw hn he,ht',hg,hp,he0,div_nonneg hp.le (log_natCast_nonneg N)]

theorem triple (hn : threshold ≤ N) (he : Even N) :
    0.60095037940026 * H N + 0.60414579401715 * (H N/log N) + 3 * Base58.triples N -
      25.7307399 * totalErr N - debit N < ((Band59.short N).card:ℝ) := by
  unfold debit
  linarith only [short_raw hn he,Spill70.mixed hn,R70A15.mixed_lower hn he,
    Quartic70.bound hn he,P13.hpos (above hn)]

theorem after (hn : threshold ≤ N) (he : Even N) :
    0.62 * H N + 0.6 * (H N/log N) - 35 * totalErr N -
      debit N < (D b170 N:ℝ) :=
  (raw hn he).trans_le (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])))

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.60 * H N < ((BQ19.positive N).card:ℝ) ∧
    0.60 * H N - (R66A11.rankWeight N 3 + R66A11.rankWeight N 4) <
      (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hl := div_nonneg hp.le (log_natCast_nonneg N)
  have h := Band55.small_error hn hb
  exact ⟨by linarith only [before hn he,hp,hl,h],
    by linarith only [after hn he,hp,hl,h,debit_le hn]⟩

theorem priced (hn : threshold ≤ N) (he : Even N) :
    debit N ≤ 0.098138897734 * H N + (315/283) * totalErr N + R70A01.tail N 0 +
      min (0.565365 * ((active N 4).card:ℝ) + R66A12.bill N (R66A12.balanced N) -
        0.9365 * R70A02.bonuses N)
        (0.4887878 * ((active N 4).card:ℝ) + 2 * R66A12.bill N (R66A12.balanced N)) /
        0.7950966 := by
  have h := R70A01.priced hn he (le_refl (0:ℝ))
  rw [zero_mul,sub_zero,mul_zero,sub_zero,max_eq_right zero_le_one,one_mul] at h
  exact (debit_le hn).trans (add_le_add h ((le_div_iff₀' (by norm_num : (0:ℝ) < 0.7950966)).mpr
    (R70A02.rank_four hn)))

end Article169.Rank70
