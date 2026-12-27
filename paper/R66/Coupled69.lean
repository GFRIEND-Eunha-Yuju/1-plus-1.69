import Dual69

/-! Retain the same third moment in the positive-set estimate and the
full signed sieve. Its coefficients have opposite signs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.Coupled69
open Finset Filter Sift Base59 Charge55 Finish67
open private Article169.Recovery67.active_extra from Recovery67
open private Article169.BP14.cap from Route59.P14
variable {N : ℕ}

theorem clean (hn : threshold ≤ N) :
    Base58.triples N - 330 * (H N / 10^150) ≤
      BP14.cleanTriples N := by
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h : Base58.triples N - BP14.cleanTriples N ≤
      ((V20.survivors N \ Base57.clean N).card : ℝ) * 165 := by
    rw [Base58.triples,BP14.cleanTriples,← sum_sdiff_eq_sub sub]
    refine le_trans (sum_le_sum (s := V20.survivors N \ Base57.clean N)
      (g := fun _ ↦ (165:ℝ)) fun p hp ↦ ?_) ?_
    · exact_mod_cast (Nat.choose_le_choose 3 (Article169.BP14.cap hn (mem_sdiff.mp hp).1))
    · simp [sum_const,nsmul_eq_mul]
  linarith only [h,BN09.exceptional_card hn]


theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.604024235911909 * H N + 0.6 * Base58.triples N - 195 * totalErr N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,R66A11.clean_lower hn he,R66A11.accounting N,
    AnchorPrice57.scale hn he,P13.hpos (above hn)]

theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.604024235911909 * H N + 0.6 * Base58.triples N - 195 * totalErr N - charge N <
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


theorem short_lower (hn : threshold ≤ N) (he : Even N) :
    0.608264787976765 * H N - 196.8 * totalErr N - charge N <
      ((Band59.short N).card:ℝ) := by
  linarith only [short_raw hn he,Dual69.triples hn he,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.608264787976764 * H N + (∑ p ∈ Base57.clean N, Recovery67.extra N p) <
      ((BQ19.positive N).card:ℝ) ∧
    0.608264787976764 * H N < ((BQ19.positive N).card:ℝ) ∧
    0.608264787976764 * H N - charge N < ((Band59.short N).card:ℝ) ∧
    ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have h : 0.608264787976764 * H N + (∑ p ∈ Base57.clean N, Recovery67.extra N p) <
      ((BQ19.positive N).card:ℝ) := by
    linarith only [positive hn he,Dual69.triples hn he,Band55.small_error hn hb,P13.hpos (above hn)]
  refine ⟨h,lt_of_le_of_lt (le_add_of_nonneg_right
    (sum_nonneg fun _ hp ↦ Recovery67.nonnegative hn hp)) h,?_,
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))⟩
  linarith only [short_lower hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem net (hn : threshold ≤ N) (he : Even N) :
    8.134212163141 * H N - 11.1181745 * Base58.triples N - 300.1107699 * totalErr N ≤
      BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  linarith only [Tail66.moments hn, Tail66.reserved hn he, R66A08.anchor hn he,
    R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R66A10.explicit_all hn he,
    BQ14.side_explicit hn he, Fine66.tri01 hn he, Fine66.tri10 hn he,
    Fine66.cube1 hn he, Fine66.tri12 hn he, Fine66.tri20 hn he,
    Fine66.tri21 hn he, P13.hpos (above hn)]

theorem sieve (hn : threshold ≤ N) (he : Even N) :
    63.890928803551 * H N + 232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N - 398.601336 * totalErr N -
      16.4389292 * Base58.triples N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [R66A01.root_with_error hn he, R66A03.singles_upper_H hn he,
    net hn he, P13.hpos (above hn)]


/-- Combine the two lower estimates before applying either bound on triples. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.6 * (63.890928803551 * H N + 232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N) + 16.4389292 * (0.604024235911909 * H N - charge N) -
      3444.7519956 * totalErr N <
    0.6 * Budget64.S N + 16.4389292 * ((Band59.short N).card:ℝ) := by
  unfold Budget64.S
  linarith only [short_raw hn he,sieve hn he]

def cost (N : ℕ) := 0.6 * Peak66.pending N + 16.4389292 * charge N + 3444.7519956 * totalErr N

theorem balance (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (48.26397524965460 * H N - cost N) / 27.2389292 <
      (D b170 N:ℝ) := by
  have h := Ledger65.balance hn false
  rw [Ledger65.invariant] at h
  have hl : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  unfold cost Peak66.pending
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by norm_num : (0:ℝ) < 27.2389292)]
  linarith only [h,hl,joint hn he,mul_lt_mul_of_pos_right margin.2 (P13.hpos (above hn)),
    P13.hpos (above hn)]

def Sufficient69 (N : ℕ) : Prop :=
  charge N + 196.8 * totalErr N ≤ 0.608261348718765 * H N ∨
  cost N ≤ 48.26397524965460 * H N ∨ Finish67.Sufficient N

theorem pointwise (hn : threshold ≤ N) (he : Even N) (h : Sufficient69 N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h
  · exact lt_of_lt_of_le (by linarith only [short_lower hn he,h])
      (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])))
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h) (by norm_num)))
      (balance hn he)
  · exact point hn he h

theorem statement (h : ∀ N : ℕ, Even N → threshold ≤ N → Sufficient69 N) : Statement312 :=
  fun N he hn ↦ pointwise hn he (h N he hn)

end Article169.Coupled69
#print axioms Article169.Coupled69.clean
#print axioms Article169.Coupled69.positive
#print axioms Article169.Coupled69.short_raw
#print axioms Article169.Coupled69.short_lower
#print axioms Article169.Coupled69.eventual
#print axioms Article169.Coupled69.net
#print axioms Article169.Coupled69.sieve
#print axioms Article169.Coupled69.joint
#print axioms Article169.Coupled69.balance
#print axioms Article169.Coupled69.pointwise
#print axioms Article169.Coupled69.statement
