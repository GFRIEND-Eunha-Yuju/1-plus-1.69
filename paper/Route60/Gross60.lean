import Route60.Base60

/-! Interpolate the unweighted first-band count between two complementary linear prices.
After isolation this gives a lower bound on the number of clean single hits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Gross60
open Finset Sift Anchor57 Base59 Band59 Charge55
open private Article169.BP05.moment Article169.BP05.gap from Route59.P05
variable {N : ℕ}

theorem complement (hn : threshold ≤ N) :
    0.0017388289237069 ≤ ∑ r ∈ J12a.band N 0, (0.105 - V04.size N r) / ((r:ℝ)-1) := by
  have he : (∑ r ∈ J12a.band N 0, (0.105 - V04.size N r) / ((r:ℝ)-1)) +
      (∑ r ∈ J12a.band N 0, Article169.BP05.gap N r * Z13.a r) =
      (0.105-100/1149) * ∑ r ∈ J12a.band N 0, 1 / ((r:ℝ)-1) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    unfold Article169.BP05.gap ordinary Z13.a
    ring
  linarith only [he,Article169.BP05.moment hn,BD11.band0 hn]

theorem gross (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.0223037281661 * H N <
      ∑ r ∈ J12a.band N 0, (0.105 - V04.size N r) * S14.count N r := by
  have hw := BN10.weighted_lower hn he (fun r => 0.105 - V04.size N r)
    (by norm_num : (0:ℝ) ≤ 0.018) (fun _ hr => by
      obtain ⟨hl,hu⟩ := BM19.band_size hr
      unfold ordinary at hl
      constructor <;> linarith only [hl,hu])
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  linarith only [hw,mul_le_mul_of_nonneg_left (complement hn)
    (by positivity : 0 ≤ BE11.base N * 0.99415057),
    AnchorPrice57.scale hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem band (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    2.410280718223 * H N < J12a.bandCount N 0 := by
  have hm := add_lt_add_of_le_of_lt (BP10.credit_lower hn he) (gross hn he hb)
  rw [← sum_add_distrib,show (∑ r ∈ J12a.band N 0, ((0.178 + V04.size N r) * S14.count N r +
          (0.105 - V04.size N r) * S14.count N r)) = 0.283 * J12a.bandCount N 0 from by
       rw [Band55.count_band,mul_sum]
       exact sum_congr rfl fun _ _ => by ring] at hm
  linarith only [hm,AnchorPrice57.scale hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem single_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    1.926187811124 * H N < ((Base59.single N).card:ℝ) := by
  have hs : (V20.survivors N).filter (fun p => (start N p).card = 1) ⊆
      Base59.single N ∪ (V20.survivors N \ Base57.clean N) := by
    intro p hp
    obtain ⟨hm,hk⟩ := mem_filter.mp hp
    by_cases hc : p ∈ Base57.clean N
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,hk⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hm,hc⟩)
  have hu : (((V20.survivors N).filter fun p => (start N p).card = 1).card:ℝ) ≤
      ((Base59.single N).card:ℝ) + ((V20.survivors N \ Base57.clean N).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hb0 : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [hu,BN07.isolate N, BN09.exceptional_card hn,band hn he hb,
    BN07.block_upper hn he,hb0,Band55.small_error hn hb,P13.hpos (above hn)]

theorem shifted_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.730597291964 * H N < Base60.charge N := by
  unfold Base60.charge
  linarith only [Net59.lower hn he hb,single_lower hn he hb,Shift59.identity N 0.2945,
    (Band59.bounds hn).2,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hf : Shift59.shiftedNet N 0.2945 ≤ 0.730595305792 * H N) {b : ℝ} (hle : index ≤ b) :
    (3439258:ℝ)/10^12 * H N < (D b N:ℝ) := by
  have h := shifted_lower hn he hb
  unfold Base60.charge at h
  have hq : ((short N).card:ℝ) ≤ (D b N:ℝ) := by exact_mod_cast lower_count hn hle
  linarith only [hf,h,hq,P13.hpos (above hn)]

end Article169.Gross60
