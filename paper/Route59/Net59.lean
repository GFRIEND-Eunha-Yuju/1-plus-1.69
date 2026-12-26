import Route59.Band59
import Route59.P05
import Route59.P07
import Route59.P09
import Route59.P13
import Route59.P10
import Route59.P15

/-! The one-band reduction with all negative weights retained. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5300000
open scoped Classical
namespace Article169.Net59
open Finset Filter Base59 Band59
variable {N : ℕ}

theorem bonus (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.200595723791 * H N < Base58.bonus N := by
  have h := BP10.credit_lower hn he
  have hsum : (∑ r ∈ J12a.band N 0, (0.178 + V04.size N r) * S14.count N r) =
      0.265 * J12a.bandCount N 0 +
        ∑ r ∈ J12a.band N 0, (V04.size N r - 0.087) * S14.count N r := by
    rw [Band55.count_band,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsum] at h
  rw [Base58.bonus,BM19.boosted_mass,BM01.mass hn]
  linarith only [h,AnchorPrice57.scale hn he,BP15.explicit_error hn he,
    Band55.small_error hn hb,P13.hpos (above hn)]

theorem multi_bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    multi N ≤ 0.037260742201 * H N :=
  (BP07.multi hn).trans (BP05.weighted_strong hn he hb)

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.163334981589 * H N < pureMass N := by
  linarith only [multi_bound hn he hb,BP09.clean hn,bonus hn he hb,P13.hpos (above hn)]

theorem residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.163334981589 * H N < 0.283 * ((short N).card:ℝ) + net N := by
  linarith only [lower hn he hb,signed_identity N,(bounds hn).2]

theorem tail (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.163334981589 * H N +
        0.2945 * (((Base59.single N).filter fun p => 6 ≤ (N-p).primeFactorsList.length).card:ℝ) <
      0.283 * ((short N).card:ℝ) + Single58.part N 3 + Single58.part N 4 := by
  linarith only [residual hn he hb,BP13.comparison_gain hn]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.163334981589 * H N < 0.283 * ((short N).card:ℝ) + net N ∧
    (short N).card ≤ D index N ∧
    (∀ p ∈ short N, ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ N = p + r*q ∧ r < q ∧ (r:ℝ) < (q:ℝ)^index) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨residual hn he hb,lower_count hn le_rfl,fun _ => strict hn⟩

theorem short_count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : net N ≤ 0.16333400827 * H N) :
    (3439258:ℝ)/10^12 * H N < ((short N).card:ℝ) := by
  linarith only [residual hn he hb,h,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : net N ≤ 0.16333400827 * H N) {b : ℝ} (hb' : index ≤ b) :
    (3439258:ℝ)/10^12 * H N < (D b N:ℝ) :=
  lt_of_lt_of_le (short_count hn he hb h) (Nat.cast_le.mpr (lower_count hn hb'))

theorem narrow (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Single58.part N 3 + Single58.part N 4 ≤ 0.15162451054 * H N) :
    (3439258:ℝ)/10^12 * H N < (D index N:ℝ) := by
  exact count hn he hb (by linarith only [BP13.comparison hn,h,P13.hpos (above hn)]) le_rfl

theorem count_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    net N ≤ 0.16333400827 * H N →
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he h
  exact count hn he hb h (by norm_num [index,b170])

theorem article (h : ∀ N, Even N → threshold ≤ N →
    Prefix54.Uniform N ∧ net N ≤ 0.16333400827 * H N) : Statement312 := by
  intro N he hn
  exact count hn he (h N he hn).1 (h N he hn).2 (by norm_num [index,b170])

end Article169.Net59
