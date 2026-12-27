import Close87

/-! Translation to the separate error parameters in Joint.from_groups.
The obstruction below applies to a specified numerical majorant.
It asserts no lower bound on the number of excluded pairs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.Price87
open Real Charge55 Finset
variable {N : ℕ}

theorem base :
    2.366120879357631 ≤ Pricing.adjusted * log (500000/349999) ∧
    Pricing.adjusted * log (500000/349999) ≤ 2.366120879357989 := by
  have h : 0.356677801085671162 ≤ log (500000/349999) ∧
      log (500000/349999) ≤ 0.356677801085671163 := by
    have h := Real.sum_range_sub_log_div_le (x := 150001/849999) (by norm_num) 16
    norm_num [sum_range_succ] at h
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have h0 : 0 ≤ log (500000/349999) := by linarith only [h.1]
  have hl := mul_le_mul_of_nonneg_right Pricing.rounding.2.1.le h0
  have hu := mul_le_mul_of_nonneg_right Pricing.rounding.2.2 h0
  constructor <;> linarith only [hl,hu,h.1,h.2]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    Pricing.Upper N 0.488341416459300 := by
  unfold Pricing.Upper
  exact (Product86.off_diagonal hn he).trans (mul_le_mul_of_nonneg_right
    (by linarith only [base.1]) (P13.hpos (above hn)).le)

def fixedPrice (N : ℕ) :=
  (8.001617521 / 2) * CN N / log N * (Product85.region N).card

theorem price_floor (hn : threshold ≤ N) :
    2.854462295816930 * H N ≤ fixedPrice N := by
  have hp := P13.hpos (above hn)
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hm := mul_le_mul_of_nonneg_left (A86N05.region_floor hn)
    (show 0 ≤ (8.001617521 / 2) * CN N / log N by positivity)
  refine le_trans ?_ hm
  calc
    _ ≤ ((8.001617521 / 2) * 0.713471317099444319910899332010271343574) * H N :=
      mul_le_mul_of_nonneg_right (by norm_num) hp.le
    _ = _ := by unfold H; ring

theorem required (hn : threshold ≤ N) {e : ℝ}
    (h : fixedPrice N ≤ (Pricing.adjusted * log (500000/349999) + e) * H N) :
    0.488341416458941 ≤ e := by
  apply le_of_mul_le_mul_right _ (P13.hpos (above hn))
  linarith only [price_floor hn,h,mul_le_mul_of_nonneg_right base.2 (P13.hpos (above hn)).le]

theorem separate (hn : threshold ≤ N) {er ea eb : ℝ}
    (hr : 0 ≤ er) (ha : 0 ≤ ea)
    (hb : fixedPrice N ≤ (Pricing.adjusted * log (500000/349999) + eb) * H N) :
    ¬ er + ea + eb + 1/10^98 ≤ 1/25000 := by
  linarith only [required hn hb,hr,ha]

theorem joint (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.528057371883846143 ∧ Pricing.Upper N 0.488341416459300 ∧
    0.220819759868324178 * H N < Close87.net N + 0.178 * Close86.gap N := by
  have hr := (Close87.rows N he hn).2.2.1
  rw [← Nero.e] at hn
  exact ⟨hr,upper hn he,Close87.budget hn he⟩

#print axioms base
#print axioms upper
#print axioms price_floor
#print axioms required
#print axioms separate
#print axioms joint
end Article169.Price87
