import R61.Base61

/-! R61 integration surface for the completed R60 Q20 certificate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16384
open scoped Classical
open Real MeasureTheory intervalIntegral

namespace Article169.Pool61

abbrev Q20Cover := Article169.BQ20.Cover
abbrev q20Root := Article169.BQ20.root
abbrev q20Paired := Article169.BQ20.paired
abbrev q20Richert := Article169.BQ20.richert
abbrev q20Triples := Article169.BQ20.triples
abbrev q20Clipped := Article169.BQ20.clipped
abbrev q20Tariff := Article169.BQ20.tariff

def rootUpper : ℝ := 5.33
def pairedLower : ℝ := 5.81
def marginUpper : ℝ := -0.48
def switchGap : ℝ := 1.17

theorem root_cap {r : ℝ} (ha : 100/1149 ≤ r) (hb : r ≤ 0.105) :
    q20Root r < rootUpper := by
  simpa [rootUpper] using (Article169.BQ20.root_cap ha hb)

theorem paired_cost {r : ℝ} {w C : ℝ → ℝ}
    (h : Q20Cover r w C)
    (hi : IntervalIntegrable (q20Paired r C) volume 0.105 0.295) :
    pairedLower ≤ ∫ z in (0.105 : ℝ)..0.295, q20Paired r C z := by
  simpa [pairedLower] using (Article169.BQ20.paired_cost h hi)

theorem direct_cost {r : ℝ} {w C : ℝ → ℝ}
    (h : Q20Cover r w C)
    (hc : IntervalIntegrable C volume 0.105 0.5)
    (ht : IntervalIntegrable (fun z => C ((1-r)/2-z/2)) volume 0.105 0.295) :
    pairedLower ≤ ∫ s in (0.105 : ℝ)..0.5, C s := by
  simpa [pairedLower] using (Article169.BQ20.direct_cost h hc ht)

theorem no_margin {r : ℝ} {w C : ℝ → ℝ}
    (h : Q20Cover r w C)
    (hc : IntervalIntegrable C volume 0.105 0.5)
    (ht : IntervalIntegrable (fun z => C ((1-r)/2-z/2)) volume 0.105 0.295)
    {expense : ℝ} (he : 0 ≤ expense) :
    q20Root r - (∫ s in (0.105 : ℝ)..0.5, C s) - expense < marginUpper := by
  simpa [marginUpper] using (Article169.BQ20.no_margin h hc ht he)

theorem switch_gap {r : ℝ} {w C J : ℝ → ℝ}
    (ha : 100/1149 ≤ r) (hb : r ≤ 0.105)
    (hi : IntervalIntegrable (fun s => C s + J s) volume 0.105 ((1-r)/2))
    (prices : ∀ s ∈ Set.Icc (0.105 : ℝ) ((1-r)/2), 0 ≤ C s ∧ 0 ≤ J s ∧
      (2*w s ≤ s*(0.5-r-s)*C s ∨ w s = 0) ∧
      4*max 0 (1-w s) ≤ s*(1-r-s)*J s) :
    q20Root r + switchGap <
      ∫ s in (0.105 : ℝ)..((1-r)/2), (C s + J s) := by
  simpa [switchGap] using (Article169.BQ20.switch_gap ha hb hi prices)

theorem rank_three {N : ℕ} {y : ℝ} (hn : threshold ≤ N) (hy : 0 ≤ y) (hu : y ≤ 0.5) :
    (∑ p ∈ Base59.single N, q20Richert N p y) ≤ (D b170 N : ℝ) + q20Triples N y := by
  exact Article169.BQ20.rank_three hn hy hu

theorem clipped_gap {r y expense : ℝ} (ha : 100/1149 ≤ r) (hb : r ≤ 0.105)
    (hy : 1-r < 3*y) (hd : y < 0.5-r) (he : 0 ≤ expense) :
    q20Root r - (∫ s in (0.105 : ℝ)..0.5, q20Tariff r (q20Clipped r y) s) - expense < marginUpper := by
  simpa [marginUpper] using (Article169.BQ20.clipped_gap ha hb hy hd he)

end Article169.Pool61
