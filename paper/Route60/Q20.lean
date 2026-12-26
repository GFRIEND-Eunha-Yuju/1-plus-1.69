import Route60.Base60

/-! A dual certificate for additive one-mark prices at level one half.
The cost hypotheses below describe a continuous sieve budget, not an
estimate for primes. The diagonal tests are limiting rank-four shapes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.BQ20
open Real MeasureTheory intervalIntegral

def root (r : ℝ) : ℝ := 2 * log ((0.5-r)*200/21-1) / (0.5-r)

theorem root_cap {r : ℝ} (ha : 100/1149 ≤ r) (hb : r ≤ 0.105) :
    root r < 5.33 := by
  have h3 : log 3 ≤ 1.12 := by
    have h := log_le_log (by norm_num : (0:ℝ) < 3)
      (by norm_num : (3:ℝ) ≤ (1.035:ℝ)^32)
    rw [log_pow] at h
    push_cast at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.035)]
  have h := log_le_sub_one_of_pos
    (show 0 < ((0.5-r)*200/21-1)/3 by linarith only [hb])
  rw [log_div (by linarith only [hb]) (by norm_num)] at h
  apply (div_lt_iff₀ (by linarith only [hb] : 0 < 0.5-r)).mpr
  linarith only [h,h3,ha]

/-- Unit short credit. No direct debit beyond the remaining level.
Only one necessary family of rank-four cover constraints is imposed. -/
structure Cover (r : ℝ) (w C : ℝ → ℝ) : Prop where
  lo : 100/1149 ≤ r
  hi : r ≤ 0.105
  debit : ∀ s, 0.105 ≤ s → 0 ≤ w s
  cutoff : ∀ s, 0.5-r ≤ s → w s = 0
  cost : ∀ s, 0.105 ≤ s → 0 ≤ C s
  rate : ∀ s, 0.105 ≤ s → s < 0.5-r → 2*w s ≤ s*(0.5-r-s)*C s
  test : ∀ x z, 0.105 ≤ x → 0.105 ≤ z → r+2*x+z = 1 → 1 ≤ 2*w x + w z

variable {r : ℝ} {w C : ℝ → ℝ}

private theorem floor_rate (h : Cover r w C) {s k : ℝ} (hs : 0.105 ≤ s)
    (hk : 0 ≤ k) (hu : k*(s*(0.5-r-s)) ≤ 2) : k*w s ≤ C s := by
  by_cases hd : s < 0.5-r
  · linarith only [mul_le_mul_of_nonneg_left (h.rate s hs hd) hk,
      mul_le_mul_of_nonneg_right hu (h.cost s hs)]
  rw [h.cutoff _ (le_of_not_gt hd),mul_zero]
  exact h.cost s hs

def paired (r : ℝ) (C : ℝ → ℝ) (z : ℝ) := C z + C ((1-r)/2-z/2)/2

private theorem half (h : Cover r w C) {z : ℝ} (hz : 0.105 ≤ z) (ht : z ≤ 0.25) :
    0.5 ≤ w z := by
  have t := h.test z (1-r-2*z) hz (by linarith only [h.hi,ht]) (by ring)
  rw [h.cutoff (1-r-2*z) (by linarith only [ht])] at t
  linarith only [t]

private theorem panel (h : Cover r w C) {z u k m : ℝ}
    (hz : 0.105 ≤ z) (ht : z ≤ u) (hu : u ≤ 0.295) (hm : m ≤ w z)
    (hk : 0 ≤ k) (hl : k ≤ 184) (hc : k*((0.913-u)*(u-0.087)) ≤ 8) :
    k/4 + (46-k/4)*m ≤ paired r C z := by
  have hr : 0.087 ≤ r := by linarith only [h.lo]
  have hz0 : 0 ≤ z := by linarith only [hz]
  have h1 : 46*w z ≤ C z := floor_rate h hz (by norm_num) (by
    linarith only [sq_nonneg (z-0.2065),mul_le_mul_of_nonneg_left hr hz0])
  let x := (1-r)/2-z/2
  have hx : 0.105 ≤ x := by unfold x; linarith only [ht,hu,h.hi]
  have a : 4*(x*(0.5-r-x)) ≤ (0.913-u)*(u-0.087) := by
    have p := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 0.913-r by linarith only [h.hi])
    have q := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1-u-z by linarith only [ht,hu])
    unfold x
    linarith only [p,q]
  have h2 := floor_rate h hx hk (by linarith only [hc,mul_le_mul_of_nonneg_left a hk])
  have h3 := h.test x z hx hz (by unfold x; ring)
  unfold paired
  dsimp [x] at h2 h3
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hk,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ 46-k/4 by linarith only [hl])]

private theorem restrict {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume a b) (l : a ≤ c) (m : c ≤ d) (u : d ≤ b) :
    IntervalIntegrable f volume c d := by
  apply hf.mono_set
  rw [Set.uIcc_of_le m, Set.uIcc_of_le (l.trans (m.trans u))]
  exact Set.Icc_subset_Icc l u

private theorem rectangle {f : ℝ → ℝ} {a b c : ℝ} (ha : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hc : ∀ z ∈ Set.Icc a b, c ≤ f z) :
    (b-a)*c ≤ ∫ z in a..b, f z := by
  have h := integral_mono_on ha (intervalIntegrable_const (c := c)) hf hc
  rwa [intervalIntegral.integral_const,smul_eq_mul] at h

theorem paired_cost (h : Cover r w C)
    (hi : IntervalIntegrable (paired r C) volume 0.105 0.295) :
    5.81 ≤ ∫ z in (0.105:ℝ)..0.295, paired r C z := by
  have h1 := restrict hi le_rfl (by norm_num : (0.105:ℝ) ≤ 0.15) (by norm_num)
  have h2 := restrict hi (by norm_num) (by norm_num : (0.15:ℝ) ≤ 0.25) (by norm_num)
  have h3 := restrict hi (by norm_num) (by norm_num : (0.25:ℝ) ≤ 0.295) le_rfl
  have p := rectangle (by norm_num) h1 (c := 43) (fun z hz => by
    linarith only [panel h hz.1 hz.2 (by norm_num) (half h hz.1 (by linarith only [hz.2]))
      (k := 160) (by norm_num) (by norm_num) (by norm_num)])
  have q := rectangle (by norm_num) h2 (c := 32) (fun z hz => by
    linarith only [panel h (by linarith only [hz.1]) hz.2 (by norm_num)
      (half h (by linarith only [hz.1]) hz.2)
      (k := 72) (by norm_num) (by norm_num) (by norm_num)])
  have t := rectangle (by norm_num) h3 (c := 15) (fun z hz => by
    linarith only [panel h (by linarith only [hz.1]) hz.2 le_rfl
      (h.debit z (by linarith only [hz.1])) (k := 60) (by norm_num) (by norm_num) (by norm_num)])
  rw [← integral_add_adjacent_intervals (h1.trans h2) h3, ← integral_add_adjacent_intervals h1 h2]
  linarith only [p,q,t]

/-- Pairing maps [0.105,0.295] into a disjoint interval. The factor 1/2
is its Jacobian. The two integrability hypotheses allow piecewise prices. -/
theorem direct_cost (h : Cover r w C)
    (hc : IntervalIntegrable C volume 0.105 0.5)
    (ht : IntervalIntegrable (fun z => C ((1-r)/2-z/2)) volume 0.105 0.295) :
    5.81 ≤ ∫ s in (0.105:ℝ)..0.5, C s := by
  let l := (1-r)/2 - 0.295/2
  let u := (1-r)/2 - 0.105/2
  have hl : 0.295 ≤ l := by unfold l; linarith only [h.hi]
  have hm : l ≤ u := by unfold l u; linarith
  have hu : u ≤ 0.5 := by unfold u; linarith only [h.lo]
  have h0 : (0.105:ℝ) ≤ 0.295 := by norm_num
  have a := restrict hc le_rfl h0 (by norm_num)
  have b := restrict hc h0 hl (hm.trans hu)
  have c := restrict hc (h0.trans hl) hm hu
  have d := restrict hc (h0.trans (hl.trans hm)) hu le_rfl
  have t := paired_cost h (a.add (ht.div_const 2))
  unfold paired at t
  rw [intervalIntegral.integral_add a (ht.div_const 2),intervalIntegral.integral_div,
    integral_comp_sub_div C (by norm_num : (2:ℝ) ≠ 0),smul_eq_mul] at t
  have g : 0 ≤ ∫ s in (0.295:ℝ)..l, C s :=
    intervalIntegral.integral_nonneg hl fun s hs => h.cost s (h0.trans hs.1)
  have j : 0 ≤ ∫ s in u..(0.5:ℝ), C s :=
    intervalIntegral.integral_nonneg hu fun s hs => h.cost s (((h0.trans hl).trans hm).trans hs.1)
  rw [← integral_add_adjacent_intervals a (b.trans (c.trans d)),
    ← integral_add_adjacent_intervals b (c.trans d), ← integral_add_adjacent_intervals c d]
  change 5.81 ≤ (∫ s in (0.105:ℝ)..0.295, C s) + (2 * ∫ s in l..u, C s) / 2 at t
  linarith only [g,j,t]

/-- The remaining nonnegative expense can be priced at zero and the
normalized lower budget is still strictly negative. -/
theorem no_margin (h : Cover r w C)
    (hc : IntervalIntegrable C volume 0.105 0.5)
    (ht : IntervalIntegrable (fun z => C ((1-r)/2-z/2)) volume 0.105 0.295)
    {expense : ℝ} (he : 0 ≤ expense) :
    root r - (∫ s in (0.105:ℝ)..0.5, C s) - expense < -0.48 := by
  linarith only [direct_cost h hc ht,root_cap h.lo h.hi,he]

/-- The switched triple multiplier is four in this budget. The larger
side is outside the direct level. No rank-four hypothesis is needed. -/
theorem switch_floor {s w₀ c j : ℝ} (ha : 100/1149 ≤ r)
    (hs : 0.105 ≤ s) (hc : 0 ≤ c) (hj : 0 ≤ j)
    (hd : 2*w₀ ≤ s*(0.5-r-s)*c ∨ w₀ = 0)
    (ht : 4*max 0 (1-w₀) ≤ s*(1-r-s)*j) :
    4 ≤ s*(1-r-s)*(c+j) ∧ 19 ≤ c+j := by
  have hp : 0 ≤ s := by linarith only [hs]
  have hq : 0 ≤ r := by linarith only [ha]
  have h1 : 4*w₀ ≤ s*(1-r-s)*c ∨ w₀ = 0 := by
    rcases hd with hd|hd
    · left
      have hm := mul_nonneg (mul_nonneg hp (add_nonneg hq hp)) hc
      linarith only [hd,hm]
    · exact Or.inr hd
  have h2 : 4 ≤ s*(1-r-s)*(c+j) := by
    rcases h1 with h1|h1
    · linarith only [h1,ht,le_max_right (0:ℝ) (1-w₀)]
    · rw [h1,sub_zero,max_eq_right (by norm_num : (0:ℝ) ≤ 1)] at ht
      have hpos : 0 ≤ s*(1-r-s) := by
        by_contra! hn
        linarith only [ht,mul_nonpos_of_nonpos_of_nonneg hn.le hj]
      linarith only [ht,mul_nonneg hpos hc]
  have h3 : 19*(s*(1-r-s)) ≤ 4 := by
    linarith only [mul_le_mul_of_nonneg_right ha hp,sq_nonneg (s-0.4565),hp]
  exact ⟨h2, by linarith only [h2,mul_le_mul_of_nonneg_right h3 (add_nonneg hc hj)]⟩

/-- Even allowing higher ranks to be free, direct plus switched triple
pricing alone consumes more than the root. -/
theorem switch_gap {J : ℝ → ℝ} (ha : 100/1149 ≤ r) (hb : r ≤ 0.105)
    (hi : IntervalIntegrable (fun s => C s + J s) volume 0.105 ((1-r)/2))
    (prices : ∀ s ∈ Set.Icc (0.105:ℝ) ((1-r)/2), 0 ≤ C s ∧ 0 ≤ J s ∧
      (2*w s ≤ s*(0.5-r-s)*C s ∨ w s = 0) ∧
      4*max 0 (1-w s) ≤ s*(1-r-s)*J s) :
    root r + 1.17 < ∫ s in (0.105:ℝ)..((1-r)/2), (C s + J s) := by
  have hm := rectangle (by linarith only [hb]) hi (c := 19) (fun s hs => by
    obtain ⟨hc,hj,hd,ht⟩ := prices s hs
    exact (switch_floor ha hs.1 hc hj hd ht).2)
  linarith only [hm,root_cap ha hb,hb]

open Finset

/-- The unnormalized truncated Richert weight. -/
def richert (N p : ℕ) (y : ℝ) :=
  4*y-1 - ∑ q ∈ (N-p).primeFactors, max 0 (y - V04.size N q)

def triples (N : ℕ) (y : ℝ) :=
  ∑ p ∈ Base59.single N with (N-p).primeFactorsList.length = 3, max 0 (richert N p y)

theorem tail {N p : ℕ} {y : ℝ} (hp : p ∈ Base59.single N) (hy : 0 ≤ y)
    (hk : 4 ≤ (N-p).primeFactorsList.length) : richert N p y < 0 := by
  obtain ⟨hcard,hsum⟩ := BG19.clean_sizes (mem_filter.mp hp).1
  have he := sum_le_sum (s := (N-p).primeFactors)
    (fun q _ => le_max_right (0:ℝ) (y - V04.size N q))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hcard,hsum] at he
  have ht : (4:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hk
  unfold richert
  linarith only [he,mul_le_mul_of_nonneg_right ht hy,BP19.size_lt_one hp]

/-- Finite combinatorial reduction only. This supplies no sieve bound. -/
theorem rank_three {N : ℕ} {y : ℝ} (hn : threshold ≤ N) (hy : 0 ≤ y) (hu : y ≤ 0.5) :
    (∑ p ∈ Base59.single N, richert N p y) ≤ (D b170 N:ℝ) + triples N y := by
  have hd : ((Band59.short N).card:ℝ) ≤ D b170 N :=
    Nat.cast_le.mpr (Band59.lower_count hn (b := b170) (by norm_num [Band59.index,b170]))
  refine le_trans ?_ (add_le_add_left hd (triples N y))
  rw [← mul_one (((Band59.short N).card):ℝ), ← nsmul_eq_mul, ← sum_const]
  unfold Band59.short
  unfold triples
  rw [sum_filter,sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  by_cases hs : (N-p).primeFactorsList.length < 3
  · rw [ite_eq_left hs,ite_eq_right hs.ne,add_zero]
    unfold richert
    exact sub_le_iff_le_add.mpr (by
      have h := sum_nonneg (s := (N-p).primeFactors)
        (fun q _ => le_max_left (0:ℝ) (y - V04.size N q))
      linarith only [hu,h])
  rw [ite_eq_right hs,zero_add]
  split
  · exact le_max_right _ _
  · exact (tail hp hy (by omega)).le

/-- Capping each individual payment at the whole unit credit is allowed. -/
def clipped (r y s : ℝ) := min 1 (max 0 (y-s) / (3*y-1+r))

def tariff (r : ℝ) (w : ℝ → ℝ) (s : ℝ) :=
  if s < 0.5-r then 2*w s / (s*(0.5-r-s)) else 0

theorem clipped_cover {y : ℝ} (ha : 100/1149 ≤ r) (hb : r ≤ 0.105)
    (hy : 1-r < 3*y) (hd : y ≤ 0.5-r) :
    Cover r (clipped r y) (tariff r (clipped r y)) := by
  have hp : 0 < 3*y-1+r := by linarith only [hy]
  have nn : ∀ s, 0 ≤ clipped r y s := fun s =>
    le_min zero_le_one (div_nonneg (le_max_left _ _) hp.le)
  refine ⟨ha,hb,fun s _ => nn s,?_,?_,?_,?_⟩
  · intro s hs
    unfold clipped
    rw [max_eq_left (sub_nonpos.mpr (hd.trans hs)),zero_div,min_eq_right zero_le_one]
  · intro s hs
    unfold tariff
    split
    · exact div_nonneg (mul_nonneg (by norm_num) (nn s))
        (mul_nonneg (by linarith only [hs]) (by linarith))
    · exact le_rfl
  · intro s hs hu
    have he : 0 < s*(0.5-r-s) := mul_pos (by linarith only [hs]) (by linarith only [hu])
    rw [tariff,ite_eq_left hu,mul_div_cancel₀ _ he.ne']
  · intro x z _ _ he
    by_cases hx : 1 ≤ max 0 (y-x)/(3*y-1+r)
    · have h : clipped r y x = 1 := min_eq_left hx
      linarith only [h,nn z]
    by_cases hz : 1 ≤ max 0 (y-z)/(3*y-1+r)
    · have h : clipped r y z = 1 := min_eq_left hz
      linarith only [h,nn x]
    unfold clipped
    rw [min_eq_right (le_of_not_ge hx),min_eq_right (le_of_not_ge hz),
      ← mul_div_assoc, ← add_div,le_div_iff₀ hp]
    linarith only [he,le_max_right (0:ℝ) (y-x),le_max_right (0:ℝ) (y-z)]

/-- For a strict cutoff the concrete capped price is continuous on the
integration domain. The negative bound now needs only scalar hypotheses. -/
theorem clipped_gap {y expense : ℝ} (ha : 100/1149 ≤ r) (hb : r ≤ 0.105)
    (hy : 1-r < 3*y) (hd : y < 0.5-r) (he : 0 ≤ expense) :
    root r - (∫ s in (0.105:ℝ)..0.5, tariff r (clipped r y) s) - expense < -0.48 := by
  have eq : tariff r (clipped r y) = fun s =>
      2*clipped r y s / (s*max (0.5-r-y) (0.5-r-s)) := by
    funext s
    by_cases hs : y ≤ s
    · have hz : clipped r y s = 0 := by
        rw [clipped,max_eq_left (sub_nonpos.mpr hs),zero_div,min_eq_right zero_le_one]
      simp [tariff,hz]
    · rw [tariff,ite_eq_left ((lt_of_not_ge hs).trans hd),
        max_eq_right (by linarith only [hs] : 0.5-r-y ≤ 0.5-r-s)]
  have cont : ContinuousOn (tariff r (clipped r y)) (Set.Ici 0.105) := by
    rw [eq]
    have cw : Continuous (clipped r y) := by unfold clipped; fun_prop
    refine (continuous_const.mul cw).continuousOn.div (by fun_prop) ?_
    intro s hs
    have hs' : 0.105 ≤ s := hs
    exact (mul_pos (by linarith only [hs']) (lt_of_lt_of_le (sub_pos.mpr hd)
      (le_max_left _ (0.5-r-s)))).ne'
  refine no_margin (clipped_cover ha hb hy hd.le) ?_ ?_ he
  · apply ContinuousOn.intervalIntegrable
    apply cont.mono
    rw [Set.uIcc_of_le (by norm_num : (0.105:ℝ) ≤ 0.5)]
    exact fun _ hs => hs.1
  · apply ContinuousOn.intervalIntegrable
    refine cont.comp (by fun_prop : ContinuousOn (fun z : ℝ => (1-r)/2-z/2) _) ?_
    rw [Set.uIcc_of_le (by norm_num : (0.105:ℝ) ≤ 0.295)]
    intro z hz
    change 0.105 ≤ (1-r)/2-z/2
    linarith only [hb,hz.2]

end Article169.BQ20
