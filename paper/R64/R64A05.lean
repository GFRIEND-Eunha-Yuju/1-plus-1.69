import Route60.Pool60

/-! Charge the excess above 0.0992 only once. Subtract it from the first
coordinate of the pair price before taking a product-level upper bound.
The same restricted moment then enters both terms with opposite signs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.R64A05
open Finset Filter Base59 BM19 Anchor57
open BQ19 (positive)
open private Article169.BQ19.factor_cap Article169.BQ19.repeated Article169.BQ19.rows
  Article169.BQ19.on_pool from Route60.Q19
open private Article169.BP07.price Article169.BP07.point Article169.BP07.exchange
  from Route59.P07
open private Article169.BF15.factor Article169.BF15.plane Article169.BF15.gap
  Article169.BF15.edge Article169.BF15.A Article169.BF15.B Article169.BF15.C
  Article169.BF15.D from Route56.F15
open private Article169.BP05.moment Article169.BP05.pos from Route59.P05
open private Article169.BM04.price_pair from Route57.M04
open private Article169.BM15.discrepancy from Route57.M15
variable {N p q : ℕ}

-- The slice decomposition and incidence identities below specialize Route60.Q19
-- to the new threshold. The pair estimate uses the remaining, capped weight.
private def slice (N : ℕ) (a b : ℝ) :=
  (primes (Cut.z N b) \ primes (Cut.z N a)).filter fun q ↦ ¬ q ∣ N

private theorem band_split (hn : threshold ≤ N) (f : ℕ → ℝ) :
    ∑ r ∈ J12a.band N 0, f r = (∑ r ∈ slice N (100/1149) 0.0992, f r) +
      ∑ r ∈ slice N 0.0992 0.105, f r := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have mono : Monotone (fun t : ℝ ↦ primes (Cut.z N t)) := by
    intro a b h r hr
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hr).1).trans_le
      (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN h))), (mem_filter.mp hr).2⟩
  have h₀ := mono (show (100:ℝ)/1149 ≤ 0.0992 by norm_num)
  have h₁ := mono (show (0.0992:ℝ) ≤ 0.105 by norm_num)
  rw [BD11.band_eq hn (by decide : 0 < 16),
    show Range52.edge 0 = 100/1149 by norm_num [Range52.edge, Tables.edges, List.getD],
    show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge, Tables.edges, List.getD]]
  simp only [slice, sum_filter]
  rw [sum_sdiff_eq_sub (h₀.trans h₁), sum_sdiff_eq_sub h₀, sum_sdiff_eq_sub h₁]
  ring

private theorem width : 0.056822335866 ≤ Real.log (0.105 / 0.0992) := by
  let x : ℝ := 58/2042
  have h := Real.sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 4
  rw [show (1+x)/(1-x) = 0.105 / 0.0992 by norm_num [x]] at h
  norm_num [sum_range_succ, x] at h
  linarith only [h]

/-- Excess over the new cap for one anchor. -/
def premium (N r : ℕ) := max 0 (V04.size N r - 0.0992)

theorem moment (hn : threshold ≤ N) :
    ∑ r ∈ J12a.band N 0, premium N r / ((r:ℝ)-1) ≤ 0.000163224286 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := Real.log_pos hN
  have h0 := zero_lt_one.trans hN
  have hbig := K15.huge hn
  have low : 0.0992 - 100/1149 - 1/10^12 ≤
      ∑ r ∈ slice N (100/1149) 0.0992, V04.size N r / ((r:ℝ)-1) := by
    have h := BG03.interval_lower hn (by norm_num : (0.01:ℝ) ≤ 100/1149)
      (by norm_num : (100:ℝ)/1149 ≤ 0.0992)
    simp_rw [V04.size, div_right_comm (Real.log _) (Real.log N) _]
    rw [← sum_div, le_div_iff₀ hl]
    unfold slice
    linarith only [hbig, h]
  have tall : 0.056822335866 - 2/10^12 ≤
      ∑ r ∈ slice N 0.0992 0.105, 1/((r:ℝ)-1) :=
    (sub_le_sub width le_rfl).trans (BD11.interval_lower hn (by norm_num)
      (by norm_num) (by norm_num))
  have all := BE15.moment hn (by decide : 0 < 16)
  rw [band_split hn, show Range52.edge 0 = 100/1149 by
      norm_num [Range52.edge, Tables.edges, List.getD],
    show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge, Tables.edges, List.getD]] at all
  have left : (∑ r ∈ slice N (100/1149) 0.0992, premium N r / ((r:ℝ)-1)) = 0 := by
    refine sum_eq_zero fun r hr ↦ ?_
    obtain ⟨hm,hp⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hr).1).1
    have hu : V04.size N r ≤ 0.0992 := by
      rw [V04.size, div_le_iff₀ hl, ← Real.log_rpow h0]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (Nat.lt_ceil.mp (mem_range.mp hm)).le
    rw [premium, max_eq_left (sub_nonpos.mpr hu), zero_div]
  have right : (∑ r ∈ slice N 0.0992 0.105, premium N r / ((r:ℝ)-1)) =
      (∑ r ∈ slice N 0.0992 0.105, V04.size N r / ((r:ℝ)-1)) -
      0.0992 * ∑ r ∈ slice N 0.0992 0.105, 1/((r:ℝ)-1) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hm,hout⟩ := mem_sdiff.mp (mem_filter.mp hr).1
    have hr' : Cut.z N 0.0992 ≤ r := le_of_not_gt fun h ↦
      hout (mem_filter.mpr ⟨mem_range.mpr h, (mem_filter.mp hm).2⟩)
    have hu : 0.0992 ≤ V04.size N r := by
      rw [V04.size, le_div_iff₀ hl, ← Real.log_rpow h0]
      exact Real.log_le_log (by positivity) (Nat.ceil_le.mp hr')
    rw [premium, max_eq_right (sub_nonneg.mpr hu), sub_div, mul_one_div]
  rw [band_split hn, left, zero_add, right]
  change (∑ r ∈ _, V04.size N r / ((r:ℝ)-1)) +
    (∑ r ∈ _, V04.size N r / ((r:ℝ)-1)) ≤ _ at all
  linarith only [all, low, tall]

/-- The first moment of the excess on the actual sieved pool. -/
theorem premium_bound (hn : threshold ≤ N) (he : Even N) :
    ∑ r ∈ J12a.band N 0, premium N r * S14.count N r ≤
      BE11.base N * 1.006022 * (∑ r ∈ J12a.band N 0, premium N r / ((r:ℝ)-1)) +
      0.0058 * (3 * Charge55.totalErr N) := by
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f := Charge55.excess N (BL18.radius N)) hs
    (fun _ _ _ ↦ abs_nonneg _)).trans (Charge55.error hn he (BD19.admissible hn))
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (Sift.positive_density he _).le
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr
    (by norm_num : (0:ℝ) ≤ 0.0058)))
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun r hr ↦ ?_
    have hn0 : 0 ≤ premium N r := le_max_left _ _
    have hn1 : premium N r ≤ 0.0058 :=
      max_le (by norm_num) (by linarith only [(band_size hr).2])
    have hpr := (Prime55.facts hn (hs hr)).1
    have hq : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hpr.one_le)
    have hx := mul_le_mul_of_nonneg_left (Article169.BQ19.factor_cap hn hr) hp
    refine (mul_le_mul_of_nonneg_left
      (Charge55.pointwise hn he (hs hr) (BL18.radius N)) hn0).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right hn1 (abs_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (div_nonneg hn0 hq))
    unfold Charge55.scalar BE11.base
    exact le_of_eq (by ring)

private theorem account (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (if p ∈ positive N then boosted N p else 0) +
      (if p ∈ Article169.BQ19.repeated N then boosted N p else 0) +
      (∑ x ∈ (start N p).offDiag, premium N x.1) ≤
    (if p ∈ positive N then (0.2772:ℝ) else 0) + (∑ r ∈ start N p, premium N r) +
      ∑ x ∈ (start N p).offDiag, Article169.BP07.price N x := by
  have hlt : p < N := by
    have h := (mem_filter.mp hp).2.1
    omega
  have hpair : (∑ x ∈ (start N p).offDiag, premium N x.1) ≤
      ∑ x ∈ (start N p).offDiag, Article169.BP07.price N x := by
    refine sum_le_sum fun x hx ↦ ?_
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hx
    have hl := (start_size ha).1
    have hr := (start_size hb).1
    unfold Sift.ordinary at hl hr
    unfold premium Article169.BP07.price
    exact max_le (by linarith only [hl,hr]) (by linarith only [hr])
  by_cases h : p ∈ positive N
  · have ha := (mem_filter.mp (mem_filter.mp h).1).2
    have hnot : p ∉ Article169.BQ19.repeated N := fun h' ↦ by
      have h2 := (mem_filter.mp h').2
      omega
    rw [ite_eq_left h, ite_eq_right hnot, add_zero, ite_eq_left h]
    refine add_le_add ?_ hpair
    obtain ⟨r,hr⟩ := card_eq_one.mp ha
    rw [boosted_eq hlt, hr, sum_singleton, sum_singleton]
    have hs : 0 ≤ side N p r := sum_nonneg fun _ _ ↦ le_max_left _ _
    have hu : V04.size N r - 0.0992 ≤ premium N r := le_max_right _ _
    linarith only [hs,hu]
  rw [ite_eq_right h, ite_eq_right h, zero_add, zero_add]
  have h0 : 0 ≤ ∑ r ∈ start N p, premium N r := sum_nonneg fun _ _ ↦ le_max_left _ _
  by_cases h2 : p ∈ Article169.BQ19.repeated N
  · rw [ite_eq_left h2]
    have hk := (mem_filter.mp h2).2
    rcases hk.eq_or_lt with hk' | hk'
    · have hh : (∑ x ∈ (start N p).offDiag, premium N x.1) =
          ∑ r ∈ start N p, premium N r := by
        rw [Article169.BQ19.rows]
        refine sum_congr rfl fun r hr ↦ ?_
        dsimp only
        rw [sum_const, card_erase_of_mem hr, ← hk']
        simp
      rw [hh, add_comm (boosted N p)]
      exact add_le_add le_rfl (Article169.BP07.point hn hp hk)
    exact add_le_add ((boosted_negative hlt hk').le.trans h0) hpair
  rw [ite_eq_right h2]
  exact add_le_add h0 hpair

private theorem exchange_one (N : ℕ) :
    (∑ r ∈ J12a.band N 0, premium N r * S14.count N r) =
      ∑ p ∈ V20.survivors N, ∑ r ∈ start N p, premium N r := by
  simp only [start, sum_filter]
  rw [sum_comm (s := V20.survivors N)]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

private theorem exchange_two (N : ℕ) :
    (∑ x ∈ pairs N 0, premium N x.1 * actual N x) =
      ∑ p ∈ V20.survivors N, ∑ x ∈ (start N p).offDiag, premium N x.1 := by
  rw [sum_congr rfl (fun x hx ↦ congrArg (premium N x.1 * ·) (BM13.actual_of_pair hx))]
  simp only [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  have h : (pairs N 0).filter (fun x ↦ x.1 ∣ N-p ∧ x.2 ∣ N-p) =
      (start N p).offDiag := by
    ext x
    simp only [pairs, start, mem_filter, mem_product, mem_offDiag]
    tauto
  rw [← sum_filter, h]


private def g (N p : ℕ) : ℝ := V04.size N p - Sift.ordinary
private def line (N p : ℕ) : ℝ := 1.062757 + 1.83367 * g N p

private theorem limits (hp : p ∈ J12a.band N 0) :
    0 ≤ g N p ∧ g N p ≤ 0.017968 ∧ premium N p ≤ g N p := by
  obtain ⟨hl,hu⟩ := band_size hp
  unfold g premium
  unfold Sift.ordinary at hl ⊢
  exact ⟨by linarith, by linarith, max_le (by linarith) (by linarith)⟩

private theorem plane_bound {u v : ℝ} (hu : 0 ≤ u) (hx : u ≤ 0.017968)
    (hv : 0 ≤ v) (hy : v ≤ 0.017968) :
    Article169.BF15.plane 0 0 u v ≤ 1.062757 + 1.83367 * v ∧
    Article169.BF15.plane 0 0 u v ≤ 1.062757 + 1.83367 * u := by
  have h : Article169.BF15.A 0 0 ≤ (1.042714:ℚ) ∧
      Article169.BF15.B 0 0 ≤ (1.115481:ℚ) ∧
      Article169.BF15.C 0 0 ≤ (1.115481:ℚ) ∧
      Article169.BF15.D 0 0 ≤ (39.970346:ℚ) := by decide +kernel
  obtain ⟨ha,hb,hc,hd⟩ := h
  have ha' := (Rat.cast_le (K := ℝ)).mpr ha
  have hb' := (Rat.cast_le (K := ℝ)).mpr hb
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  have hd' := (Rat.cast_le (K := ℝ)).mpr hd
  simp only [Rat.cast_ofScientific] at ha' hb' hc' hd'
  have he : Article169.BF15.plane 0 0 u v ≤
      1.042714 + 1.115481*u + (1.115481 + 39.970346*u)*v :=
    add_le_add (add_le_add ha' (mul_le_mul_of_nonneg_right hb' hu))
      (mul_le_mul_of_nonneg_right (add_le_add hc' (mul_le_mul_of_nonneg_right hd' hu)) hv)
  constructor
  · linarith only [he,hx,hv,mul_le_mul_of_nonneg_right hx hv]
  · linarith only [he,hy,hu,mul_le_mul_of_nonneg_right hy hu]

private theorem kernel (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0)
    (hq : q ∈ J12a.band N 0) (hne : p ≠ q) :
    Kernel53.factor true N Sift.ordinary (BE07.radius N {p,q}) ≤ min (line N q) (line N p) := by
  have h := Article169.BF15.factor hn (by decide : 0 < 3) (by decide : 0 < 3) hp hq hne
  have eq (r : ℕ) : Article169.BF15.gap N 0 r = g N r := by
    norm_num [Article169.BF15.gap, Article169.BF15.edge, Tables.edges, List.getD,
      g, V04.size, Sift.ordinary]
  rw [eq,eq] at h
  obtain ⟨h₁,h₂⟩ := plane_bound (limits hp).1 (limits hp).2.1 (limits hq).1 (limits hq).2.1
  exact h.trans (le_min h₁ h₂)

private theorem row_bound (hn : threshold ≤ N) :
    (∑ p ∈ J12a.band N 0, line N p * Z13.a p) ≤ 0.202456 := by
  have hu : (∑ p ∈ J12a.band N 0, Z13.a p) ≤ 0.187682164 := by
    refine (BL09.band_numeric hn (by decide : 0 < 16)).trans ?_
    norm_num [BL09.width, List.getD]
  have hm : (∑ p ∈ J12a.band N 0, g N p * Z13.a p) ≤ 0.00163340626732 :=
    Article169.BP05.moment hn
  simp only [line, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  linarith only [hu,hm]

private def residual (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  (g N x.1 - premium N x.1) + g N x.2

private def model (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  ((g N x.1 - premium N x.1) * Z13.a x.1) * (line N x.2 * Z13.a x.2) +
    (line N x.1 * Z13.a x.1) * (g N x.2 * Z13.a x.2)

private theorem line_nonneg (hp : p ∈ J12a.band N 0) : 0 ≤ line N p := by
  unfold line
  linarith only [(limits hp).1]

/-- Bound each coordinate against the opposite integrated row. -/
private theorem pointwise (hn : threshold ≤ N) (he : Even N) {x : ℕ × ℕ}
    (hx : x ∈ pairs N 0) :
    residual N x * actual N x ≤ 12.902353 * H N * model N x +
      Article169.BM15.discrepancy N {x.1,x.2} := by
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  have pp := (Prime55.facts hn (mem_filter.mp hp).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  have h0 := sub_nonneg.mpr (limits hp).2.2
  have h1 := (limits hq).1
  have hr : 0 ≤ residual N x := add_nonneg h0 h1
  have hr' : residual N x ≤ 1 := by
    unfold residual
    have hp0 : 0 ≤ premium N x.1 := le_max_left _ _
    linarith only [hp0,(limits hp).2.1,(limits hq).2.1]
  have h := kernel hn hp hq hne
  have left := Article169.BM04.price_pair hn he pp pq hne
    (h.trans (min_le_left _ _)) (line_nonneg hq)
  have right := Article169.BM04.price_pair hn he pp pq hne
    (h.trans (min_le_right _ _)) (line_nonneg hp)
  let t : Finset ℕ := {x.1,x.2}
  have ha : actual N x ≤
      Ideal53.price true N (Sift.modulus t) Sift.ordinary (BE07.radius N t) (T09.X N) +
      Article169.BM15.discrepancy N t := by
    refine (Test53.tests hn he (by norm_num [Sift.ordinary] : 0 < Sift.ordinary)
      (Sift.modulus t) (BE07.radius N t)).2.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  refine (mul_le_mul_of_nonneg_left ha hr).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) hr')
  rw [residual, add_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left left h0)
    (mul_le_mul_of_nonneg_left right h1)).trans_eq (by unfold model Z13.a; ring)

private def partialMoment (N : ℕ) :=
  ∑ r ∈ J12a.band N 0, premium N r / ((r:ℝ)-1)

private theorem rectangle (hn : threshold ≤ N) :
    (∑ x ∈ pairs N 0, model N x) ≤
      0.202456 * (2 * 0.00163340626732 - partialMoment N) := by
  let s := J12a.band N 0
  let G := ∑ r ∈ s, g N r * Z13.a r
  let L := ∑ r ∈ s, line N r * Z13.a r
  have hg : G ≤ 0.00163340626732 := Article169.BP05.moment hn
  have hl : L ≤ 0.202456 := row_bound hn
  have ht : 0 ≤ 2 * G - partialMoment N := by
    have h1 : 0 ≤ G := sum_nonneg fun _ hr ↦
      mul_nonneg (limits hr).1 (Article169.BP05.pos hn hr)
    have h2 : partialMoment N ≤ G := by
      refine sum_le_sum fun r hr ↦ ?_
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_right (limits hr).2.2 (Article169.BP05.pos hn hr)
    linarith only [h1,h2]
  calc
    _ ≤ ∑ x ∈ s ×ˢ s, model N x := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ ↦ ?_
      obtain ⟨hp,hq⟩ := mem_product.mp hx
      have ha := Article169.BP05.pos hn hp
      have hb := Article169.BP05.pos hn hq
      exact add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (limits hp).2.2) ha)
          (mul_nonneg (line_nonneg hq) hb))
        (mul_nonneg (mul_nonneg (line_nonneg hp) ha) (mul_nonneg (limits hq).1 hb))
    _ = L * (2 * G - partialMoment N) := by
      have h : partialMoment N = ∑ r ∈ s, premium N r * Z13.a r := by
        simp only [partialMoment,s,Z13.a,mul_one_div]
      rw [h]
      unfold L G
      simp only [sum_product, model, sum_add_distrib, ← mul_sum, ← sum_mul,
        sub_mul, sum_sub_distrib]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hl ht).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hg]) (by norm_num))

private theorem integrated (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ pairs N 0, residual N x * actual N x) ≤
      12.902353 * H N * (0.202456 * (2 * 0.00163340626732 - partialMoment N)) +
        6 * Charge55.totalErr N := by
  refine (sum_le_sum fun _ hx ↦ pointwise hn he hx).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (rectangle hn)
    (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) (BM15.error hn he (by decide))

/-- Subtract the premium before applying the upper pair sieve. The remaining
coefficient of the restricted moment is positive, so only its upper bound is used. -/
theorem joint_bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ r ∈ J12a.band N 0, premium N r * S14.count N r) +
      (∑ x ∈ pairs N 0, (V04.size N x.1 + V04.size N x.2 - 0.1165) * actual N x) -
      (∑ x ∈ pairs N 0, premium N x.1 * actual N x) ≤ 0.03809224445 * H N := by
  have eq : (∑ x ∈ pairs N 0, (V04.size N x.1 + V04.size N x.2 - 0.1165) * actual N x) -
      (∑ x ∈ pairs N 0, premium N x.1 * actual N x) =
      (2 * Sift.ordinary - 0.1165) * block N 0 + ∑ x ∈ pairs N 0, residual N x * actual N x := by
    rw [block, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    unfold residual g
    ring
  have hu : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  have hm : 0 ≤ partialMoment N := by
    refine sum_nonneg fun r hr ↦ ?_
    rw [← mul_one_div]
    exact mul_nonneg (le_max_left _ _) (Article169.BP05.pos hn hr)
  have hs : (∑ r ∈ J12a.band N 0, premium N r * S14.count N r) ≤
      12.902353 * H N * 1.006022 * partialMoment N + 0.0058 * (3 * Charge55.totalErr N) :=
    (premium_bound hn he).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by norm_num)) hm) le_rfl)
  have hm' : partialMoment N ≤ 0.000163224286 := moment hn
  rw [add_sub_assoc, eq, Sift.ordinary]
  linarith only [hs,integrated hn he,BN07.block_upper hn he,hu,Band55.small_error hn hb,
    P13.hpos (above hn),mul_le_mul_of_nonneg_left hm' (P13.hpos (above hn)).le]

theorem capped (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ positive N, boosted N p) + multi N ≤
      0.2772 * ((positive N).card : ℝ) + 0.03809224445 * H N := by
  have hs : positive N ⊆ V20.survivors N :=
    fun _ hp ↦ (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have ht : Article169.BQ19.repeated N ⊆ V20.survivors N :=
    fun _ hp ↦ (mem_inter.mp (mem_filter.mp hp).1).1
  have h := sum_le_sum (s := V20.survivors N) fun _ hp ↦ account hn hp
  simp only [sum_add_distrib] at h
  rw [← Article169.BQ19.on_pool hs (boosted N), ← Article169.BQ19.on_pool ht (boosted N), ← exchange_two,
    ← Article169.BQ19.on_pool hs (fun _ ↦ 0.2772), sum_const, nsmul_eq_mul, ← exchange_one,
    ← Article169.BP07.exchange] at h
  unfold Article169.BP07.price Article169.BQ19.repeated at h
  unfold multi
  linarith only [h, joint_bound hn he hb]

/-- Retain all three losses before passing to the unweighted count. -/
theorem with_credit (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.163317499719 * H N + BP19.tailLoss N + BP19.clippedLoss N 3 + BP19.clippedLoss N 4 <
      0.2772 * ((positive N).card : ℝ) := by
  linarith only [capped hn he hb, BQ19.positive_eq hn, BP09.clean hn, BQ15.bonus hn he hb,
    P13.hpos (above hn)]

theorem candidates (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.5891684694 * H N < ((BQ19.positive N).card : ℝ) := by
  linarith only [with_credit hn he hb, BP19.tailLoss_nonneg N, BP19.clippedLoss_nonneg N 3,
    BP19.clippedLoss_nonneg N 4, P13.hpos (above hn)]

/-- The analytic prefix hypothesis is discharged for all sufficiently large even inputs. -/
theorem eventual_candidates : ∀ᶠ N : ℕ in atTop, Even N →
    0.5891684694 * H N < ((BQ19.positive N).card : ℝ) ∧
    0.5891684694 * H N < ((BQ19.uptoFour N).card : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have h := candidates hn he hb
  exact ⟨h, h.trans_le (Nat.cast_le.mpr (card_le_card (BQ19.positive_subset N)))⟩

/-- The remaining obstruction is the upper bound on the two active ranks. -/
theorem target (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (ha : ((active N 3).card : ℝ) + ((active N 4).card : ℝ) ≤ 0.589165030142 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  linarith only [ha, candidates hn he hb, BQ19.support_card hn]

theorem eventual_target : ∀ᶠ N : ℕ in atTop, Even N →
    ((active N 3).card : ℝ) + ((active N 4).card : ℝ) ≤ 0.589165030142 * H N →
    (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he ha
  exact target hn he hb ha

#print axioms joint_bound
#print axioms candidates
#print axioms eventual_candidates
#print axioms eventual_target

end Article169.R64A05
