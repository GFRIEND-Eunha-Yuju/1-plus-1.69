import Route59.Base59

/-! Integrate the ordered payment at both extremal anchor exponents.
On the reciprocal branch take the tangent after multiplication by the payment. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.BP15
open Finset Real Sift GoldbachBelowTwo.Sieve Filter
open private Article169.BE15.J Article169.BE15.panel Article169.BE15.integral_cap
  Article169.BE15.point Article169.BE15.area from Route56.E15
open private Article169.BM15.chord from Route57.M15
open private Article169.BN15.param Article169.BN15.local_pos
  Article169.BN15.lower_moment Article169.BN15.moment Article169.BN15.edge from Route58.N15
attribute [local irreducible] Mertens52.eps

variable {N i j q r : ℕ}

/-- A decreasing upper correction complementary to BD10.gamma_correction. -/
theorem gamma_ceiling (m : ℕ) :
    eulerMascheroniConstant ≤ eulerMascheroniSeq m + 1/(2*(m:ℝ)+1) := by
  let g (n : ℕ) := eulerMascheroniSeq n + 1/(2*(n:ℝ)+1)
  have hg : Antitone g := by
    refine antitone_nat_of_succ_le fun n => ?_
    let x : ℝ := 1/(2*n+3)
    have hx : x < 1 := by
      unfold x
      rw [div_lt_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hl := sum_range_le_log_div (show 0 ≤ x by unfold x; positivity) hx 1
    rw [show (1+x)/(1-x) = ((n:ℝ)+1+1)/(n+1) by
          rw [div_eq_div_iff (by linarith) (by positivity)]
          unfold x
          field_simp
          ring, log_div (by positivity) (by positivity)] at hl
    norm_num [x] at hl
    have hd : 1/((n:ℝ)+1) + 1/(2*(n+1)+1) ≤ 1/(2*n+1) + 2/(2*n+3) := by
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    unfold g eulerMascheroniSeq
    rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
    simp only [one_div] at hd ⊢
    rw [div_eq_mul_inv] at hd
    linarith only [hd,hl]
  refine le_of_tendsto tendsto_eulerMascheroniSeq (eventually_atTop.2 ⟨m,fun n hn => ?_⟩)
  exact (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/(2*n+1))).trans (hg hn)

theorem constant_upper : cBuchstab ≤ 3.5621452 := by
  have hh : harmonic 2047 ≤ (820159050/100000000 : ℚ) := by decide +kernel
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  rw [Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat] at hh'
  have h := gamma_ceiling 2047
  rw [eulerMascheroniSeq,show (↑(2047:ℕ):ℝ)+1 = 2^11 by norm_num,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have hu : eulerMascheroniConstant ≤ 0.57721574 := by linarith only [h,hh',log_two_gt_d9]
  have he := (exp_le_exp.mpr hu).trans
    (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 12))
  unfold cBuchstab
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  norm_num [sum_range_succ,Nat.factorial]

private def edge (i : ℕ) := Tables.edges.getD i 0
private def spanQ (i : ℕ) := edge (i+1) - edge i
private def level (j : ℕ) := 0.499899 - edge j
private def arg (j i : ℕ) := (level j - edge i)*11.49
private def knot (j i : ℕ) : ℕ :=
  (if j = 0 then [39,28,19,10,5,0] else [28,17,9]).getD i 0
private def height (j i : ℕ) : ℚ :=
  (((if j = 0 then [55284767,42431579,31104327,17498074,9696429,11601]
    else [42431579,28135644,15201120] : List ℕ).getD i 0 : ℕ) : ℚ) / 10^8
private def mid (j i : ℕ) := (Article169.BE15.point (knot j i) + (arg j i - 1))/2
private def extra (j i : ℕ) := Article169.BE15.area (knot j i) +
  (arg j i - 1 - Article169.BE15.point (knot j i)) * (height j i / mid j i)
private def cap (j i : ℕ) := 3.5621452 / arg j i *
  (1 + if 3 < arg j i then extra j i else 0)
private def poly (x : ℚ) := ∑ k ∈ range 10, x^k / (k.factorial : ℚ)

private theorem vertices : ∀ j ∈ range 2, ∀ i ∈ range 17,
    1 ≤ arg j i ∧ arg j i ≤ 5 ∧ (3 < arg j i →
    knot j i ≤ 93 ∧ 2 ≤ Article169.BE15.point (knot j i) ∧ Article169.BE15.point (knot j i) ≤ arg j i - 1 ∧
    0 ≤ height j i ∧ height j i * (mid j i - 1) ≤ mid j i ∧
    mid j i - 1 ≤ poly (height j i) ∧ 0 ≤ extra j i) := by
  decide +kernel


private theorem vertex (hj : j < 2) (hi : i < 17) :
    buchstabF cBuchstab (arg j i) ≤ (cap j i : ℝ) := by
  obtain ⟨ha,hb,hc⟩ := vertices j (mem_range.mpr hj) i (mem_range.mpr hi)
  have ha' : (1:ℝ) ≤ arg j i := by exact_mod_cast ha
  have hp := zero_lt_one.trans_le ha'
  unfold cap
  split
  · rename_i h3
    obtain ⟨hk,hl,hr,hy,hv,hu,he⟩ := hc h3
    have hl' : (2:ℝ) ≤ Article169.BE15.point (knot j i) := by exact_mod_cast hl
    have hr' := (Rat.cast_le (K := ℝ)).mpr hr
    have hy' : (0:ℝ) ≤ height j i := by exact_mod_cast hy
    have hv' := (Rat.cast_le (K := ℝ)).mpr hv
    have hu' := (Rat.cast_le (K := ℝ)).mpr hu
    have he' : (0:ℝ) ≤ extra j i := by exact_mod_cast he
    unfold mid at hv' hu'
    unfold poly at hu'
    push_cast at hr' hv' hu'
    have ht := (log_le_iff_le_exp (by linarith only [hl',hr'] :
      (0:ℝ) < ((Article169.BE15.point (knot j i):ℝ) + ((arg j i:ℝ)-1))/2-1)).mpr
      (hu'.trans (sum_le_exp_of_nonneg hy' 10))
    have hJ : Article169.BE15.J ((arg j i:ℝ)-1) ≤ (extra j i : ℝ) := by
      unfold extra mid
      push_cast
      exact (Article169.BE15.panel hl' hr' ht hv').trans
        (add_le_add (Article169.BE15.integral_cap _ hk) le_rfl)
    rw [buchstabF_eq_on_3_5 _ (by exact_mod_cast h3.le) (by exact_mod_cast hb)]
    push_cast
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ)
      (div_nonneg cBuchstab_pos.le hp.le)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right constant_upper hp.le)
        (by positivity))
  · rename_i h
    rw [buchstabF_on_zero_three _ hp (by exact_mod_cast le_of_not_gt h),add_zero,mul_one]
    push_cast
    exact div_le_div_of_nonneg_right constant_upper hp.le

private def center (i : ℕ) := spanQ i / BL09.width i
private def slope (j i : ℕ) := (cap j (i+1) - cap j i)/spanQ i
private def offset (j i : ℕ) := cap j i - slope j i * edge i
private def K : ℚ := 3.5621452*100/1149
private def decay (j i : ℕ) :=
  if arg j i ≤ 3 then K * (level j - 0.2945)/(level j - center i)^2
  else offset j i + slope j i*(2*center i - 0.2945)
private def intercept (j i : ℕ) :=
  if arg j i ≤ 3 then K + decay j i*(2*center i - level j)
  else 0.2945 * offset j i + slope j i * center i ^ 2
private def budget (j i : ℕ) :=
  (intercept j i + 1/10^10)*BL09.width i - decay j i*(spanQ i - 1/10^10)
private def row (j : ℕ) := ∑ i ∈ range 16, budget j i

private theorem lines : ∀ j ∈ range 2, ∀ i ∈ range 16,
    0 ≤ decay j i ∧ 0 ≤ intercept j i ∧ 0 ≤ slope j i ∧
    (arg j i ≤ 3 →
      intercept j i * level j - 0.2945*K = decay j i * center i ^ 2) ∧
    (3 < arg j i → 2 ≤ arg j (i+1) ∧
      cap j i ≤ offset j i + slope j i * edge i ∧
      cap j (i+1) ≤ offset j i + slope j i * edge (i+1)) := by
  decide +kernel

private theorem numeric :
    row 0 ≤ 0.183913230 ∧ row 1 ≤ 0.195726883 := by
  decide +kernel


private def F (a x : ℝ) := buchstabF cBuchstab ((a-x)*11.49)

set_option maxHeartbeats 1200000
private theorem tangent (hj : j < 2) (hi : i < 16) {x : ℝ}
    (hx : (edge i:ℝ) ≤ x) (hz : x ≤ edge (i+1)) (hy : x ≤ 0.2945) :
    (0.2945-x)*F (level j) x ≤ (intercept j i:ℝ) - (decay j i:ℝ)*x := by
  obtain ⟨hd,_,hs,he,hc⟩ := lines j (mem_range.mpr hj) i (mem_range.mpr hi)
  have hd' : (0:ℝ) ≤ decay j i := by exact_mod_cast hd
  have hs' : (0:ℝ) ≤ slope j i := by exact_mod_cast hs
  have hl : (arg j (i+1):ℝ) ≤ ((level j:ℝ)-x)*11.49 := by
    unfold arg
    push_cast
    linarith only [hz]
  have hr : ((level j:ℝ)-x)*11.49 ≤ (arg j i:ℝ) := by
    unfold arg
    push_cast
    linarith only [hx]
  have hp : 0 < ((level j:ℝ)-x)*11.49 := by
    have h : (1:ℝ) ≤ arg j (i+1) := by
      exact_mod_cast (vertices j (mem_range.mpr hj) (i+1) (mem_range.mpr (by omega))).1
    linarith only [hl,h]
  unfold F
  by_cases ht : arg j i ≤ 3
  · have he' := congrArg (fun z : ℚ => (z:ℝ)) (he ht)
    have hI : intercept j i = K + decay j i * (2 * center i - level j) := ite_eq_left ht
    rw [hI] at he' ⊢
    unfold K at he' ⊢
    push_cast at he' ⊢
    rw [buchstabF_on_zero_three _ hp (hr.trans (by exact_mod_cast ht))]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right constant_upper hp.le)
      (sub_nonneg.mpr hy)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [he',mul_nonneg hd' (sq_nonneg (x - (center i:ℝ)))]
  · obtain ⟨ha,hb,hc'⟩ := hc (lt_of_not_ge ht)
    have ha' : (2:ℝ) ≤ arg j (i+1) := by exact_mod_cast ha
    have hb' := (Rat.cast_le (K := ℝ)).mpr hb
    have hc'' := (Rat.cast_le (K := ℝ)).mpr hc'
    push_cast at hb' hc''
    have hm : buchstabF cBuchstab (((level j:ℝ)-x)*11.49) ≤
        (offset j i:ℝ) + (slope j i:ℝ)*x := by
      have h := Article169.BM15.chord (u := (slope j i:ℝ)*100/1149)
        (v := (offset j i:ℝ) + (slope j i:ℝ)*level j)
        (by positivity) (by linarith only [ha']) (.inl ha') hl hr
        ((vertex (i := i+1) hj (by omega)).trans (by unfold arg; push_cast; linarith only [hc'']))
        ((vertex (i := i) hj (by omega)).trans (by unfold arg; push_cast; linarith only [hb']))
      linarith only [h]
    refine (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hy)).trans ?_
    rw [intercept,ite_eq_right ht,decay,ite_eq_right ht]
    push_cast
    linarith only [mul_nonneg hs' (sq_nonneg (x-(center i:ℝ)))]

private theorem location (hn : threshold ≤ N) (hi : i < 16) (hq : q ∈ J12a.band N i) :
    (edge i:ℝ) ≤ V04.size N q ∧ V04.size N q ≤ edge (i+1) := by
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := (Prime55.facts hn (mem_filter.mp hq).1).1
  obtain ⟨hu,ho⟩ := mem_sdiff.mp (BL09.band_subset hn hi hq)
  have hlo : Cut.z N (Range52.edge i) ≤ q := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hp⟩)
  unfold V04.size
  rw [le_div_iff₀ (log_pos hn'),div_le_iff₀ (log_pos hn'),
    ← log_rpow (zero_lt_one.trans hn'),← log_rpow (zero_lt_one.trans hn')]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hlo),
    log_le_log (by exact_mod_cast hp.pos) (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hu).1)).le⟩

private def price (N j q : ℕ) :=
  Base57.pay N q * ((F (level j) (V04.size N q) + 1/10^10) / ((q:ℝ)-1))

attribute [local irreducible] intercept decay F cap slope offset
private theorem column (hn : threshold ≤ N) (hj : j < 2) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, price N j q) ≤ (budget j i:ℝ) := by
  obtain ⟨hd,ha,_⟩ := lines j (mem_range.mpr hj) i (mem_range.mpr hi)
  have ha' : (0:ℝ) ≤ intercept j i := by exact_mod_cast ha
  have hd' : (0:ℝ) ≤ decay j i := by exact_mod_cast hd
  refine le_trans (b := ∑ q ∈ J12a.band N i, (((intercept j i:ℝ)+1/10^10)*Z13.a q -
    (decay j i:ℝ)*(V04.size N q/((q:ℝ)-1)))) (sum_le_sum fun q hq => ?_) ?_
  · obtain ⟨hx,hz⟩ := location hn hi hq
    have hm := (mem_filter.mp hq).1
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (Prime55.facts hn hm).1.one_le
    have ⟨hl,hu⟩ := I17.late_range hn (mem_filter.mp hm).1
    have hy : V04.size N q < 0.2945 := hu
    have hv : 100/1149 ≤ V04.size N q := hl
    rw [price,BG01.pay_eq hn hm,Base57.y,Z13.a,← mul_div_assoc,mul_one_div,
      ← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [tangent hj hi hx hz hy.le,hv])
      (sub_nonneg.mpr hq1)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,budget]
  push_cast
  have hl : (spanQ i:ℝ) - 1/10^10 ≤ ∑ q ∈ J12a.band N i, V04.size N q / ((q:ℝ)-1) := by
    rw [spanQ,Rat.cast_sub]
    exact BG03.lower hn hi
  unfold Z13.a
  exact sub_le_sub (mul_le_mul_of_nonneg_left (BL09.band_numeric hn hi) (add_nonneg ha' (by norm_num)))
    (mul_le_mul_of_nonneg_left hl hd')


/-- Interpolate in the anchor exponent with the partner held fixed. -/
theorem secant {s t u : ℝ} (hs : 1 ≤ s) (hst : s < t) (hw : t-s ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    buchstabF cBuchstab (s + u*(t-s)) ≤
      u * buchstabF cBuchstab t + (1-u)*buchstabF cBuchstab s := by
  have hp := zero_lt_one.trans_le hs
  have hF := buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr hp)
    (Set.mem_Ioi.mpr (hp.trans hst)) hst.le
  let k := (buchstabF cBuchstab s - buchstabF cBuchstab t)/(t-s)
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hst.le)
  have he : k*(t-s) = buchstabF cBuchstab s - buchstabF cBuchstab t :=
    div_mul_cancel₀ _ (sub_pos.mpr hst).ne'
  have h := Article169.BM15.chord (v := buchstabF cBuchstab s + k*s) hk hp
    (show 2 ≤ s ∨ t ≤ 3 by by_cases h : 2 ≤ s <;> [exact .inl h; exact .inr (by linarith)])
    (show s ≤ s + u*(t-s) from le_add_of_nonneg_right
      (mul_nonneg hu (sub_nonneg.mpr hst.le)))
    (show s + u*(t-s) ≤ t by linarith only [mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr hst.le)])
    (by linarith) (by linarith only [he])
  linarith only [h,congrArg (fun z : ℝ => u*z) he]

private def mix (N r : ℕ) := BN15.gap N r / (0.105 - 100/1149)
private theorem weights (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0) :
    0 ≤ mix N r ∧ mix N r ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := location hn (by decide : 0 < 16) hr
  norm_num [edge,Tables.edges,List.getD] at h₁ h₂
  unfold mix BN15.gap
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.105-100/1149)]
  exact ⟨div_nonneg (by linarith only [h₂]) (by norm_num),by linarith only [h₁]⟩


private theorem factor (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0)
    (hq : q ∈ J12a.band N i) :
    BN15.actual N r q ≤ mix N r * (F (level 0) (V04.size N q) + 1/10^10) +
      (1 - mix N r) * (F (level 1) (V04.size N q) + 1/10^10) := by
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hn'
  have hr' : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos
  have hu : V04.size N q < 0.2945 :=
    (I17.late_range hn (mem_filter.mp (mem_filter.mp hq).1).1).2
  have hw : V04.size N r ≤ 0.105 := by
    have h := (location hn (by decide : 0 < 16) hr).2
    norm_num [edge,Tables.edges,List.getD] at h
    linarith only [h]
  let a := 0.499899 - (V04.size N r + V04.size N q)
  have ha : ordinary ≤ a := by unfold a ordinary; linarith only [hu,hw]
  have hpow : (N:ℝ)^a = (N:ℝ)^(0.499899:ℝ) / ((r:ℝ)*q) := by
    unfold a V04.size
    rw [rpow_sub hp,rpow_add hp,rpow_def_of_pos hp (log r/log N),
      rpow_def_of_pos hp (log q/log N),mul_div_cancel₀ _ (log_pos hn').ne',
      mul_div_cancel₀ _ (log_pos hn').ne',exp_log hr',exp_log hq']
  rw [BN15.actual,← hpow,Article169.BN15.param hn ha]
  have herr : 25000*Mertens52.eps ≤ 1/10^10 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995))
  let s := ((level 1:ℝ)-V04.size N q)*11.49
  let t := ((level 0:ℝ)-V04.size N q)*11.49
  have hs : 1 ≤ s := by
    norm_num [s,level,edge,Tables.edges,List.getD]
    linarith only [hu]
  have hd : t-s = 0.20645 := by
    norm_num [s,t,level,edge,Tables.edges,List.getD]
    ring
  have hid : a*11.49 = s + mix N r*(t-s) := by
    rw [hd]
    norm_num [s,level,edge,Tables.edges,List.getD,mix,BN15.gap,a]
    ring
  obtain ⟨h₀,h₁⟩ := weights hn hr
  have h := secant hs (show s < t by linarith only [hd]) (by linarith only [hd]) h₀ h₁
  rw [hid]
  unfold F
  dsimp only [t,s] at h ⊢
  linarith only [h,herr]


set_option maxHeartbeats 3500000

private theorem rectangle (hn : threshold ≤ N) (hi : i < 16) :
    (∑ z ∈ Anchor57.pairs N i, BN15.term N z) ≤
    ∑ r ∈ J12a.band N 0, Z13.a r * (mix N r * (budget 0 i:ℝ) +
      (1 - mix N r)*(budget 1 i:ℝ)) := by
  have full : (∑ z ∈ Anchor57.pairs N i, BN15.term N z) ≤
      ∑ z ∈ J12a.band N 0 ×ˢ J12a.band N i, BN15.term N z := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z hz _ => ?_
    obtain ⟨hr,hq⟩ := mem_product.mp hz
    have hq1 : (1:ℝ) ≤ z.2 := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.one_le
    exact mul_nonneg (Article169.BN15.local_pos hn hr) (mul_nonneg (BG01.pay_nonneg _ _)
      (div_nonneg (BN15.factor hn hi hr hq).1 (sub_nonneg.mpr hq1)))
  rw [sum_product] at full
  refine full.trans (sum_le_sum fun r hr => ?_)
  obtain ⟨h₀,h₁⟩ := weights hn hr
  have ha := Article169.BN15.local_pos hn hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (column hn (by decide : 0 < 2) hi) h₀)
    (mul_le_mul_of_nonneg_left (column hn (by decide : 1 < 2) hi) (sub_nonneg.mpr h₁))) ha)
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ ha
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.one_le
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (factor hn hr hq)
    (sub_nonneg.mpr hq1)) (BG01.pay_nonneg N q)).trans_eq ?_
  unfold price
  ring

theorem integrated (hn : threshold ≤ N) :
    (∑ i ∈ range 16, ∑ z ∈ Anchor57.pairs N i, BN15.term N z) ≤ 0.0355911818 := by
  have h := sum_le_sum (s := range 16) fun _ hi => rectangle hn (mem_range.mp hi)
  conv_rhs at h => rw [sum_comm]
  have hu := (Rat.cast_le (K := ℝ)).mpr numeric.1
  have hv := (Rat.cast_le (K := ℝ)).mpr numeric.2
  unfold row at hu hv
  push_cast at hu hv
  refine h.trans (le_trans (b := ∑ r ∈ J12a.band N 0,
    (0.195726883*Z13.a r - ((0.195726883-0.183913230)/(0.105-100/1149)) *
      (BN15.gap N r * Z13.a r))) (sum_le_sum fun r hr => ?_) ?_)
  · rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
    obtain ⟨h₀,h₁⟩ := weights hn hr
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu h₀)
      (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₁)))
      (Article169.BN15.local_pos hn hr)).trans_eq ?_
    unfold mix
    ring
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  have hm := Article169.BN15.lower_moment hn (by decide : 0 < 16) (by norm_num : (0:ℚ) ≤ 0.105)
  have hw := BL09.band_numeric hn (by decide : 0 < 16)
  norm_num [Article169.BN15.moment,Article169.BN15.edge,Tables.edges,List.getD,BL09.width,Z13.a] at hm hw
  unfold BN15.gap Z13.a
  norm_num
  linarith only [hm,hw]


/-- The distribution error is unchanged from BN15. -/
theorem explicit_error (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, Anchor57.paid N i) ≤
      0.4592099913 * H N + 19.916928 * Charge55.totalErr N := by
  refine (sum_le_sum fun _ hi => BN15.paid_le hn he (mem_range.mp hi)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have hp := P13.hpos (above hn)
  refine add_le_add ?_ (le_of_eq (by norm_num; ring))
  exact (mul_le_mul_of_nonneg_left (integrated hn)
    (by positivity : 0 ≤ 12.902353 * H N)).trans (by linarith only [hp])

theorem bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ i ∈ range 16, Anchor57.paid N i) < 0.45920999131 * H N := by
  linarith only [explicit_error hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem first (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.17874417682 * H N < Anchor57.mass N := by
  rw [BM01.mass hn]
  linarith only [BN10.band0_lower hn he hb,bound hn he hb,P13.hpos (above hn)]

theorem bonus (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.19977318235 * H N < Base58.bonus N := by
  linarith only [first hn he hb,BN10.gain_sharp hn he hb]

theorem residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.15451049553 * H N <
      0.283 * (D b170 N:ℝ) + Single58.part N 3 + Single58.part N 4 := by
  have h := Single58.paid hn he hb
  rw [Single58.split hn] at h
  linarith only [h,bonus hn he hb,BN09.balance_sharp hn,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.15451049553 * H N <
      0.283 * (D b170 N:ℝ) + Single58.part N 3 + Single58.part N 4 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact residual hn he hb

end Article169.BP15
