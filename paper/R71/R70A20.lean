import Coupled69
import Route57.G10

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.R70A20
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.R66A01.constant_lower from R66A01
open private Article169.BM17.in_early Article169.BM17.in_band from Route57.M17
attribute [local irreducible] Mertens52.eps
variable {N p q r : ℕ}

/-! A quadratic minorant of the logarithm in the first band. After division
by the variable sieve level the extra cost is linear in the three gaps
to the upper edge. Only their first logarithmic moment is needed. -/

private def remLog (x : ℝ) :=
  1.8231 * log x + 0.5 * x^2 - 2.711 * x + 2.2023501202211

private theorem slope {x : ℝ} (hx : 0 < x) :
    HasDerivAt remLog ((x-1.236)*(x-1.475)/x) x := by
  have h := ((((Real.hasDerivAt_log hx.ne').const_mul 1.8231).add
    (((hasDerivAt_id' x).pow 2).const_mul 0.5)).sub
      ((hasDerivAt_id' x).const_mul 2.711)).add_const 2.2023501202211
  convert h using 1
  · rfl
  norm_num
  field_simp
  ring

private theorem inc {a b : ℝ} (ha : 0 < a)
    (hs : ∀ x ∈ Set.Icc a b, 0 ≤ (x-1.236)*(x-1.475)) :
    MonotoneOn remLog (Set.Icc a b) := by
  have h (x : ℝ) (hx : x ∈ Set.Icc a b) := slope (ha.trans_le hx.1)
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx ↦ (h x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hk := interior_subset hx
  rw [(h x hk).deriv]
  exact div_nonneg (hs x hk) (ha.le.trans hk.1)

private theorem dec : AntitoneOn remLog (Set.Icc 1.236 1.475) := by
  have h (x : ℝ) (hx : x ∈ Set.Icc (1.236:ℝ) 1.475) :=
    slope (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1.236) hx.1)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x hx ↦ (h x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hk := interior_subset hx
  rw [(h x hk).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk.1) (sub_nonpos.mpr hk.2))
    (le_trans (by norm_num) hk.1)

private theorem left_value : 0 ≤ remLog 1.12448951 := by
  let x := (0.12448951:ℝ)/2.12448951
  have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 4
  rw [show (1+x)/(1-x) = 1.12448951 by norm_num [x]] at h
  norm_num [x,sum_range_succ] at h
  unfold remLog
  linarith only [h]

private theorem inner_value : 0 ≤ remLog 1.475 := by
  let x := (0.475:ℝ)/2.475
  have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 7
  rw [show (1+x)/(1-x) = 1.475 by norm_num [x]] at h
  norm_num [x,sum_range_succ] at h
  unfold remLog
  linarith only [h]

/-- The two possible minima are at the left edge and the interior tangency. -/
theorem quadratic {s : ℝ} (hl : 2.12448951 ≤ s) (hu : s ≤ 2.74383951) :
    (3.711 - 0.5*s)*s ≤ 1.8231 * (log (s-1) + 2.969310581) := by
  suffices h : 0 ≤ remLog (s-1) by
    unfold remLog at h
    linarith only [h]
  by_cases ha : s-1 ≤ 1.236
  · have hi := inc (by norm_num : (0:ℝ) < 1.12448951) (b := 1.236) fun x hx ↦
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.2)
        (sub_nonpos.mpr (hx.2.trans (by norm_num)))
    have hs : 1.12448951 ≤ s-1 := by linarith only [hl]
    exact left_value.trans (hi ⟨le_rfl,by norm_num⟩ ⟨hs,ha⟩ hs)
  by_cases hb : s-1 ≤ 1.475
  · exact inner_value.trans (dec ⟨le_of_not_ge ha,hb⟩ ⟨by norm_num,le_rfl⟩ hb)
  have hi := inc (by norm_num : (0:ℝ) < 1.475) (b := 1.74383951) fun x hx ↦
    mul_nonneg (sub_nonneg.mpr (le_trans (by norm_num) hx.1)) (sub_nonneg.mpr hx.1)
  have hs : 1.475 ≤ s-1 := le_of_not_ge hb
  exact inner_value.trans (hi ⟨le_rfl,by norm_num⟩ ⟨hs,by linarith only [hu]⟩ hs)

/-- Keep the term linear in the level instead of discarding the chord gap. -/
theorem dual {s : ℝ} (hl : 2.12448951 ≤ s) (hu : s ≤ 2.74383951) :
    5.17538783584 - 0.97694716143 * (s-2.12448951) + 25000 * Mertens52.eps ≤
      buchstabf cBuchstab s + 2.969310581 * (buchstabF cBuchstab s + 25000 * Mertens52.eps) := by
  have hs : 0 < s := by linarith only [hl]
  have hp : 0 ≤ 25000 * Mertens52.eps := by rw [S12.preGen_error]; positivity
  have hc := mul_le_mul_of_nonneg_left (quadratic hl hu) cBuchstab_pos.le
  have hk := mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower
    (show 0 ≤ (3.711 - 0.5*s)*s from mul_nonneg (by linarith only [hu]) hs.le)
  have h : 5.17538783584 - 0.97694716143 * (s-2.12448951) ≤
      cBuchstab * log (s-1) / s + 2.969310581 * (cBuchstab / s) := by
    rw [← mul_div_assoc, ← add_div, le_div_iff₀ hs]
    linarith only [hc,hk,hs,mul_nonneg (sub_nonneg.mpr hl) hs.le]
  rw [buchstabf_eq_on_2_4 _ (by linarith only [hl]) (by linarith only [hu]),
    buchstabF_on_zero_three _ hs (by linarith only [hu])]
  linarith only [h,hp]


private def gap (N p : ℕ) := 0.105 - V04.size N p

private theorem gap_nonneg (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0) :
    0 ≤ gap N p := sub_nonneg.mpr (Article169.BM17.in_band hn hp).2

private theorem wt_nonneg (hp : p ∈ J12a.band N 0) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr
    (by exact_mod_cast (BD05.early_prime N _ (Article169.BM17.in_early hp)).one_le))

open private Article169.BG10.inside from Route57.G10 in
/-- Restore omitted primes before taking the lower logarithmic moment. -/
theorem gap_sum (hn : threshold ≤ N) :
    (∑ p ∈ J12a.band N 0, (0.105 - V04.size N p) * Z13.a p) ≤ 0.001738829137 := by
  let S := primes (Cut.z N (0.105:ℝ)) \ primes (Cut.z N (100/1149:ℝ))
  have ha : (0.01:ℝ) ≤ 100/1149 := by norm_num
  have hab : (100/1149:ℝ) ≤ 0.105 := by norm_num
  have sub : J12a.band N 0 ⊆ S := by
    have h := BL09.band_subset hn (by decide : 0 < 16)
    rw [show Range52.edge 0 = 100/1149 by norm_num [Range52.edge,Tables.edges,List.getD],
      show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]] at h
    exact h
  have hu : (∑ p ∈ S, 1/((p:ℝ)-1)) ≤ 0.187682164 + 3/10^12 := by
    have h := BD11.band_lower hn (by decide : 0 < 16)
    rw [show Range52.edge 0 = 100/1149 by norm_num [Range52.edge,Tables.edges,List.getD],
      show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]] at h
    have k' : (∑ p ∈ J12a.band N 0, 1/((p:ℝ)-1)) ≤ 0.187682164 := by
      refine le_trans (BL09.band_numeric hn (by decide : 0 < 16)) ?_
      norm_num [BL09.width,List.getD]
    exact (BL09.interval_sharp hn ha hab).trans (by linarith only [h,k'])
  have hl : 0.105 - 100/1149 - 1/10^12 ≤ ∑ p ∈ S, V04.size N p / ((p:ℝ)-1) :=
    BG10.moment_lower hn ha hab
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) ?_
  · intro p hp _
    obtain ⟨h₀,h₁⟩ := Article169.BG10.inside (a := 100/1149) (b := 0.105) (q := p) hn hp
    exact mul_nonneg (sub_nonneg.mpr h₁) (div_nonneg zero_le_one h₀)
  · simp only [sub_mul,sum_sub_distrib,← mul_sum]
    simp only [Z13.a, mul_one_div]
    linarith only [hu,hl]

private def cost (N : ℕ) (z : BG17.Triple) :=
  11.2251228848307 * (gap N z.1 + gap N z.2.1 + gap N z.2.2) *
    Z13.a z.1 * Z13.a z.2.1 * Z13.a z.2.2

private theorem integrated (hn : threshold ≤ N) :
    (∑ z ∈ J12a.band N 0 ×ˢ J12a.band N 0 ×ˢ J12a.band N 0, cost N z) ≤
      6 * 0.000343766871536 := by
  let S := J12a.band N 0
  have eqn (p q r : ℕ) : cost N (p,q,r) =
      11.2251228848307 * ((gap N p * Z13.a p) * Z13.a q * Z13.a r) +
      11.2251228848307 * (Z13.a p * (gap N q * Z13.a q) * Z13.a r) +
      11.2251228848307 * (Z13.a p * Z13.a q * (gap N r * Z13.a r)) := by
    unfold cost
    ring
  have hu : (∑ p ∈ S, Z13.a p) ≤ 0.187682164 := by
    refine le_trans (BL09.band_numeric hn (by decide : 0 < 16)) ?_
    norm_num [BL09.width,List.getD]
  refine le_trans (b := 3 * 11.2251228848307 * (∑ p ∈ S, gap N p * Z13.a p) *
    (∑ p ∈ S, Z13.a p)^2) ?_ ?_
  · change (∑ z ∈ S ×ˢ S ×ˢ S, cost N z) ≤ _
    simp only [sum_product, eqn, sum_add_distrib, ← mul_sum, ← sum_mul]
    exact le_of_eq (by ring)
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left (gap_sum hn)
      (by norm_num : (0:ℝ) ≤ 3 * 11.2251228848307))
      (pow_le_pow_left₀ (sum_nonneg fun _ hp ↦ wt_nonneg hp) hu 2) (sq_nonneg _)
      (by norm_num)).trans (by norm_num)

open private Article169.Dual69.early from Dual69

private theorem factors (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    5.17538783584 - (Kernel53.factor false N ordinary (BE07.radius N {p,q,r}) +
      2.969310581 * Kernel53.factor true N ordinary (BE07.radius N {p,q,r})) ≤
      11.2251228848307 * (gap N p + gap N q + gap N r) := by
  have ht : ({p,q,r} : Finset ℕ) ∈ Triple67.window N := by
    refine mem_powersetCard.mpr ⟨?_,by simp [hpq,hpr,hqr]⟩
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hlN := log_pos hN
  have pos {x : ℕ} (hx : x ∈ J12a.band N 0) : (0:ℝ) < x := by
    exact_mod_cast (BD05.early_prime N _ (Article169.BM17.in_early hx)).pos
  let D := Kernel53.level N ordinary (BE07.radius N {p,q,r})
  have hd : 0 < D :=
    lt_of_lt_of_le (rpow_pos_of_pos h0 ordinary) (le_max_left _ _)
  have hm : (modulus {p,q,r} : ℝ) = (p:ℝ) * (q * (r:ℝ)) := by
    rw [modulus,prod_insert (by simp [hpq,hpr] : p ∉ ({q,r} : Finset ℕ)),
      prod_pair hqr,Nat.cast_mul,Nat.cast_mul]
  have hb : (p:ℝ) * (q * (r:ℝ)) * D ≤ (N:ℝ)^((0.499899):ℝ) := by
    rw [← hm]
    exact BG17.support hn (Article169.Dual69.early ht)
  have h := log_le_log (mul_pos (mul_pos (pos hp) (mul_pos (pos hq) (pos hr))) hd) hb
  rw [log_mul (mul_pos (pos hp) (mul_pos (pos hq) (pos hr))).ne' hd.ne',
    log_mul (pos hp).ne' (mul_pos (pos hq) (pos hr)).ne',
    log_mul (pos hq).ne' (pos hr).ne',log_rpow h0] at h
  have hs : log D / log (Core53.z N ordinary) - 2.12448951 ≤
      11.49 * (gap N p + gap N q + gap N r) := by
    rw [Core53.z,log_rpow h0]
    unfold gap V04.size ordinary
    field_simp
    linarith only [h]
  obtain ⟨hl,hu⟩ := Dual69.range_level hn ht
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,ite_true]
  unfold D at hs
  linarith only [dual hl hu,hs]


/-- The sum of the linear deficits admits a nonnegative ordered majorant,
including repeated primes. The original upper integral is used only once. -/
theorem prices (hn : threshold ≤ N) (he : Even N) :
    5.17538783584 * (T09.X N * Q11.density (small N ordinary)) *
        Z10.layer (J12a.band N 0) 3 -
      ((∑ t ∈ Triple67.window N, Dual69.lowerPrice N t) +
        2.969310581 * ∑ t ∈ Triple67.window N, BG17.main N t) ≤
      0.000343766871536 * (T09.X N * Q11.density (small N ordinary)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hx : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  let m (t : Finset ℕ) := 5.17538783584 * X * (1/(modulus t).totient : ℝ) -
    (Dual69.lowerPrice N t + 2.969310581 * BG17.main N t)
  have ho : 6 * (∑ t ∈ Triple67.window N, m t) ≤
      ∑ z ∈ J12a.band N 0 ×ˢ J12a.band N 0 ×ˢ J12a.band N 0, X * cost N z := by
    apply BG17.ordered
    · rintro ⟨p,q,r⟩ hz
      simp only [mem_product] at hz
      obtain ⟨hp,hq,hr⟩ := hz
      exact mul_nonneg hx (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (add_nonneg (add_nonneg (gap_nonneg hn hp) (gap_nonneg hn hq)) (gap_nonneg hn hr)))
        (wt_nonneg hp)) (wt_nonneg hq)) (wt_nonneg hr))
    · intro p hp q hq r hr hpq hpr hqr
      have pr : ∀ x ∈ ({p,q,r} : Finset ℕ), x.Prime := by
        intro x h
        apply BD05.early_prime N
        apply Article169.BM17.in_early
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl <;> assumption
      have hv : (1:ℝ) / (modulus {p,q,r}).totient = Z13.a p * (Z13.a q * Z13.a r) := by
        rw [← Z13.rho_eq pr,Y05.rho,prod_insert (by simp [hpq,hpr] : p ∉ ({q,r} : Finset ℕ)),
          prod_pair hqr]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (factors hn hp hq hr hpq hpr hqr) hx)
        (mul_nonneg (wt_nonneg hp) (mul_nonneg (wt_nonneg hq) (wt_nonneg hr)))
      refine le_trans ?_ (h.trans_eq (by unfold cost; ring))
      rw [← hv]
      unfold m X Dual69.lowerPrice BG17.main Ideal53.price
      exact le_of_eq (by ring)
  unfold m at ho
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at ho
  unfold Z10.layer Triple67.window
  unfold Triple67.window X at ho
  have hi := mul_le_mul_of_nonneg_left (integrated hn) hx
  unfold X at hi
  linarith only [ho,hi]

theorem normalized (hn : threshold ≤ N) (he : Even N) :
    0.000581278780757 * (T09.X N * Q11.density (small N ordinary)) ≤
      ∑ t ∈ Triple67.window N, Dual69.lowerPrice N t := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_left (Triple67.reciprocal hn) hx
  have hp := prices hn he
  unfold Triple67.window at hp ⊢
  linarith only [h,hp,R66A10.main000 hn he,hx]

theorem main_with_log (hn : threshold ≤ N) (he : Even N) :
    0.00749985584313 * (H N + 0.99999999999 * (H N / log N)) ≤
      ∑ t ∈ Triple67.window N, Dual69.lowerPrice N t := by
  have hp := P13.hpos (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  linarith only [normalized hn he,R66A01.base_lower hn he,hp,div_pos hp hl]

theorem main (hn : threshold ≤ N) (he : Even N) :
    0.00749985584313 * H N ≤ ∑ t ∈ Triple67.window N, Dual69.lowerPrice N t := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  linarith only [main_with_log hn he,div_pos (P13.hpos (above hn)) hl]

open private Article169.BG17.fits from Route57.G17

/-- The discrepancy is charged once, at the original variable radius. -/
theorem triples_with_log (hn : threshold ≤ N) (he : Even N) :
    0.00749985584313 * (H N + 0.99999999999 * (H N / log N)) - 3 * totalErr N ≤
      Base58.triples N := by
  have herr : (∑ t ∈ Triple67.window N, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_
      (fun _ ht ↦ BG17.support hn (Article169.Dual69.early ht))
      false (by norm_num) (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    intro t ht
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (Article169.Dual69.early ht)
    exact ⟨l,hl⟩
  rw [Base58.triples,BM17.anchor_eq]
  refine le_trans (sub_le_sub (main_with_log hn he) herr) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.00749985584313 * H N - 3 * totalErr N ≤ Base58.triples N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  linarith only [triples_with_log hn he,div_pos (P13.hpos (above hn)) hl]

open Finish67 Base59 Filter

theorem short_lower (hn : threshold ≤ N) (he : Even N) :
    0.608524149417787 * H N - 196.8 * totalErr N - charge N <
      ((Band59.short N).card:ℝ) := by
  linarith only [Coupled69.short_raw hn he,triples hn he,P13.hpos (above hn)]

/-- Quantify the remaining pointwise loss for the printed count. The
charge and distribution error both stay explicit. -/
theorem residual (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.608520710159787 * H N + 0.004499913505833 * (H N / log N) -
        (charge N + 196.8 * totalErr N)) < (D b170 N:ℝ) := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  refine lt_of_lt_of_le ?_
    (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])))
  linarith only [Coupled69.short_raw hn he,triples_with_log hn he,div_pos (P13.hpos (above hn)) hl]

/-- Unconditional asymptotic count with the same charge as in the coupled bound. -/
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.608524149417786 * H N + (∑ p ∈ Base57.clean N, Recovery67.extra N p) <
      ((BQ19.positive N).card:ℝ) ∧
    0.608524149417786 * H N < ((BQ19.positive N).card:ℝ) ∧
    0.608524149417786 * H N - charge N < ((Band59.short N).card:ℝ) ∧
    ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have h : 0.608524149417786 * H N + (∑ p ∈ Base57.clean N, Recovery67.extra N p) <
      ((BQ19.positive N).card:ℝ) := by
    linarith only [Coupled69.positive hn he,triples hn he,Band55.small_error hn hb,P13.hpos (above hn)]
  refine ⟨h,lt_of_le_of_lt (le_add_of_nonneg_right
    (sum_nonneg fun _ hp ↦ Recovery67.nonnegative hn hp)) h,?_,
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))⟩
  linarith only [short_lower hn he,Band55.small_error hn hb,P13.hpos (above hn)]

end Article169.R70A20

#print axioms Article169.R70A20.quadratic
#print axioms Article169.R70A20.dual
#print axioms Article169.R70A20.gap_sum
#print axioms Article169.R70A20.prices
#print axioms Article169.R70A20.normalized
#print axioms Article169.R70A20.main
#print axioms Article169.R70A20.triples_with_log
#print axioms Article169.R70A20.triples
#print axioms Article169.R70A20.short_lower
#print axioms Article169.R70A20.residual
#print axioms Article169.R70A20.eventual
