import Region81
import A81N11

/-! Nonprincipal logarithmic derivatives on the mesh strip.
The disk used to estimate the derivative reaches height y^40 + 3/4.
We use Region81 at height y^40 + 1 throughout. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.B81N05
open Real Finset LeanLab.PNTPort.DirichletZF
open Complex (I)
open DirichletCharacter (LFunction)
open A80N05 (Pair low)
open Page81 (Candidate)
open A81N11 (width)
open A78N12 (node)
open private Article169.A81N11.width_small from A81N11

variable {N k : ℕ} {p : Pair} {s z : ℂ} {y : ℝ}

private lemma log_lower (hy : 10^38 ≤ y) : 38 ≤ log y := by
  have h := log_le_log (by norm_num) hy
  rw [log_pow, Nat.cast_ofNat] at h
  have h10 : 1 ≤ log 10 := (le_log_iff_exp_le (by norm_num)).mpr
    (by linarith only [exp_one_lt_d9])
  linarith only [h,h10]

private lemma scale_lower (hy : 10^38 ≤ y) : 1 ≤ 100 * log y := by
  linarith only [log_lower hy]

/-- Bound in the height variable used by the contour, allowing the largest
conductor that can occur at any sample of the same N. -/
theorem height_bound (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.99999 * log N ≤ y) :
    Region81.height N (y^40 + 1) ≤ 60 * log y := by
  have hl := log_lower hy
  have hy1 : 1 ≤ y := by linarith only [hy]
  have hy0 := zero_lt_one.trans_le hy1
  have hN : 0 < log N := by linarith only [K15.huge hn]
  have hq := zero_lt_one.trans_le (A81N05.cutoff_ge hn)
  have hll := log_le_log hN (show log N ≤ 2*y by linarith only [hny,hy0])
  rw [log_mul (by norm_num) hy0.ne'] at hll
  have hc : log (A81N05.cutoff N) ≤ 15 * log y := by
    unfold A81N05.cutoff
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [hll,hl,log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have ht : log (y^40 + 1 + 3) ≤ log (5*y^40) :=
    log_le_log (by positivity) (by linarith only [one_le_pow₀ hy1 (n:=40)])
  rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat] at ht
  apply max_le
  · rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
    linarith only [hc,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<18)]
  · rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) hq.ne']
    linarith only [hc,hl,ht,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]

/-- Six times the contour offset is still inside the Page strip. -/
theorem width_margin (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.99999 * log N ≤ y) :
    6 * width (100 * log y) ≤ Region81.width N (y^40 + 1) := by
  have h := height_bound hn hy hny
  have hr : 0 < Region81.height N (y^40 + 1) :=
    (Region81.positive hn).trans_le (le_max_left _ _)
  have hl : 0 < log y := by linarith only [log_lower hy]
  unfold width Region81.width
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h,hl]

private lemma log_B_bound (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.99999 * log N ≤ y) (hp : p ∈ low N N) [NeZero p.1]
    {t : ℝ} (ht : |t| ≤ y^40) :
    log (Bt p.1 t) ≤ 60 * log y := by
  have hc : (p.1:ℝ) ≤ A81N05.cutoff N := (mem_filter.mp hp).2
  have hv := Z_pos
  have hh := A81N05.Z_le
  have h1 : |t| + 3 ≤ y^40 + 1 + 3 := by linarith only [ht]
  refine le_trans (b := log (6 * A81N05.cutoff N * (y^40 + 1 + 3))) ?_
    ((le_max_right _ _).trans (height_bound hn hy hny))
  apply log_le_log (zero_lt_one.trans (one_lt_Bt _))
  unfold Bt
  calc
    _ ≤ 2 * A81N05.cutoff N * (y^40 + 1 + 3) * 3 := by
      have hq := A81N05.cutoff_ge hn
      gcongr
    _ = _ := by ring

#print axioms height_bound
#print axioms width_margin

/-- Zeros that are not Page candidates are separated from the whole
rectangle. For ordinates beyond T+1 use the imaginary part instead. -/
private lemma other_distance_aux {a : ℝ} (ha : a ≤ 1) (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.99999 * log N ≤ y) (hp : p ∈ low N N)
    (hs : 1 - 6 * width (100 * log y) + a ≤ s.re) (ht : |s.im| ≤ y^40)
    (hz : A81N05.Root p z) (hc : ¬ Candidate N p z) :
    a ≤ ‖s-z‖ := by
  by_cases ht' : |z.im| ≤ y^40 + 1
  · have h := le_of_not_gt (fun h => hc (Region81.strip hn hp hz ht' h))
    refine le_trans ?_ (Complex.re_le_norm (s-z))
    rw [Complex.sub_re]
    linarith only [hs,h,width_margin hn hy hny]
  · refine le_trans ?_ (Complex.abs_im_le_norm (s-z))
    rw [Complex.sub_im,abs_sub_comm]
    linarith only [ht,ht',abs_sub_abs_le_abs_sub z.im s.im,ha]

theorem other_distance (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.99999 * log N ≤ y) (hp : p ∈ low N N)
    (hs : 1 - width (100 * log y) ≤ s.re) (ht : |s.im| ≤ y^40)
    (hz : A81N05.Root p z) (hc : ¬ Candidate N p z) :
    5 * width (100 * log y) ≤ ‖s-z‖ :=
  other_distance_aux (by linarith only [(Article169.A81N11.width_small (scale_lower hy)).2])
    hn hy hny hp (by linarith only [hs]) ht hz hc

private lemma disk (hy : 10^38 ≤ y) (hs : 1 - 2 * width (100 * log y) ≤ s.re)
    (hu : s.re ≤ 2) :
    ‖s - ((3:ℂ)/2 + I*s.im)‖ ≤ 2/3 := by
  have e : s - ((3:ℂ)/2 + I*s.im) = ((s.re - 3/2:ℝ):ℂ) := by
    apply Complex.ext <;> simp
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_le]
  have hw : width (100 * log y) ≤ 1/12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [scale_lower hy])
  constructor <;> linarith only [hs,hu,hw]

private lemma log_square (hy : 10^38 ≤ y) : 10^17 * log y ^ 2 ≤ y := by
  have hy0 : 0 < y := by linarith only [hy]
  have hl : 0 ≤ log y := by linarith only [log_lower hy]
  have hr : 10^19 ≤ √y := le_sqrt_of_sq_le (by linarith only [hy])
  have h := log_le_self (sqrt_nonneg (√y))
  rw [log_sqrt (sqrt_nonneg _),log_sqrt hy0.le] at h
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ log y / 2 / 2) h 2
  rw [sq_sqrt (sqrt_nonneg _)] at h2
  have h3 := mul_le_mul_of_nonneg_right hr (sqrt_nonneg y)
  rw [← sq,sq_sqrt hy0.le] at h3
  linarith only [h2,h3,hy0]

private lemma price {B : ℝ} (hy : 10^38 ≤ y) (hb : 1 ≤ B)
    (hB : B ≤ 60 * log y) :
    K0 * B + B / log (10/9) / (width (100 * log y) / 4) ≤ y / 10000 := by
  have h₁ : 1/10 ≤ log (10/9) := by
    have h := one_sub_inv_le_log_of_pos (show (0:ℝ)<10/9 by norm_num)
    norm_num at h
    exact h
  have hl := log_lower hy
  have h0 : 0 < log y := by linarith only [hl]
  have h₂ : B / log (10/9) ≤ 600 * log y := by
    rw [div_le_iff₀ (by linarith only [h₁])]
    linarith only [hB,mul_le_mul_of_nonneg_left h₁ h0.le]
  have hw := (Article169.A81N11.width_small (scale_lower hy)).1
  have h₃ := div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ width (100*log y) / 4)
  rw [show 600 * log y / (width (100 * log y) / 4) = 4800000000000 * log y ^ 2 by
    unfold width; field_simp; ring] at h₃
  have h₄ := mul_le_mul A81N05.K0_le hB (by linarith only [hb]) (by norm_num)
  linarith only [h₃,h₄,log_square hy,mul_le_mul_of_nonneg_right hl h0.le,hl]

/-- Quantitative form, with a stronger cost than the y² contour allowance. -/
theorem derivative_wide (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.99999 * log N ≤ y) (hp : p ∈ low N N) [NeZero p.1]
    (hs : 1 - 2 * width (100 * log y) ≤ s.re) (hu : s.re ≤ 2) (ht : |s.im| ≤ y^40)
    (hd : ∀ z : ℂ, Candidate N p z → width (100 * log y) / 4 ≤ ‖s-z‖) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ y / 10000 := by
  have hχ := Page81.principal_excluded (mem_filter.mp hp).1
  have hw := (Article169.A81N11.width_small (scale_lower hy)).1
  have hgap : ∀ z : ℂ, LFunction p.2 z = 0 → width (100 * log y) / 4 ≤ ‖s-z‖ := by
    intro z hz
    by_cases h : Candidate N p z
    · exact hd z h
    · exact other_distance_aux (by linarith only [(Article169.A81N11.width_small (scale_lower hy)).2])
        hn hy hny hp (by linarith only [hs,hw]) ht (z:=z) ⟨inferInstance,hz⟩ h
  have hne : LFunction p.2 s ≠ 0 := by
    intro hz
    have h := hgap s hz
    rw [sub_self,norm_zero] at h
    linarith only [hw,h]
  refine ⟨hne, (logDeriv_le_of_dist hχ s.im (disk hy hs hu) hne
    (by positivity : 0 < width (100 * log y) / 4) (fun z hz _ => hgap z hz)).trans ?_⟩
  exact price hy (one_le_log_Bt _) (log_B_bound hn hy hny hp ht)

/-- The standard contour, with its effective cost. -/
theorem derivative_bound (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.99999 * log N ≤ y) (hp : p ∈ low N N) [NeZero p.1]
    (hs : 1 - width (100 * log y) ≤ s.re) (hu : s.re ≤ 2) (ht : |s.im| ≤ y^40)
    (hd : ∀ z : ℂ, Candidate N p z → width (100 * log y) / 4 ≤ ‖s-z‖) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ y / 10000 := by
  exact derivative_wide hn hy hny hp
    (by linarith only [hs,(Article169.A81N11.width_small (scale_lower hy)).1]) hu ht hd

#print axioms derivative_wide

/-- Nonprincipal derivative estimate at every nonzero node, on the full
closed rectangle outside the candidate disk. -/
theorem derivative_strip (hn : threshold ≤ N) (hk : k ≠ 0)
    (hp : p ∈ low N N) [NeZero p.1]
    (hs : 1 - width (100 * log (log (node N k))) ≤ s.re) (hu : s.re ≤ 2)
    (ht : |s.im| ≤ log (node N k)^40)
    (hd : ∀ z : ℂ, Candidate N p z →
      width (100 * log (log (node N k))) / 4 ≤ ‖s-z‖) :
    LFunction p.2 s ≠ 0 ∧
      ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ log (node N k)^2 := by
  have hy := (Small80.at_node hn hk).2.1
  refine (derivative_bound hn hy (A80N05.node_log hn hk) hp hs hu ht hd).imp_right
    fun h => h.trans ?_
  nlinarith only [hy]

#print axioms other_distance
#print axioms derivative_bound
#print axioms derivative_strip

open Filter Metric
open scoped Topology

/-- A Page candidate is a simple zero in the unshifted coordinate. -/
theorem candidate_deriv_ne (hn : threshold ≤ N) [NeZero p.1]
    (hz : Candidate N p z) : deriv (LFunction p.2) z ≠ 0 := by
  have hχ := Page81.principal_excluded (mem_filter.mp (mem_filter.mp hz.1).1).1
  have ha := (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have h0 : LFunction p.2 z = 0 := by obtain ⟨_,h⟩ := hz.2.1; exact h
  have h := A81N05.simple_box hn hz.1 h0 hz.2.2
  unfold analyticOrderNatAt at h
  have hord : analyticOrderAt (LFunction p.2) z = 1 := by
    by_cases htop : analyticOrderAt (LFunction p.2) z = ⊤
    · simp [htop] at h
    · rw [← ENat.natCast_toNat htop,h]; simp
  apply ha.deriv.analyticOrderAt_eq_zero.mp
  simpa using analyticOrderAt_deriv_of_pos ha (n:=0) (by simpa using hord)

private lemma factor {f : ℂ → ℂ} (hz : f z = 0) :
    f = fun u : ℂ => (u-z) * dslope f z u := by
  funext u
  by_cases hu : u = z
  · simp [hu,hz]
  · rw [dslope_of_ne _ hu,slope_def_field,hz,sub_zero]
    field_simp

/-- The logarithmic derivative after cancellation of the pole at z. -/
theorem remove_pole [NeZero p.1] (hz : Candidate N p z) (hs : s ≠ z)
    (h : LFunction p.2 s ≠ 0) :
    deriv (dslope (LFunction p.2) z) s / dslope (LFunction p.2) z s =
      deriv (LFunction p.2) s / LFunction p.2 s - 1/(s-z) := by
  have hχ := Page81.principal_excluded (mem_filter.mp (mem_filter.mp hz.1).1).1
  have hf := DirichletCharacter.differentiable_LFunction hχ
  have hz0 : LFunction p.2 z = 0 := by obtain ⟨_,h⟩ := hz.2.1; exact h
  have hd := ((hf.analyticAt s).dslope z).differentiableAt
  have he := ((hasDerivAt_id' s).sub_const z).mul hd.hasDerivAt
  have he' : HasDerivAt (LFunction p.2)
      (1 * dslope (LFunction p.2) z s + (s-z) * deriv (dslope (LFunction p.2) z) s) s :=
    he.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (factor hz0))
  have heq := congrFun (factor hz0) s
  change LFunction p.2 s = (s-z) * dslope (LFunction p.2) z s at heq
  have hnz := sub_ne_zero.mpr hs
  rw [heq] at h
  have hd0 := right_ne_zero_of_mul h
  rw [he'.deriv,heq]
  field_simp
  ring

#print axioms candidate_deriv_ne
#print axioms remove_pole

/-- After removing the candidate, the quotient is nonvanishing even on
the wider strip. In particular the value at the candidate is nonzero. -/
theorem quotient_ne (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.99999 * log N ≤ y) [NeZero p.1] (hz : Candidate N p z)
    (hs : 1 - 2 * width (100 * log y) ≤ s.re) (ht : |s.im| ≤ y^40) :
    dslope (LFunction p.2) z s ≠ 0 := by
  by_cases he : s = z
  · rw [he,dslope_same]
    exact candidate_deriv_ne hn hz
  have hz0 : LFunction p.2 z = 0 := by obtain ⟨_,h⟩ := hz.2.1; exact h
  intro hf
  have h0 : LFunction p.2 s = 0 := by
    have h := congrFun (factor hz0) s
    simpa only [hf,mul_zero] using h
  have h : Candidate N p s := by
    apply Region81.strip hn (mem_filter.mp hz.1).1 ⟨inferInstance,h0⟩
      (show |s.im| ≤ y^40 + 1 by linarith only [ht])
    linarith only [width_margin hn hy hny,hs,(Article169.A81N11.width_small (scale_lower hy)).1]
  exact he (Page81.unique hn h hz).2

theorem analytic_quotient (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.99999 * log N ≤ y) [NeZero p.1] (hz : Candidate N p z)
    (hs : 1 - 2 * width (100 * log y) ≤ s.re) (ht : |s.im| ≤ y^40) :
    AnalyticAt ℂ (logDeriv (dslope (LFunction p.2) z)) s := by
  have hχ := Page81.principal_excluded (mem_filter.mp (mem_filter.mp hz.1).1).1
  have ha := ((DirichletCharacter.differentiable_LFunction hχ).analyticAt s).dslope z
  exact ha.deriv.div ha (quotient_ne hn hy hny hz hs ht)

private lemma away (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.99999 * log N ≤ y) [NeZero p.1] (hz : Candidate N p z)
    (hs : 1 - 2 * width (100 * log y) ≤ s.re) (hu : s.re ≤ 2) (ht : |s.im| ≤ y^40)
    (hd : width (100 * log y) / 4 ≤ ‖s-z‖) :
    ‖logDeriv (dslope (LFunction p.2) z) s‖ ≤ y/5000 := by
  have hw := (Article169.A81N11.width_small (scale_lower hy)).1
  have he : s ≠ z := by
    intro he
    rw [he,sub_self,norm_zero] at hd
    linarith only [hw,hd]
  obtain ⟨hnz,hb⟩ := derivative_wide hn hy hny (mem_filter.mp hz.1).1 hs hu ht
    (fun v hv => by rw [(Page81.unique hn hv hz).2]; exact hd)
  rw [logDeriv_apply,remove_pole hz he hnz]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div (1:ℂ),norm_one]
  have hh := one_div_le_one_div_of_le (by positivity) hd
  have hl : 0 < log y := by linarith only [log_lower hy]
  rw [show 1 / (width (100 * log y) / 4) = 8000000000 * log y by
    unfold width; field_simp; ring] at hh
  linarith only [hb,hh,log_square hy,mul_le_mul_of_nonneg_right (log_lower hy) hl.le,hl]

/-- Uniform logarithmic derivative of the entire quotient on the full
rectangle, including its value at the simple zero. A circle of radius w/4
intersecting the rectangle lies in the wider strip, so the maximum modulus
principle applies to the analytic quotient there. -/
theorem regular_bound (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.99999 * log N ≤ y) [NeZero p.1] (hz : Candidate N p z)
    (hs : 1 - width (100 * log y) ≤ s.re) (hu : s.re ≤ 2) (ht : |s.im| ≤ y^40) :
    ‖logDeriv (dslope (LFunction p.2) z) s‖ ≤ y / 5000 := by
  let r := width (100 * log y) / 4
  have hw := Article169.A81N11.width_small (scale_lower hy)
  have hr : 0 < r := by unfold r; linarith only [hw.1]
  by_cases hd : r ≤ ‖s-z‖
  · exact away hn hy hny hz (by linarith only [hs,hw.1]) hu ht hd
  have hc := A81N05.real_box hn hz.1 hz.2.1 hz.2.2
  have hz' := (Complex.re_le_norm (s-z)).trans (le_of_not_ge hd)
  rw [Complex.sub_re] at hz'
  have inside (u : ℂ) (h : ‖u-z‖ ≤ r) :
      1 - 2 * width (100 * log y) ≤ u.re ∧ u.re ≤ 2 ∧ |u.im| ≤ y^40 := by
    have hre := (Complex.abs_re_le_norm (u-z)).trans h
    have him := (Complex.abs_im_le_norm (u-z)).trans h
    rw [Complex.sub_re,abs_le] at hre
    rw [Complex.sub_im,hc.1,sub_zero] at him
    have he : r = width (100 * log y) / 4 := rfl
    have h40 : 1 ≤ y^40 := one_le_pow₀ (by linarith only [hy])
    exact ⟨by linarith only [hs,hz',hre.1,he,hr],by linarith only [hc.2.2,hre.2,he,hw.2],
      by linarith only [him,h40,he,hw.2]⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x:=z) (r:=r)) (DifferentiableOn.diffContOnCl ?_) ?_ ?_
  · rw [closure_ball z hr.ne']
    intro u hu'
    rw [mem_closedBall,dist_eq_norm] at hu'
    obtain ⟨a,_,b⟩ := inside u hu'
    exact (analytic_quotient hn hy hny hz a b).differentiableAt.differentiableWithinAt
  · rw [frontier_ball z hr.ne']
    intro u hu'
    rw [mem_sphere,dist_eq_norm] at hu'
    obtain ⟨a,b,c⟩ := inside u hu'.le
    exact away hn hy hny hz a b c hu'.ge
  · rw [closure_ball z hr.ne',mem_closedBall,dist_eq_norm]
    exact le_of_not_ge hd

#print axioms quotient_ne
#print axioms analytic_quotient
#print axioms regular_bound

/-- On the punctured rectangle the correction is exactly the single
simple-pole term. This estimate requires no lower bound on the distance
to the candidate. -/
theorem regularized_strip (hn : threshold ≤ N) (hk : k ≠ 0) [NeZero p.1]
    (hz : Candidate N p z)
    (hs : 1 - width (100 * log (log (node N k))) ≤ s.re) (hu : s.re ≤ 2)
    (ht : |s.im| ≤ log (node N k)^40) (hne : s ≠ z) :
    LFunction p.2 s ≠ 0 ∧
      ‖deriv (LFunction p.2) s / LFunction p.2 s - 1/(s-z)‖ ≤ log (node N k) / 5000 := by
  have hy := (Small80.at_node hn hk).2.1
  have hny := A80N05.node_log hn hk
  have h := quotient_ne hn hy hny hz
    (by linarith only [hs,(Article169.A81N11.width_small (scale_lower hy)).1]) ht
  have hz0 : LFunction p.2 z = 0 := by obtain ⟨_,h⟩ := hz.2.1; exact h
  have h0 : LFunction p.2 s ≠ 0 := by
    rw [congrFun (factor hz0) s]
    exact mul_ne_zero (sub_ne_zero.mpr hne) h
  refine ⟨h0,?_⟩
  rw [← remove_pole hz hne h0]
  exact regular_bound hn hy hny hz hs hu ht

#print axioms regularized_strip

end Article169.B81N05
