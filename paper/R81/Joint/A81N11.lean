import Small80
import Vendor.GoldbachLean.LeanLab.PNTPort.PsiChi.Contour
import Vendor.GoldbachLean.LeanLab.PNTPort.DirichletZF.SiegelG
import Vendor.GoldbachLean.LeanLab.PNTPort.DirichletZF.ThreeFourOne
import Vendor.GoldbachLean.LeanLab.PNTPort.DirichletZF.LogDeriv

/-! Quantitative principal-character estimates using the entire function
    zetaOne s = (s-1) ζ(s), with the removable value 1 at the pole. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A81N11
open Complex Filter Set Metric MeasureTheory LeanLab.PNTPort.DirichletZF
open scoped Topology
local notation "ζ" => riemannZeta

private lemma remainder {s : ℂ} (hp : 0 < s.re) (hne : s ≠ 1) :
    ‖ζ s - (1 + 1 / (s - 1))‖ ≤ ‖s‖ * (1 / s.re) := by
  have domBound {x : ℝ} (hu : x ∈ Ioi 1) :
      |Int.fract x| * ‖(x : ℂ) ^ (-s - 1)‖ ≤ x ^ (-s.re - 1) := by
    rw [mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [sub_re, neg_re, one_re, Int.abs_fract]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (Int.fract_lt_one x).le
  have domIntegral : Integrable (fun x : ℝ => x ^ (-s.re - 1)) (volume.restrict (Ioi 1)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint : ‖∫ u : ℝ in Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ 1 / s.re := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hI := integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) one_pos
    simp only [sub_add_cancel, Real.one_rpow, neg_div_neg_eq] at hI
    simp only [Complex.norm_mul, norm_real, Real.norm_eq_abs, ← hI]
    refine integral_mono_ae (domIntegral.mono' (((measurable_fract.abs).mul
      ((Complex.measurable_ofReal.pow_const _).norm)).aestronglyMeasurable) ?_) domIntegral
      (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx using domBound hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_abs, norm_norm]
    exact domBound hx
  rw [ZetaAltFormula hp hne, riemannZeta1, sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul]
  exact mul_le_mul_of_nonneg_left hint (norm_nonneg _)

theorem regular_estimate {s : ℂ} (hp : 0 < s.re) :
    ‖zetaOne s - 1‖ ≤ ‖s - 1‖ * (1 + ‖s‖ * (1 / s.re)) := by
  by_cases h : s = 1
  · simp [h, zetaOne]
  have e : zetaOne s - 1 = (s - 1) * (1 + (ζ s - (1 + 1 / (s - 1)))) := by
    rw [zetaOne_of_ne h]
    have hh := sub_ne_zero.mpr h
    field_simp
    ring
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_add_le_of_le (norm_one.le) (remainder hp h)) (norm_nonneg _)

private lemma center_low (t : ℝ) :
    1/16 ≤ ‖zetaOne (3/2 + I * t)‖ := by
  have h3 : 1/2 ≤ ‖ζ 3‖ := by
    have h := remainder (s := 3) (by norm_num) (by norm_num)
    rw [show (1 + 1 / (3 - 1) : ℂ) = 3/2 by norm_num, Complex.norm_ofNat] at h
    have h' := norm_sub_norm_le (3/2 : ℂ) (ζ 3)
    rw [norm_sub_rev, norm_div, Complex.norm_ofNat, Complex.norm_ofNat] at h'
    norm_num at h
    linarith
  have h15 : ‖ζ (3/2)‖ ≤ 4 := by
    have h := remainder (s := 3/2) (by norm_num) (by norm_num)
    rw [show (1 + 1 / (3/2 - 1) : ℂ) = 3 by norm_num, norm_div,
      Complex.norm_ofNat, Complex.norm_ofNat] at h
    have h' := norm_sub_norm_le (ζ (3/2)) (3 : ℂ)
    rw [Complex.norm_ofNat] at h'
    norm_num at h
    linarith
  have hq : 1 / 8 ≤ ‖ζ 3 / ζ (3/2)‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num)))]
    linarith
  have hc : ‖ζ 3 / ζ (3/2)‖ ≤ ‖ζ (3/2 + I * t)‖ := by exact_mod_cast ZetaFixedLowerBound t
  have hh : 1/2 ≤ ‖(3/2 + I * t : ℂ) - 1‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    norm_num
  rw [zetaOne_of_ne (by intro h; have := congrArg Complex.re h; norm_num at this), norm_mul]
  exact (show (1:ℝ)/16 = 1/2 * (1/8) by norm_num).le.trans
    (mul_le_mul hh (hq.trans hc) (by norm_num) (norm_nonneg _))

private def ctr (t : ℝ) : ℂ := 3/2 + I * t
private def g (t : ℝ) (z : ℂ) : ℂ := zetaOne (z + ctr t) / zetaOne (ctr t)

private lemma cnz (t : ℝ) : zetaOne (ctr t) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/16) (center_low t))

private lemma ga (t : ℝ) (z : ℂ) : AnalyticAt ℂ (g t) z := by
  have hd : Differentiable ℂ (g t) :=
    (zetaOne_differentiable.comp (differentiable_id.add_const (ctr t))).div_const _
  exact hd.analyticAt z

private lemma g0 (t : ℝ) : g t 0 = 1 := by simp [g, cnz t]

private lemma gf (t : ℝ) : (SetOfZeros 1 (g t)).Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  have hsub : SetOfZeros 1 (g t) ⊆ closedBall (0 : ℂ) 1 := fun _ hx ↦ by
    simpa only [mem_closedBall, dist_zero_right] using hx.1
  obtain ⟨x, hxK, ha⟩ := hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 1) hsub
  have han : AnalyticOnNhd ℂ (g t) univ := fun z _ ↦ ga t z
  have he : Set.EqOn (g t) 0 univ := by
    refine han.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (mem_univ x) ?_
    simp only [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]
    exact ha.mono (principal_mono.mpr fun _ h ↦ h.2)
  exact one_ne_zero ((g0 t).symm.trans (he (mem_univ 0)))

private def disk (t : ℝ) : Finset ℂ :=
  (finiteSetOfZeros_mono (by norm_num : (3/4:ℝ) < 1) (gf t)).toFinset

private lemma mem_disk {t : ℝ} {z : ℂ} :
    z ∈ disk t ↔ ‖z‖ ≤ 3/4 ∧ zetaOne (z + ctr t) = 0 := by
  unfold disk
  rw [Set.Finite.mem_toFinset]
  simp [SetOfZeros, g, cnz t]

private lemma multiplicity {t : ℝ} {w : ℂ} (hw : w ∈ disk t) :
    1 ≤ analyticOrderNatAt (g t) w := by
  have hw0 : g t w = 0 := by simp [g, (mem_disk.mp hw).2]
  simp only [Nat.one_le_iff_ne_zero, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero,
    analyticOrderAt_eq_zero, analyticOrderAt_eq_top, not_or, not_not]
  refine ⟨⟨ga t w, hw0⟩, fun h ↦ ?_⟩
  have hu : AnalyticOnNhd ℂ (g t) univ := fun z _ ↦ ga t z
  have he := hu.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ w)
    (by simpa [EventuallyEq] using h) (mem_univ 0)
  exact one_ne_zero ((g0 t).symm.trans he)

private lemma g_bound {t L : ℝ} (ht : 1000 * (|t| + 5)^2 ≤ Real.exp L)
    (w : ℂ) (hw : ‖w‖ ≤ 5/6) : ‖g t w‖ ≤ Real.exp L := by
  let s := w + ctr t
  have hs : 1/2 ≤ s.re := by
    rw [show s = w + ctr t from rfl, add_re, show (ctr t).re = 3/2 from re_c _]
    linarith [(abs_le.mp ((abs_re_le_norm w).trans hw)).1]
  have ht0 := abs_nonneg t
  have hsn : ‖s‖ ≤ |t| + 3 := by
    apply (norm_add_le _ _).trans
    have hc := Complex.norm_le_abs_re_add_abs_im (ctr t)
    rw [show (ctr t).re = 3/2 from re_c _, show (ctr t).im = t by simp [ctr],
      abs_of_pos (by norm_num : (0:ℝ) < 3/2)] at hc
    linarith
  have hh : ‖s-1‖ ≤ |t| + 4 := by linarith [norm_sub_le s 1, norm_one (α := ℂ)]
  have ha : 1 / s.re ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hsp : 0 < s.re := by linarith
  have hb := (regular_estimate (s := s) (by linarith)).trans
    (mul_le_mul hh (add_le_add le_rfl
      (mul_le_mul hsn ha (by positivity) (by positivity)))
      (by positivity) (by positivity))
  have hc : 1/16 ≤ ‖zetaOne (ctr t)‖ := center_low t
  rw [g, norm_div, div_le_iff₀ (by linarith)]
  apply le_trans _ (mul_le_mul ht hc (by norm_num) (Real.exp_pos L).le)
  change ‖zetaOne s‖ ≤ _
  have hd := norm_sub_norm_le (zetaOne s) 1
  rw [norm_one] at hd
  nlinarith [sq_nonneg |t|]

private lemma k_bound : K0 ≤ 20000 := by
  have h : 1/25 ≤ Real.log ((5/6)/(4/5)) :=
    (show (1:ℝ)/25 ≤ 1 - ((5/6)/(4/5))⁻¹ by norm_num).trans
      (Real.one_sub_inv_le_log_of_pos (by norm_num))
  unfold K0
  rw [← le_sub_iff_add_le', div_le_iff₀ (mul_pos (by norm_num) (by linarith))]
  linarith

private def polar (t : ℝ) (z : ℂ) : ℂ :=
  ∑ w ∈ disk t, (analyticOrderNatAt (g t) w : ℂ) / (z - w)

private lemma partial_fractions {L t : ℝ} (hL : 1 ≤ L)
    (ht : 1000 * (|t| + 5)^2 ≤ Real.exp L) {s : ℂ}
    (hs : ‖s - ctr t‖ ≤ 2/3) (hn : zetaOne s ≠ 0) :
    ‖deriv zetaOne s / zetaOne s - polar t (s - ctr t)‖ ≤ 20000 * L := by
  have hm : s - ctr t ∈ closedBall 0 (2/3) \ SetOfZeros (4/5) (g t) :=
    ⟨mem_closedBall_zero_iff.mpr hs, fun h ↦ by simpa [g, hn, cnz] using h.2⟩
  have key := FinalBound (Real.one_lt_exp_iff.mpr (by linarith : 0 < L))
    (by norm_num : (0:ℝ) < 2/3) (by norm_num : (2/3:ℝ) < 3/4)
    (by norm_num : (3/4:ℝ) < 1) (by norm_num : (3/4:ℝ) < 4/5)
    (by norm_num : (4/5:ℝ) < 5/6) (by norm_num : (5/6:ℝ) < 1)
    (fun z _ ↦ ga t z) (g0 t) (gf t) (g_bound ht) hm
  have hder : deriv (g t) (s - ctr t) / g t (s - ctr t) = deriv zetaOne s / zetaOne s := by
    unfold g
    rw [deriv_div_const, deriv_comp_add_const, sub_add_cancel]
    have hc := cnz t
    field_simp
  rw [hder, Real.log_exp] at key
  exact key.trans (mul_le_mul_of_nonneg_right k_bound (by linarith : 0 ≤ L))

private lemma count {L t : ℝ} (hL : 1 ≤ L) (ht : 1000 * (|t| + 5)^2 ≤ Real.exp L) :
    ∑ w ∈ disk t, (analyticOrderNatAt (g t) w : ℝ) ≤ 10 * L := by
  have key := ZerosBound (by norm_num : (0:ℝ) < 3/4) (by norm_num : (3/4:ℝ) < 1)
    (by norm_num : (3/4:ℝ) < 5/6) (by norm_num : (5/6:ℝ) < 1)
    (fun z _ ↦ ga t z) (g0 t) (gf t) (g_bound ht)
  rw [Real.log_exp, Nat.cast_sum] at key
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < (5/6)/(3/4))
  have h' : (1:ℝ)/10 ≤ Real.log ((5/6)/(3/4)) := by linarith
  exact key.trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by linarith)).mpr (by linarith)) (by linarith))

private lemma below {s : ℂ} (h : zetaOne s = 0) : s.re < 1 := by
  by_cases he : s = 1
  · simp [he,zetaOne] at h
  rw [zetaOne_of_ne he] at h
  exact lt_of_not_ge fun hg ↦ mul_ne_zero (sub_ne_zero.mpr he)
    (riemannZeta_ne_zero_of_one_le_re hg) h

theorem log_regular {s : ℂ} (hs : s ≠ 1) (hz : ζ s ≠ 0) :
    deriv zetaOne s / zetaOne s = 1 / (s - 1) + deriv ζ s / ζ s := by
  have hf : zetaOne =ᶠ[𝓝 s] fun w ↦ (w - 1) * ζ w := by
    filter_upwards [isOpen_ne.mem_nhds hs] with w hw using zetaOne_of_ne hw
  rw [hf.deriv_eq, zetaOne_of_ne hs]
  have hd := ((hasDerivAt_id' s).sub_const 1).mul (differentiableAt_riemannZeta hs).hasDerivAt
  erw [hd.deriv]
  have hn := sub_ne_zero.mpr hs
  field_simp

private lemma near_real {s : ℂ} (hz : zetaOne s = 0) (hs : 0.99 ≤ s.re) :
    1/10 ≤ |s.im| := by
  have h1 := below hz
  by_contra! h
  have hm : ‖s‖ ≤ 1.1 := (norm_le_abs_re_add_abs_im _).trans (by
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)]
    linarith)
  have hn : ‖s-1‖ ≤ 0.11 := (norm_le_abs_re_add_abs_im _).trans (by
    simp only [sub_re, sub_im, one_re, one_im, sub_zero, abs_of_neg (sub_neg.mpr h1)]
    linarith)
  have hsp : 0 < s.re := by linarith
  have hu : 1 / s.re ≤ 2 := by rw [div_le_iff₀ hsp]; linarith
  have hb := (regular_estimate hsp).trans
    (mul_le_mul hn (add_le_add le_rfl (mul_le_mul hm hu (by positivity) (by norm_num)))
      (by positivity) (by norm_num))
  norm_num [hz] at hb

private lemma horizontal {s : ℂ} : s - ctr s.im = ((s.re - 3/2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [ctr]

private lemma norm_horizontal {s : ℂ} (h : 5/6 ≤ s.re) (h' : s.re ≤ 2) :
    ‖s - ctr s.im‖ ≤ 2/3 := by
  rw [horizontal, norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private lemma re_nonneg {s w : ℂ} (hs : 1 ≤ s.re) (hw : w ∈ disk s.im) :
    0 ≤ ((analyticOrderNatAt (g s.im) w : ℂ) / (s - ctr s.im - w)).re := by
  apply re_natCast_div_nonneg
  have h := below (mem_disk.mp hw).2
  rw [add_re] at h
  rw [sub_re, sub_re]
  linarith

private lemma polar_pos {s : ℂ} (hs : 1 ≤ s.re) :
    0 ≤ (polar s.im (s - ctr s.im)).re := by
  rw [polar, re_sum]
  exact Finset.sum_nonneg fun _ hw ↦ re_nonneg hs hw

private lemma polar_hit {s ρ : ℂ} (hs : 1 < s.re) (he : s.im = ρ.im)
    (hz : zetaOne ρ = 0) (hρ : 0.99 ≤ ρ.re) :
    1 / (s.re - ρ.re) ≤ (polar s.im (s - ctr s.im)).re := by
  let w := ρ - ctr s.im
  have h1 := below hz
  have hw : w ∈ disk s.im := by
    rw [mem_disk]
    refine ⟨?_, by simpa [w] using hz⟩
    unfold w
    rw [he]
    exact (norm_horizontal (by linarith : 5/6 ≤ ρ.re) (by linarith)).trans (by norm_num)
  rw [polar, re_sum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v ↦
    ((analyticOrderNatAt (g s.im) v : ℂ) / (s - ctr s.im - v)).re)
    (fun v hv ↦ re_nonneg hs.le hv) hw)
  have eq : s - ctr s.im - w = ((s.re - ρ.re : ℝ) : ℂ) := by
    unfold w
    rw [sub_sub_sub_cancel_right]
    apply Complex.ext <;> simp [he]
  rw [eq, ← Complex.ofReal_natCast, ← Complex.ofReal_div, ofReal_re]
  exact div_le_div_of_nonneg_right (by exact_mod_cast multiplicity hw) (by linarith)

private lemma shift {s : ℂ} {L : ℝ} (hL : 1 ≤ L)
    (ht : 1000 * (|s.im| + 5)^2 ≤ Real.exp L) (hs : 1 < s.re) (hu : s.re ≤ 2) :
    (-deriv ζ s / ζ s).re + (polar s.im (s - ctr s.im)).re ≤ (1 / (s - 1)).re + 20000 * L := by
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  have hn : zetaOne s ≠ 0 := fun he ↦ (below he).not_ge hs.le
  have h := partial_fractions hL ht (norm_horizontal (by linarith) hu) hn
  have hh := (Complex.re_le_norm _).trans ((norm_neg (_ : ℂ)).le.trans h)
  rw [log_regular (by intro he; simp [he] at hs) hz, neg_sub, sub_re, add_re] at hh
  rw [neg_div, neg_re]
  linarith

private lemma pole {s : ℂ} (ht : 1/10 ≤ |s.im|) : (1 / (s - 1)).re ≤ 10 := by
  have h := abs_im_le_norm (s - 1)
  rw [sub_im, one_im, sub_zero] at h
  apply (Complex.re_le_norm _).trans
  rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
  linarith

private lemma at_axis {σ L : ℝ} (hL : 1 ≤ L) (ht : 1000 * (0 + 5)^2 ≤ Real.exp L)
    (hs : 1 < σ) (hu : σ ≤ 2) :
    (-deriv ζ σ / ζ σ).re ≤ 1 / (σ - 1) + 20000 * L := by
  have h := shift (s := σ) hL (by simpa using ht) hs hu
  have h0 := polar_pos (s := σ) hs.le
  have hr : (1 / ((σ:ℂ) - 1)).re = 1 / (σ - 1) := by
    exact_mod_cast (ofReal_re (1 / (σ - 1)))
  rw [hr] at h
  linarith

private lemma at_height {s : ℂ} {L : ℝ} (hL : 1 ≤ L)
    (ht : 1000 * (|s.im| + 5)^2 ≤ Real.exp L) (hs : 1 < s.re)
    (hu : s.re ≤ 2) (ha : 1/10 ≤ |s.im|) :
    (-deriv ζ s / ζ s).re ≤ 10 + 20000 * L := by
  linarith only [shift hL ht hs hu, polar_pos hs.le, pole ha]

private lemma ht_mono {L u v : ℝ} (h : 1000 * (v+5)^2 ≤ Real.exp L)
    (hu : 0 ≤ u) (huv : u ≤ v) : 1000 * (u+5)^2 ≤ Real.exp L := by
  refine le_trans ?_ h
  gcongr

/-- The principal zero-free region includes the entire central segment, with no
    unspecified compactness constant. L = log(1000 (2T+5)^2) suffices to height T. -/
theorem zero_free {ρ : ℂ} {L : ℝ} (hL : 1 ≤ L)
    (ht : 1000 * (2 * |ρ.im| + 5)^2 ≤ Real.exp L)
    (hs : 1 - 1 / (10^7 * L) ≤ ρ.re) : zetaOne ρ ≠ 0 := by
  intro hz
  let d := 1 / (10^6 * L)
  let σ := 1 + d
  have hLp : 0 < L := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hds : d ≤ 1/100 := by
    unfold d
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hσ : 1 < σ := by unfold σ; linarith
  have hσ' : σ ≤ 2 := by unfold σ; linarith
  have hg : 1 - d/10 ≤ ρ.re := by
    rwa [show d/10 = 1/(10^7*L) by unfold d; ring]
  have hr : 0.99 ≤ ρ.re := by linarith
  have hi := near_real hz hr
  have ha := at_axis hL (ht_mono ht (u := 0) le_rfl (by linarith)) hσ hσ'
  have hrec : 1 / (σ - 1) = 10^6 * L := by unfold σ d; ring_nf; simp
  rw [hrec] at ha
  let s := (σ:ℂ) + ρ.im * I
  let v := (σ:ℂ) + 2 * ρ.im * I
  have hsr : s.re = σ := by simp [s]
  have hsi : s.im = ρ.im := by simp [s]
  have hvr : v.re = σ := by simp [v]
  have hvi : |v.im| = 2 * |ρ.im| := by simp [v, abs_mul]
  have hb := at_height (s := v) hL (by rwa [hvi]) (by rwa [hvr]) (by rwa [hvr])
    (by linarith)
  have hm := shift (s := s) hL (ht_mono ht (abs_nonneg _) (by rw [hsi]; linarith))
    (by rwa [hsr]) (by rwa [hsr])
  have hx := polar_hit (s := s) (by rwa [hsr]) hsi hz hr
  have hlow : 900000 * L ≤ 1 / (s.re - ρ.re) := by
    rw [hsr, le_div_iff₀ (by linarith [below hz])]
    have he : σ - ρ.re ≤ 11/10 * d := by unfold σ; linarith
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 900000 * L)).trans ?_
    unfold d
    field_simp
    linarith
  have h341 := three_four_one (1 : DirichletCharacter ℂ 1) hσ ρ.im
  simp only [DirichletCharacter.LFunction_modOne_eq] at h341
  change 0 ≤ 3 * (-deriv ζ σ / ζ σ).re + 4 * (-deriv ζ s / ζ s).re +
    (-deriv ζ v / ζ v).re at h341
  have hsp := pole (s := s) (by rwa [hsi])
  linarith only [ha,hb,hm,hx,hlow,h341,hsp,hL]

def width (L : ℝ) := 1 / (2 * 10^7 * L)

private lemma width_small {L : ℝ} (hL : 1 ≤ L) : 0 < width L ∧ width L ≤ 1/6 := by
  have : 0 < L := by linarith
  unfold width
  exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩

private lemma nz_strip {s : ℂ} {L : ℝ} (hL : 1 ≤ L)
    (ht : 1000 * (2 * (|s.im| + 1) + 5)^2 ≤ Real.exp L) (hs : 1 - width L ≤ s.re) :
    zetaOne s ≠ 0 := by
  have := (width_small hL).1
  refine zero_free hL (ht_mono ht (by positivity) (by linarith)) ?_
  rw [show 1 / (10^7*L) = 2 * width L by unfold width; ring]
  linarith

/-- A fully numerical estimate for the regularized logarithmic derivative in the
    entire central strip, including the point s = 1. -/
theorem regular_strip {s : ℂ} {L : ℝ} (hL : 1 ≤ L)
    (ht : 1000 * (2 * (|s.im| + 1) + 5)^2 ≤ Real.exp L) (hs : 1 - width L ≤ s.re)
    (hu : s.re ≤ 2) : ‖deriv zetaOne s / zetaOne s‖ ≤ 3 * 10^8 * L^2 := by
  have ht' := ht_mono ht (abs_nonneg s.im) (by linarith [abs_nonneg s.im])
  have hw := width_small hL
  have key := partial_fractions hL ht' (norm_horizontal (by linarith) hu) (nz_strip hL ht hs)
  apply (norm_le_norm_sub_add _ (polar s.im (s - ctr s.im))).trans
  refine le_trans (b := 20000*L + 10*L / width L) (add_le_add key ?_) ?_
  · unfold polar
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := (∑ w ∈ disk s.im, (analyticOrderNatAt (g s.im) w : ℝ)) / width L)
      ?_ (div_le_div_of_nonneg_right (count hL ht') hw.1.le)
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro w h
    obtain ⟨ha,hb⟩ := mem_disk.mp h
    have he : |(w + ctr s.im).im| ≤ |s.im| + 1 := by
      rw [add_im, show (ctr s.im).im = s.im by simp [ctr]]
      linarith [abs_add_le w.im s.im, (abs_im_le_norm w).trans ha]
    have hr : (w + ctr s.im).re < 1 - 1 / (10^7 * L) :=
      lt_of_not_ge fun hg ↦ zero_free hL (ht_mono ht (by positivity) (by linarith)) hg hb
    rw [show 1 / (10^7*L) = 2 * width L by unfold width; ring, add_re] at hr
    have hd : width L ≤ ‖s - ctr s.im - w‖ :=
      le_trans (by rw [sub_re,sub_re]; linarith) (Complex.re_le_norm _)
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (by positivity) hw.1 hd
  · rw [width, one_div,div_inv_eq_mul]
    nlinarith

theorem derivative_strip {s : ℂ} {L : ℝ} (hL : 1 ≤ L)
    (ht : 1000 * (2 * (|s.im| + 1) + 5)^2 ≤ Real.exp L) (hs : 1 - width L ≤ s.re)
    (hu : s.re ≤ 2) (hne : s ≠ 1) :
    ζ s ≠ 0 ∧ ‖deriv ζ s / ζ s‖ ≤ 3 * 10^8 * L^2 + 1 / ‖s-1‖ := by
  have hz := nz_strip hL ht hs
  rw [zetaOne_of_ne hne] at hz
  have hn := right_ne_zero_of_mul hz
  refine ⟨hn, ?_⟩
  have key := regular_strip hL ht hs hu
  rw [log_regular hne hn] at key
  have hh := norm_sub_le (1 / (s - 1) + deriv ζ s / ζ s) (1 / (s-1))
  rw [add_sub_cancel_left, norm_div (1:ℂ), norm_one] at hh
  exact hh.trans (add_le_add key le_rfl)

private def pp (x : ℝ) := max x 0 ^ 2

private lemma pp_d (x : ℝ) : HasDerivAt pp (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [pp, max_eq_right (le_of_lt hy)]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun t : ℝ ↦ max t 0) := continuous_id.max continuous_const
    simp only [max_self,mul_zero,zero_add,smul_eq_mul,show pp 0 = 0 by simp [pp],sub_zero]
    have ht : Tendsto (fun t : ℝ ↦ max t 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := 0)).continuousWithinAt (s := {0}ᶜ) |>.tendsto
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    rcases le_total t 0 with h|h
    · simp [pp, max_eq_right h]
    · simp [pp, max_eq_left h, sq, hn]
  · rw [max_eq_left hx.le]
    have hh : HasDerivAt (fun y : ℝ ↦ y^2) (2*x) x := by
      simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
    apply hh.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [pp, max_eq_left (le_of_lt hy)]

private def u (x : ℝ) := (x-1)*(2-x)
private def bump (x : ℝ) := 30 * x * pp (u x)
private def db (x : ℝ) := 30 * pp (u x) + 30*x*(2*max (u x) 0 * (3-2*x))

private lemma bump_d (x : ℝ) : HasDerivAt bump (db x) x := by
  have h : HasDerivAt u (3-2*x) x := by
    convert ((hasDerivAt_id' x).sub_const 1).mul ((hasDerivAt_id' x).const_sub 2) using 1
    · rfl
    ring
  have h' : HasDerivAt (fun y : ℝ ↦ 30*y) 30 x := by simpa using (hasDerivAt_id' x).const_mul 30
  exact h'.mul ((pp_d (u x)).comp x h)

private lemma bump_smooth : ContDiff ℝ 1 bump := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (bump_d x).differentiableAt, ?_⟩
  rw [show deriv bump = db from funext fun x ↦ (bump_d x).deriv]
  unfold db pp u
  fun_prop

private lemma bump_nn (x : ℝ) (hx : 0 < x) : 0 ≤ bump x := by
  unfold bump pp
  positivity

private lemma bump_support : Function.support bump ⊆ Icc 1 2 := by
  intro x hx
  by_contra hh
  have h : u x ≤ 0 := by
    rw [mem_Icc,not_and_or] at hh
    rcases hh with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  exact hx (by simp [bump, pp, max_eq_right h])

private lemma supp : Function.support bump ⊆ Icc (1/2) 2 :=
  bump_support.trans (Icc_subset_Icc (by norm_num) le_rfl)

private lemma bump_mass : ∫ x in Ioi 0, bump x / x = 1 := by
  have hsup : Function.support (fun x ↦ bump x / x) ⊆ Icc 1 2 :=
    fun x hx ↦ bump_support (show bump x ≠ 0 from fun he ↦ hx (by simp [he]))
  rw [SetIntegral.integral_eq_integral_inter_of_support_subset_Icc hsup
    (Icc_subset_Ioi_iff (by norm_num) |>.mpr (by norm_num))]
  have he : ∫ x in Icc (1:ℝ) 2, bump x / x = ∫ x : ℝ in 1..2, 30 * (u x)^2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hu : 0 ≤ u x := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    change bump x / x = 30 * u x ^ 2
    rw [bump,pp,max_eq_left hu]
    field_simp
  let F := fun x : ℝ ↦ 10*(x-1)^3 - 15*(x-1)^4 + 6*(x-1)^5
  have hd : ∀ x ∈ uIcc (1:ℝ) 2, HasDerivAt F (30 * u x ^ 2) x := by
    intro x _
    have h := (hasDerivAt_id' x).sub_const 1
    convert (((h.pow 3).const_mul 10).sub ((h.pow 4).const_mul 15)).add
      ((h.pow 5).const_mul 6) using 1
    unfold u
    ring
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by unfold u; fun_prop : Continuous fun x ↦ 30 * u x ^ 2).intervalIntegrable _ _)]
  norm_num [F]

private lemma db_bound (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) 2) : ‖deriv bump x‖ ≤ 300 := by
  have h := hx.1
  have h' := hx.2
  have ha : max (u x) 0 ≤ 1 := by
    unfold u
    exact max_le (by nlinarith [sq_nonneg (x-1.5)]) (by norm_num)
  have hz := le_max_right (u x) 0
  have hb : |3-2*x| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  rw [(bump_d x).deriv,db,pp,Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<30),
    abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_nonneg (by linarith : 0 ≤ x),
    abs_of_nonneg hz,abs_of_nonneg (sq_nonneg _)]
  refine le_trans ?_ (show (30:ℝ)*1^2 + 30*2*(2*1*2) ≤ 300 by norm_num)
  gcongr

set_option maxHeartbeats 380000
open LeanLab.PNTPort.PsiChi
private lemma kernel {s : ℂ} (hs : 0 < s.re) (hu : s.re ≤ 2) :
    ‖mellin (fun x ↦ (bump x : ℂ)) s‖ ≤ 1800 * ‖s‖⁻¹ := by
  have hn : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hd : Function.support (fun x : ℝ ↦ (↑(deriv bump x) : ℂ) * (x:ℂ)^s) ⊆ Icc (1/2) 2 := by
    intro x h
    exact Function.support_deriv_subset_Icc supp (show deriv bump x ≠ 0 from
      fun he ↦ h (by simp [he]))
  have hi : ‖∫ x : ℝ in Ioi 0, (↑(deriv bump x) : ℂ) * (x:ℂ)^s‖ ≤ 1800 := by
    rw [SetIntegral.integral_eq_integral_inter_of_support_subset_Icc hd
      ((Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num)), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const'
      (C := 1200) (by norm_num) ?_) (by norm_num)
    intro x hx
    rw [norm_mul, norm_real, norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])]
    have h1 := Real.rpow_le_rpow (by linarith [hx.1] : 0 ≤ x) hx.2 hs.le
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu
    exact (mul_le_mul (db_bound x hx) (h1.trans h2)
      (Real.rpow_nonneg (by linarith [hx.1]) _) (by norm_num)).trans (by norm_num)
  simp only [mellin, smul_eq_mul]
  simp_rw [mul_comm ((_:ℂ)^(_ : ℂ)) (↑(bump _) : ℂ)]
  rw [MellinOfPsi_aux bump_smooth supp hn, norm_mul,norm_neg,one_div,norm_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right hi (by positivity)

private lemma decay {s : ℂ} {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    (hs : 0 < s.re) (hu : s.re ≤ 2) :
    ‖mellin (fun x ↦ (Smooth1 bump ε x : ℂ)) s‖ ≤ 1800 * (ε * ‖s‖ ^ 2)⁻¹ := by
  rw [MellinOfSmooth1a bump_smooth supp he hs,norm_mul]
  have h := kernel (s := ε * s) (by simp; positivity) (by simp; nlinarith)
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos he] at h
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq
  rw [norm_inv,mul_inv,mul_inv]
  ring

private lemma rho_err {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/2) :
    ‖mellin (fun x ↦ (Smooth1 bump ε x : ℂ)) 1 - 1‖ ≤ 2*ε := by
  rw [MellinOfSmooth1a bump_smooth supp he (by simp),inv_one,one_mul,mul_one]
  let a := fun x ↦ bump x / x
  have hb : Function.support a ⊆ Icc 1 2 :=
    fun x hx ↦ bump_support (show bump x ≠ 0 from fun hh ↦ hx (by simp [a,hh]))
  have ha : ∫ x in Icc 1 2, a x = 1 :=
    (SetIntegral.integral_eq_integral_inter_of_support_subset_Icc (μ := volume) hb
      ((Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num) : Icc (1:ℝ) 2 ⊆ Ioi 0)).symm.trans bump_mass
  have hr : mellin (fun x ↦ (bump x : ℂ)) ε =
      ((∫ x in Icc (1:ℝ) 2, x ^ ε * a x : ℝ) : ℂ) := by
    have hi : Function.support (fun x : ℝ ↦ (x:ℂ)^((ε:ℂ)-1) * (bump x:ℂ)) ⊆ Icc 1 2 :=
      fun x hx ↦ bump_support (show bump x ≠ 0 from fun hh ↦ hx (by simp [hh]))
    simp only [mellin,smul_eq_mul]
    rw [SetIntegral.integral_eq_integral_inter_of_support_subset_Icc hi
      ((Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num))]
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ x^ε * a x) (μ := volume.restrict (Icc 1 2)))
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hx1 : 0 < x := by linarith [hx.1]
    change (x:ℂ)^((ε:ℂ)-1) * (bump x:ℂ) = ((x ^ ε * a x : ℝ) : ℂ)
    rw [Complex.cpow_sub _ _ (ofReal_ne_zero.mpr hx1.ne'),cpow_one,ofReal_mul,
      ofReal_cpow hx1.le]
    unfold a
    push_cast
    ring
  have hca : ContinuousOn a (Icc 1 2) :=
    bump_smooth.continuous.continuousOn.div continuousOn_id (by intro x hx; simp; linarith [hx.1])
  have hcb : ContinuousOn (fun x ↦ x^ε * a x) (Icc 1 2) :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr he.le)).continuousOn.mul hca
  have bounds : ∀ x ∈ Icc (1:ℝ) 2, a x ≤ x^ε * a x ∧ x^ε * a x ≤ (1+2*ε) * a x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have han : 0 ≤ a x := div_nonneg (bump_nn _ hx0) hx0.le
    refine ⟨le_mul_of_one_le_left han (Real.one_le_rpow hx.1 he.le), mul_le_mul_of_nonneg_right ?_ han⟩
    rw [Real.rpow_def_of_pos hx0]
    have hh : Real.log x ≤ 1 := by linarith [Real.log_le_log hx0 hx.2, Real.log_two_lt_d9]
    refine (Real.exp_le_exp.mpr (mul_le_of_le_one_left he.le hh)).trans
      ((Real.exp_bound_div_one_sub_of_interval he.le (by linarith)).trans ?_)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hl := setIntegral_mono_on (μ := volume) hca.integrableOn_Icc hcb.integrableOn_Icc
    measurableSet_Icc (fun x hx ↦ (bounds x hx).1)
  have hh := setIntegral_mono_on (μ := volume) hcb.integrableOn_Icc
    (hca.integrableOn_Icc.const_mul (1+2*ε)) measurableSet_Icc (fun x hx ↦ (bounds x hx).2)
  rw [ha] at hl
  rw [integral_const_mul,ha] at hh
  rw [hr, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

private lemma unsmooth {X ε : ℝ} (hx : 3 < X) (he : 0 < ε) (hu : ε < 1)
    (hm : 2 ≤ X * ε) :
    ‖SmoothedChebyshev bump ε X - (Chebyshev.psi X : ℂ)‖ ≤ 30 * ε * X * Real.log X := by
  obtain ⟨c,hc,ec,below'⟩ := Smooth1Properties_below supp bump_mass
  obtain ⟨d,hd,ed,above'⟩ := Smooth1Properties_above supp
  have hc1 : c < 1 := by linarith [Real.log_two_lt_d9]
  have hd1 : d < 2 := by linarith [Real.log_two_lt_d9]
  have hxc : 1 ≤ X*ε*c := by nlinarith [Real.log_two_gt_d9]
  have hxd : 1 ≤ X*ε*d := by nlinarith [Real.log_two_gt_d9]
  have hx0 : 0 < X := by linarith
  have hn : ∀ n : ℕ, 0 < n → 0 < (n:ℝ)/X := fun n hn ↦ by positivity
  rw [SmoothedChebyshevDirichlet bump_smooth bump_nn supp bump_mass hx he hu]
  refine le_trans (SmoothedChebyshevClose_aux bump c hc hc1 d hd hd1 above' _ rfl ε he hu X
    hx0 hx hxc hxd (fun n h ↦ Smooth1LeOne bump_nn bump_mass he (hn n h))
    (fun n h ↦ Smooth1Nonneg bump_nn (hn n h) he)
    (fun n h h' ↦ below' _ _ he (hn n h) ((div_le_iff₀' hx0).mpr h'))
    (fun n h ↦ above' _ _ ⟨he,hu⟩ h)) ?_
  have hl := Real.log_pos (show 1 < X by linarith)
  gcongr
  linarith

open scoped Real
private lemma factor : ‖(1 / (2 * π * I) : ℂ)‖ ≤ 1 := by
  rw [norm_div,norm_one,norm_mul,norm_mul,Complex.norm_ofNat,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,norm_I,mul_one,div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_three]

private lemma integrand {s : ℂ} {X ε M : ℝ} (hx : 0 < X) (he : 0 < ε) (hu : ε < 1)
    (hs : 0 < s.re) (hs' : s.re ≤ 2) (hd : ‖deriv ζ s / ζ s‖ ≤ M) :
    ‖SmoothedChebyshevIntegrand bump ε X s‖ ≤ M * 1800 * ε⁻¹ * (‖s‖^2)⁻¹ * X^s.re := by
  simp only [SmoothedChebyshevIntegrand,norm_mul,neg_div,norm_neg,norm_cpow_real hx]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hd (decay he hu hs hs') (norm_nonneg _)
    ((norm_nonneg _).trans hd)) (Real.rpow_nonneg hx.le _)).trans_eq ?_
  rw [mul_inv]
  ring

private lemma tail_aux {X ε T M b : ℝ} (hx : 3 < X) (he : 0 < ε) (hu : ε < 1)
    (ht : 3 < T) (hm : 0 ≤ M) (hb : 1 < b) (hb' : b ≤ 2)
    (hpow : X^b = Real.exp 1 * X)
    (hd : ‖deriv ζ b / ζ b‖ ≤ M) :
    ‖∫ t : ℝ in Ioi T, SmoothedChebyshevIntegrand bump ε X ((b:ℂ) + t * I)‖ ≤
      (M*1800*ε⁻¹)*(3*X)/T := by
  have hx0 : 0 < X := by linarith
  have ht0 : 0 < T := by linarith
  refine tail_le (g := fun t ↦ SmoothedChebyshevIntegrand bump ε X ((b:ℂ) + t * I))
    ht0 (by positivity) ?_
  intro t htt
  have htp : 0 < t := ht0.trans_le htt
  have hh := dlog_riemannZeta_bdd_on_vertical_lines_explicit hb t
  rw [neg_div,norm_neg] at hh
  have h := integrand (s := (b:ℂ) + t * I) hx0 he hu (by simp;linarith) (by simpa using hb') (hh.trans hd)
  have hr : ((b:ℂ) + t * I).re = b := by simp
  rw [hr,hpow] at h
  apply h.trans
  rw [Real.rpow_neg htp.le,Real.rpow_two,mul_right_comm _ (3*X)]
  have hss := inv_normSq_le_t b t htp.ne'
  rw [one_div] at hss
  exact mul_le_mul (mul_le_mul_of_nonneg_left hss (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) hx0.le) (by positivity) (by positivity)

private lemma tail {X ε T M : ℝ} (hx : 3 < X) (he : 0 < ε) (hu : ε < 1)
    (ht : 3 < T) (hm : 0 ≤ M)
    (hd : ‖deriv ζ ((1+(Real.log X)⁻¹:ℝ):ℂ) / ζ ((1+(Real.log X)⁻¹:ℝ):ℂ)‖ ≤ M) :
    ‖I₉ bump ε X T‖ ≤ (M*1800*ε⁻¹)*(3*X)/T := by
  have hl := logt_gt_one hx.le
  have hb : 1 < 1 + (Real.log X)⁻¹ := by linarith [inv_pos.mpr (by linarith : 0 < Real.log X)]
  have hb' : 1 + (Real.log X)⁻¹ ≤ 2 := by linarith [inv_lt_one_of_one_lt₀ hl]
  have h := tail_aux hx he hu ht hm hb hb' (rpow_sigma0 hx) hd
  rw [I₉,norm_mul,norm_mul,norm_I,one_mul,integral_Ici_eq_integral_Ioi]
  refine (mul_le_of_le_one_left (norm_nonneg _) factor).trans ?_
  simpa only [ofReal_add,ofReal_one,ofReal_inv] using h

private lemma top {X ε T M a : ℝ} (hx : 3 < X) (he : 0 < ε) (hu : ε < 1)
    (ht : 3 < T) (hm : 0 ≤ M) (ha : 0 < a) (ha' : a < 1)
    (hd : ∀ σ : ℝ, a ≤ σ → σ ≤ 2 → ‖deriv ζ (σ + T*I) / ζ (σ + T*I)‖ ≤ M) :
    ‖I₈ bump ε T X a‖ ≤ (M*1800*ε⁻¹)*(6*X)/T := by
  let b := 1 + (Real.log X)⁻¹
  have hx0 : 0 < X := by linarith
  have ht0 : 0 < T := by linarith
  have hl := logt_gt_one hx.le
  have hb : 1 < b := by unfold b; linarith [inv_pos.mpr (by linarith : 0 < Real.log X)]
  have hb' : b ≤ 2 := by unfold b; linarith [inv_lt_one_of_one_lt₀ hl]
  let K := M*1800*ε⁻¹
  have hk : 0 ≤ K := by unfold K; positivity
  have bound : ∀ σ ∈ Icc a b, ‖SmoothedChebyshevIntegrand bump ε X (σ + T*I)‖ ≤ K * T⁻¹ * (3*X) := by
    intro σ hσ
    have hs := hσ.2.trans hb'
    have h := integrand (s := σ + T * I) hx0 he hu (by simpa using ha.trans_le hσ.1)
      (by simpa using hs) (hd _ hσ.1 hs)
    simp only [add_re,mul_re,ofReal_re,I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero] at h
    apply h.trans
    have hss : (‖(σ:ℂ)+T*I‖^2)⁻¹ ≤ T⁻¹ := by
      rw [normSq_line]
      exact inv_anti₀ ht0 (by nlinarith [sq_nonneg σ])
    have hxp : X^σ ≤ 3*X := by
      apply (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) hσ.2).trans
      rw [show X^b = Real.exp 1 * X from rpow_sigma0 hx]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) hx0.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hss hk) hxp (by positivity) (by positivity)
  rw [I₈,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) factor).trans ?_
  apply (intervalIntegral.norm_integral_le_of_norm_le_const' (ha'.trans hb).le bound).trans
  rw [abs_of_nonneg (by linarith : 0 ≤ b-a)]
  exact (mul_le_mul_of_nonneg_left (by linarith : b-a ≤ 2) (by positivity : 0 ≤ K*T⁻¹*(3*X))).trans_eq
    (by unfold K; ring)

private lemma left {X ε T M a : ℝ} (hx : 3 < X) (he : 0 < ε) (hu : ε < 1)
    (ht : 3 < T) (hm : 0 ≤ M) (ha : 1/2 ≤ a) (ha' : a < 1)
    (hpow : X^a ≤ X/T^2)
    (hd : ∀ t : ℝ, |t| ≤ T → ‖deriv ζ (a + t*I) / ζ (a + t*I)‖ ≤ M) :
    ‖I₃₇ bump ε T X a‖ ≤ (M*1800*ε⁻¹)*(8*X)/T := by
  have hx0 : 0 < X := by linarith
  have ht0 : 0 < T := by linarith
  let K := M*1800*ε⁻¹
  have hk : 0 ≤ K := by unfold K; positivity
  have bound : ∀ t ∈ Icc (-T) T, ‖SmoothedChebyshevIntegrand bump ε X (a + t*I)‖ ≤ K * 4 * (X/T^2) := by
    intro t h
    have hh := integrand (s := a + t * I) hx0 he hu (by simp;linarith)
      (by simp;linarith) (hd _ (abs_le.mpr h))
    simp only [add_re,mul_re,ofReal_re,I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero] at hh
    apply hh.trans
    have hss : (‖(a:ℂ)+t*I‖^2)⁻¹ ≤ 4 := by
      rw [normSq_line, inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg t])]
      nlinarith [sq_nonneg t]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hss hk) hpow (by positivity) (by positivity)
  rw [I₃₇,norm_mul,norm_mul,norm_I,one_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) factor).trans ?_
  apply (intervalIntegral.norm_integral_le_of_norm_le_const' (by linarith) bound).trans_eq
  rw [abs_of_nonneg (by linarith : 0 ≤ T - -T)]
  unfold K
  field_simp
  ring

private lemma collect {x a b c d e f z : ℂ} {A B C D E : ℝ}
    (hs : ‖a-b+c+d+e+f-z‖ ≤ A) (hb : ‖b‖ ≤ B) (hd : ‖d‖ ≤ B) (ha : ‖a‖ ≤ C)
    (he : ‖e‖ ≤ C) (hc : ‖c‖ ≤ D) (hf : ‖f-x‖ ≤ E) :
    ‖z-x‖ ≤ A + (2*B+2*C+D+E) := by
  rw [show z-x = - (a-b+c+d+e+f-z) + (a-b+c+d+e+(f-x)) by ring]
  have hh := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (norm_sub_le_of_le ha hb) hc) hd) he) hf
  exact (norm_add_le_of_le ((norm_neg _).le.trans hs) hh).trans_eq (by ring)

private lemma contour {X ε T M a : ℝ} (hx : 3 < X) (he : 0 < ε) (hu : ε ≤ 1/2)
    (hw : 2 ≤ X * ε) (ht : 3 < T) (hm : 0 ≤ M) (ha : 1/2 ≤ a) (ha' : a < 1)
    (hpow : X^a ≤ X/T^2)
    (hnz : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → s ≠ 1 → ζ s ≠ 0)
    (h0 : ‖deriv ζ ((1+(Real.log X)⁻¹:ℝ):ℂ) / ζ ((1+(Real.log X)⁻¹:ℝ):ℂ)‖ ≤ M)
    (hl : ∀ t : ℝ, |t| ≤ T → ‖deriv ζ (a + t*I) / ζ (a + t*I)‖ ≤ M)
    (hh : ∀ σ : ℝ, a ≤ σ → σ ≤ 2 → ‖deriv ζ (σ + T*I) / ζ (σ + T*I)‖ ≤ M) :
    |Chebyshev.psi X - X| ≤ 32*ε*X*Real.log X + 46800*M*ε⁻¹*X/T := by
  have hx0 : 0 < X := by linarith
  have hu1 : ε < 1 := by linarith
  have ha0 : 0 < a := by linarith
  have h₉ := tail hx he hu1 ht hm h0
  have h₁ := h₉
  rw [I9I1 hx0,Complex.norm_conj] at h₁
  have h₈ := top hx he hu1 ht hm ha0 ha' hh
  have h₂ := h₈
  rw [I8I2 hx,norm_neg,Complex.norm_conj] at h₂
  have h₃ := left hx he hu1 ht hm ha ha' hpow hl
  have hs := unsmooth hx he hu1 hw
  have hres : ‖mellin (fun x ↦ (Smooth1 bump ε x : ℂ)) 1 * X - (X:ℂ)‖ ≤ 2*ε*X := by
    rw [← sub_one_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    exact mul_le_mul_of_nonneg_right (rho_err he hu) hx0.le
  have hpull := SmoothedChebyshevPull1 he hu1 X hx (by linarith : 0 < T) ha0 ha'
    (SmoothingF := bump) (by
      intro s hs
      have hv := hnz s hs.1.1.1 hs.1.1.2 (abs_le.mpr hs.1.2) hs.2
      exact ((differentiableAt_deriv_riemannZeta hs.2).div (differentiableAt_riemannZeta hs.2)
        hv).differentiableWithinAt) supp bump_nn bump_mass bump_smooth
  rw [hpull] at hs
  have h := collect hs h₂ h₈ h₁ h₉ h₃ hres
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs] at h
  refine h.trans ?_
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left (logt_gt_one hx.le).le (by positivity : 0 ≤ ε*X)]

private lemma log_four {y : ℝ} (hy : 10^38 ≤ y) : 10^12 * Real.log y ^ 2 ≤ y := by
  have hy0 : 0 < y := by linarith
  have hl := Real.log_pos (by linarith : 1 < y)
  have h := Real.log_le_rpow_div hy0.le (by norm_num : (0:ℝ)<1/4)
  have hp := pow_le_pow_left₀ hl.le h 4
  rw [div_pow,← Real.rpow_mul_natCast hy0.le] at hp
  norm_num at hp
  apply le_of_sq_le_sq _ hy0.le
  linarith only [mul_le_mul_of_nonneg_right hy hy0.le,hp,hy]

private lemma smooth_size {X : ℝ} (hx : 3 < X) (hy : 10^38 ≤ Real.log X) :
    2 ≤ X * (Real.log X ^ 16)⁻¹ := by
  have hy0 : 0 < Real.log X := by linarith
  have hx0 : 0 < X := by linarith
  have h := Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ)<1/17)
  have hp := pow_le_pow_left₀ hy0.le h 17
  rw [div_pow,← Real.rpow_mul_natCast hx0.le] at hp
  norm_num at hp
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ Real.log X ^ 16 by positivity),hp,hx]

private lemma height {y : ℝ} (hy : 10^38 ≤ y) :
    1000 * (2 * (y^40 + 1) + 5)^2 ≤ Real.exp (100 * Real.log y) := by
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have ht : 1 ≤ y^40 := one_le_pow₀ hy1
  have hu : y ≤ y^20 := le_self_pow₀ hy1 (by decide)
  rw [show (100:ℝ) = (↑(100:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hy0]
  calc
    _ ≤ 1000 * (9*y^40)^2 := by gcongr; linarith
    _ = 81000 * y^80 := by ring
    _ ≤ y^20 * y^80 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = y^100 := by ring

private lemma save {X : ℝ} (hx : 3 < X) (hy : 10^38 ≤ Real.log X) :
    X ^ (1 - width (100 * Real.log (Real.log X))) ≤ X / (Real.log X ^ 40)^2 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < Real.log X := by linarith
  have hl := Real.log_pos (by linarith : 1 < Real.log X)
  rw [Real.rpow_sub hx0, Real.rpow_one]
  apply div_le_div_of_nonneg_left hx0.le (by positivity)
  rw [Real.rpow_def_of_pos hx0, ← Real.log_le_iff_le_exp (by positivity),
    Real.log_pow,Real.log_pow,width,← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  norm_num
  linarith [log_four hy,sq_nonneg (Real.log (Real.log X))]

private lemma price {X y : ℝ} (hx : 0 < X) (hy : 10^38 ≤ y) :
    32*(y^16)⁻¹*X*y + 46800*y^2*((y^16)⁻¹)⁻¹*X/y^40 ≤ X/y^14 := by
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have h7 : 1 ≤ y^7 := one_le_pow₀ hy1
  have hk : 32*y^7 + 46800 ≤ y^8 := by
    linarith only [h7,mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ y^7)]
  calc
    _ = X * (32*y^7 + 46800) / y^22 := by field_simp
    _ ≤ X * y^8 / y^22 := by gcongr
    _ = X/y^14 := by field_simp

/-- Effective principal PNT. The height and reciprocal smoothing width are
    (log X)^40 and (log X)^16. No asymptotic threshold is used. -/
theorem psi_fourteen {X : ℝ} (hx : 2 ≤ X) (hy : 10^38 ≤ Real.log X) :
    |Chebyshev.psi X - X| ≤ X / Real.log X ^ 14 := by
  have hx0 : 0 < X := by linarith
  have hx3 : 3 < X := by linarith [Real.log_le_sub_one_of_pos hx0]
  let y := Real.log X
  let L := 100 * Real.log y
  let T := y^40
  let a := 1 - width L
  change 10^38 ≤ y at hy
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hlog : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    linarith [Real.exp_one_lt_d9]
  have hL : 1 ≤ L := by unfold L; linarith
  have hLp : 0 < L := by linarith
  have hw := width_small hL
  have ha : 1/2 ≤ a := by unfold a; linarith
  have ha' : a < 1 := by unfold a; linarith
  have ht : 3 < T := by unfold T; linarith [le_self_pow₀ hy1 (by decide : 40 ≠ 0)]
  have hs := log_four hy
  have hw' : 1/y ≤ width L := by
    unfold width
    apply one_div_le_one_div_of_le (by positivity)
    unfold L
    nlinarith [mul_le_mul_of_nonneg_right hlog (by linarith : 0 ≤ Real.log y)]
  have ht' : ∀ s : ℂ, |s.im| ≤ T → 1000 * (2 * (|s.im| + 1) + 5)^2 ≤ Real.exp L :=
    fun s h ↦ ht_mono (height hy) (by positivity) (by unfold T at h; linarith)
  have hM : 3*10^8*L^2 + y ≤ y^2 := by
    unfold L
    linarith only [hs,hy,mul_le_mul_of_nonneg_right hy hy0.le]
  have hder : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → 1/y ≤ ‖s-1‖ →
      ‖deriv ζ s / ζ s‖ ≤ y^2 := by
    intro s h1 h2 h3 h4
    have hn : s ≠ 1 := by
      intro h
      rw [h,sub_self,norm_zero] at h4
      exact (not_le.mpr (by positivity : 0 < 1/y)) h4
    refine (derivative_strip hL (ht' s h3) h1 h2 hn).2.trans (le_trans (add_le_add le_rfl ?_) hM)
    exact (one_div_le_one_div_of_le (by positivity : 0 < 1/y) h4).trans_eq (one_div_one_div _)
  have he : (y^16)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [le_self_pow₀ hy1 (by decide : 16 ≠ 0)])
  apply le_trans _ (price hx0 hy)
  refine contour hx3 (by positivity) he (smooth_size hx3 hy) ht (by positivity) ha ha'
    (save hx3 hy) ?_ ?_ ?_ ?_
  · intro s h1 h2 h3 hn
    exact (derivative_strip hL (ht' s h3) h1 h2 hn).1
  · let b := 1 + y⁻¹
    have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
    have hb' : b ≤ 2 := by unfold b; linarith [inv_le_one_of_one_le₀ hy1]
    apply hder (s := b)
    · rw [ofReal_re];linarith
    · rwa [ofReal_re]
    · rw [ofReal_im,abs_zero];linarith
    · apply le_trans _ (Complex.re_le_norm _)
      rw [sub_re,ofReal_re,one_re,one_div]
      unfold b
      linarith
  · intro t hh
    apply hder (s := a + t * I) (by simp) (by simp;linarith) (by simpa using hh)
    apply hw'.trans
    apply le_trans _ (abs_re_le_norm _)
    simp only [sub_re,one_re,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
      sub_zero,add_zero]
    rw [abs_of_neg (by linarith : a-1 < 0)]
    unfold a
    linarith
  · intro σ h1 h2
    apply hder (s := σ + T * I) (by simpa using h1) (by simpa using h2)
      (by simp [abs_of_pos (by linarith : 0 < T)])
    apply hw'.trans
    apply le_trans _ (abs_im_le_norm _)
    simp [abs_of_pos (by linarith : 0 < T)]
    linarith

open LeanLab.PNTPort A78N12 Wider51
set_option maxHeartbeats 1200000

private lemma relax {X : ℝ} (hx : 2 ≤ X) (hy : 10^38 ≤ Real.log X) :
    X / Real.log X ^ 14 ≤ 0.01 * X / Real.log X ^ 2 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < Real.log X := by linarith
  have hp : Real.log X ≤ Real.log X ^ 12 := le_self_pow₀ (by linarith) (by decide)
  field_simp
  linarith

theorem psi_tower {t : ℝ} (ht : (threshold:ℝ) ≤ t) :
    |Chebyshev.psi t - t| ≤ 0.01 * t / Real.log t ^ 2 := by
  have ht2 : (2:ℝ) ≤ threshold := by exact_mod_cast (above (N := threshold) le_rfl)
  have h := Real.log_le_log (by linarith : (0:ℝ) < threshold) ht
  have hi : 10^38 ≤ Real.log t := by linarith only [h,Grid80.tall (N := threshold) le_rfl]
  exact (psi_fourteen (ht2.trans ht) hi).trans (relax (ht2.trans ht) hi)

theorem psi_node {N k : ℕ} (hn : threshold ≤ N) (hk : k ≠ 0) :
    |Chebyshev.psi (node N k) - node N k| ≤ (node N k:ℝ) / Real.log (node N k) ^ 14 :=
  psi_fourteen (Small80.at_node hn hk).1 (Small80.at_node hn hk).2.1

/-- Principal characters, uniformly up to Real.log q = (Real.log X)^2. -/
theorem psi_principal {X : ℝ} {q : ℕ} [NeZero q] (hx : 2 ≤ X) (hy : 10^38 ≤ Real.log X)
    (hq : Real.log q ≤ Real.log X ^ 2) :
    ‖BV.psiChi X (1 : DirichletCharacter ℂ q) - X‖ ≤ 2 * X / Real.log X ^ 14 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < Real.log X := by linarith
  have hbad : BV.psiBad X q ≤ X / Real.log X ^ 14 := by
    have h := Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ)<1/18)
    have hp := pow_le_pow_left₀ hy0.le h 18
    rw [div_pow,← Real.rpow_mul_natCast hx0.le] at hp
    norm_num at hp
    have hq' : Real.log q / Real.log 2 ≤ 2 * Real.log X ^ 2 := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      linarith only [hq,sq_nonneg (Real.log X),mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
        (sq_nonneg (Real.log X))]
    refine (BV.psiBad_le (by linarith : 1 ≤ X) (NeZero.pos q)).trans
      ((mul_le_mul_of_nonneg_right hq' hy0.le).trans ?_)
    rw [le_div_iff₀ (by positivity)]
    linarith only [hp,hx,mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ Real.log X ^ 17)]
  have hψ : ‖(Chebyshev.psi X:ℂ) - X‖ ≤ X / Real.log X ^ 14 := by
    rw [← ofReal_sub,norm_real,Real.norm_eq_abs]
    exact psi_fourteen hx hy
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Chebyshev.psi X:ℂ) _).trans
    ((add_le_add ((BV.norm_psiChi_one_sub X).trans hbad) hψ).trans_eq (by ring))

theorem principal_node {N k q : ℕ} [NeZero q] (hn : threshold ≤ N) (hk : k ≠ 0)
    (hq : q ≤ N) :
    ‖BV.psiChi (node N k) (1 : DirichletCharacter ℂ q) - (node N k:ℂ)‖ ≤
      2 * node N k / Real.log (node N k) ^ 14 := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  have h1 := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_le.mpr hq)
  have h2 : Real.log q ≤ Real.log (node N k)^2 := by
    nlinarith only [h1,hy,A80N05.node_log hn hk,sq_nonneg (Real.log (node N k)-1)]
  simpa using psi_principal hx hy h2

/-- What remains in the R80 pooled estimate is entirely nonprincipal. -/
theorem nonprincipal_obstruction {N : ℕ} (hn : threshold ≤ N) (he : Even N)
    (h : ¬ Joint.Pooled N 1.699998) :
    ∃ k ∈ Nodes78.indices N, k ≠ 0 ∧
      0.08794995 * node N k / Real.log (node N k) ^ 2 - node N k / Real.log (node N k) ^ 14 <
        A80N05.small N (node N k) (fun _ ↦ 0) := by
  obtain ⟨k,hi,hk,hb⟩ := Small80.locate hn he h
  unfold Small80.bill at hb
  exact ⟨k,hi,hk,by linarith only [hb,psi_node hn hk]⟩

theorem theta_fourteen {X : ℝ} (hx : 2 ≤ X) (hy : 10^38 ≤ Real.log X) :
    |Chebyshev.theta X - X| ≤ 2 * X / Real.log X ^ 14 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < Real.log X := by linarith
  have h := Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ)<1/32)
  have hp := pow_le_pow_left₀ hy0.le h 32
  rw [div_pow,← Real.rpow_mul_natCast hx0.le] at hp
  norm_num at hp
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^38) hy 2
  have hb : 2 * Real.log X ^ 15 ≤ Real.sqrt X := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hx0.le]
    linarith only [hp,hx,mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ Real.log X ^ 30)]
  have ha : 2 * Real.sqrt X * Real.log X ≤ X / Real.log X ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [Real.sq_sqrt hx0.le,mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg X)]
  have hc := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ X)
  rw [abs_sub_comm] at hc
  exact (abs_sub_le _ (Chebyshev.psi X) _).trans
    ((add_le_add (hc.trans ha) (psi_fourteen hx hy)).trans_eq (by ring))

/-- Where the character group is trivial, the actual R80 progression error
    is already below the single-residue tolerance. -/
theorem unit_progression {N k q : ℕ} [NeZero q] (hn : threshold ≤ N) (hk : k ≠ 0)
    (hq : q ≤ N) (ha : N.Coprime q) (hφ : q.totient = 1) :
    Prefix54.err N (node N k) q ≤ 0.0218 * node N k / (10^30 * Real.log (node N k) ^ 9) := by
  have hz : (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 = ∅ := by
    rw [← Finset.card_eq_zero,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      ← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
      hφ]
  have h := BV.abs_psi_sub_le (node N k) ha
  change Prefix54.err N (node N k) q ≤ _ at h
  rw [hz,Finset.sum_empty,add_zero,hφ,Nat.cast_one,div_one,Complex.ofReal_natCast] at h
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  have hx0 : (0:ℝ) < node N k := by linarith
  have hy0 : 0 < Real.log (node N k) := by linarith
  have hp : Real.log (node N k) ≤ Real.log (node N k)^5 := le_self_pow₀ (by linarith) (by decide)
  refine (h.trans (principal_node hn hk hq)).trans ?_
  field_simp
  linarith only [hp,hy]

#print axioms regular_estimate
#print axioms log_regular
#print axioms zero_free
#print axioms regular_strip
#print axioms derivative_strip
#print axioms psi_fourteen
#print axioms psi_tower
#print axioms psi_node
#print axioms psi_principal
#print axioms principal_node
#print axioms nonprincipal_obstruction
#print axioms theta_fourteen
#print axioms unit_progression
end Article169.A81N11
