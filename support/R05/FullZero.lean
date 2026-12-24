import Page151
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

variable {q : ℕ} [NeZero q]


namespace FullTest
open Metric Z216.Fold.Print Z216.Fold.Print.T17.LocalJ
variable {f : ℝ → ℂ}
-- Extension of the project's T17Local216 and T17Zero216 from one octave
-- window to any compactly supported positive-axis test. No derivative bound
-- or prescribed ratio of the two ends is needed.
theorem joint_on_support (hf : FoldPairs.test f) :
    ContinuousOn (fun p : ℂ × ℝ => besselJ p.1 p.2)
      (closedBall 0 (1/2) ×ˢ tsupport f) := by
  intro x hx
  have hp : 0 < x.2 := hf.2.2 hx.2
  have hi : Icc (x.2/2) (8*(x.2/2)) ∈ 𝓝 x.2 := Icc_mem_nhds (by linarith) (by linarith)
  refine ((LocalJ.joint (X:=x.2/2) (by positivity)) x
    ⟨hx.1,mem_of_mem_nhds hi⟩).mono_of_mem_nhdsWithin ?_
  have he := (continuous_snd.continuousWithinAt (x:=x)
    (s:=closedBall 0 (1/2) ×ˢ tsupport f)).preimage_mem_nhdsWithin hi
  filter_upwards [self_mem_nhdsWithin,he] with y hy hy' using ⟨hy.1,hy'⟩

theorem differentiable_x (hf : FoldPairs.test f) {x : ℝ} (hx : x ∈ tsupport f) :
    DifferentiableOn ℂ (fun w => integrand f w x) (ball 0 (1/2)) := by
  have hp : 0 < x := hf.2.2 hx
  exact LocalJ.diff hp ⟨le_rfl,by linarith⟩ f

theorem cont_support (hf : FoldPairs.test f) :
    ContinuousOn (fun p : ℂ × ℝ => integrand f p.1 p.2) (closedBall 0 (1/2) ×ˢ tsupport f) := by
  let R : ℂ × ℝ → ℂ × ℝ := fun p => (-p.1,p.2)
  let S : Set (ℂ × ℝ) := closedBall 0 (1/2) ×ˢ tsupport f
  have hr : Continuous R := (continuous_fst.neg.prodMk continuous_snd)
  have hm : MapsTo R S S := by
    intro p hp
    refine ⟨?_,hp.2⟩
    change -p.1 ∈ closedBall (0:ℂ) (1/2)
    simpa only [mem_closedBall,dist_zero_right,norm_neg] using (show p.1 ∈ closedBall (0:ℂ) (1/2) from hp.1)
  have he := (joint_on_support hf).comp hr.continuousOn hm
  have hF : ContinuousOn (fun p : ℂ × ℝ => f p.2) S := (hf.1.continuous.comp continuous_snd).continuousOn
  have hR : ContinuousOn (fun p : ℂ × ℝ => (p.2:ℂ)) S := (Complex.continuous_ofReal.comp continuous_snd).continuousOn
  have hn : ∀ p ∈ S, (p.2:ℂ) ≠ 0 := fun p hp => Complex.ofReal_ne_zero.mpr (show 0 < p.2 from hf.2.2 hp.2).ne'
  exact (((joint_on_support hf).sub he).mul hF).div hR hn

/-- Disk 1/8 for the center and radius 1/4 for Cauchy. -/
theorem slope_bound_full (hf : FoldPairs.test f) :
    ∃ C : ℝ, ∀ w ∈ ball (0:ℂ) (1/8), w ≠ 0 → ∀ x ∈ tsupport f,
      ‖w⁻¹ * integrand f w x‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall _ _).prod (show IsCompact (tsupport f) from hf.2.1)).exists_bound_of_continuousOn (cont_support hf)
  refine ⟨C / (1/4), fun w hw hw0 x hxx => ?_⟩
  have hd := differentiable_x hf hxx
  have hd' (z : ℂ) (hz : z ∈ ball (0:ℂ) (1/8)) : DifferentiableAt ℂ (fun r => integrand f r x) z :=
    hd.differentiableAt (isOpen_ball.mem_nhds ((ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 1/2)) hz))
  have hb (z : ℂ) (hz : z ∈ ball (0:ℂ) (1/8)) : ‖deriv (fun r => integrand f r x) z‖ ≤ C / (1/4) := by
    have hs : closedBall z (1/4) ⊆ ball (0:ℂ) (1/2) := by
      intro u hu
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at hu
      linarith [dist_triangle u z 0]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) (hd.diffContOnCl_ball hs)
    exact fun u hu => hC (u,x) ⟨ball_subset_closedBall (hs (sphere_subset_closedBall hu)),hxx⟩
  have hr := (convex_ball (0:ℂ) (1/8)).norm_image_sub_le_of_norm_deriv_le hd' hb
    (mem_ball_self (by norm_num)) hw
  rw [at_zero,sub_zero,sub_zero] at hr
  rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hw0),mul_comm]
  exact hr

def numeratorFull (f : ℝ → ℂ) (w : ℂ) := ∫ x in tsupport f, integrand f w x

theorem differentiableFull (hf : FoldPairs.test f) :
    DifferentiableAt ℂ (numeratorFull f) 0 := by
  obtain ⟨C,hC⟩ := slope_bound_full hf
  have he : ∀ᶠ w : ℂ in 𝓝[≠] (0:ℂ), w ∈ ball (0:ℂ) (1/8) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (show (0:ℝ) < 1/8 by norm_num))
  have hd := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (tsupport f)) (l:=𝓝[≠] (0:ℂ))
    (F:=fun w x => w⁻¹ * integrand f w x)
    (f:=fun x => deriv (fun w => integrand f w x) 0) (fun _ => C)
  have hm : ∀ᶠ w : ℂ in 𝓝[≠] (0:ℂ), AEStronglyMeasurable (fun x => w⁻¹ * integrand f w x)
      (volume.restrict (tsupport f)) := by
    filter_upwards [he] with w hw
    have hu : ContinuousOn (fun x => integrand f w x) (tsupport f) :=
      (cont_support hf).comp (f:=fun x => (w,x)) (by fun_prop) fun x hh =>
        ⟨ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 1/2) hw),hh⟩
    exact (continuousOn_const.mul hu).aestronglyMeasurable (isClosed_tsupport f).measurableSet
  have hb : ∀ᶠ w : ℂ in 𝓝[≠] (0:ℂ), ∀ᵐ x ∂volume.restrict (tsupport f),
      ‖w⁻¹ * integrand f w x‖ ≤ C := by
    filter_upwards [he,self_mem_nhdsWithin] with w hw h0
    filter_upwards [ae_restrict_mem (isClosed_tsupport f).measurableSet] with x hxx using hC w hw h0 x hxx
  have hlim := hd hm hb (continuousOn_const.integrableOn_compact (show IsCompact (tsupport f) from hf.2.1)) (by
    filter_upwards [ae_restrict_mem (isClosed_tsupport f).measurableSet] with x hxx
    have hh := ((differentiable_x hf hxx).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).hasDerivAt
    simpa only [zero_add,at_zero,sub_zero,smul_eq_mul] using hh.tendsto_slope_zero)
  refine HasDerivAt.differentiableAt (f':=∫ x in tsupport f, deriv (fun w => integrand f w x) 0) ?_
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [numeratorFull,zero_add,at_zero,integral_zero,sub_zero,smul_eq_mul,integral_const_mul] using hlim

def value0Full (f : ℝ → ℂ) : ℂ := -4 * deriv (numeratorFull f) 0

theorem on_supportFull (hf : FoldPairs.test f) (w : ℂ) :
    (∫ x in Ioi (0:ℝ), integrand f w x) = numeratorFull f w := by
  have hz (x : ℝ) (h : x ∉ tsupport f) : integrand f w x = 0 := by
    have h0 : f x = 0 := by
      by_contra hn
      exact h (subset_tsupport f hn)
    simp only [integrand,h0,mul_zero,zero_div]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hh => hz x
    (fun h => hh (hf.2.2 h)))).trans (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm

theorem numeratorFull_zero (f : ℝ → ℂ) : numeratorFull f 0 = 0 := by
  simp only [numeratorFull,at_zero,integral_zero]

theorem slope_numFull (hf : FoldPairs.test f) :
    Tendsto (fun t : ℂ => t⁻¹ * numeratorFull f (2*Complex.I*t)) (𝓝[≠] 0)
      (𝓝 (deriv (numeratorFull f) 0 * (2*Complex.I))) := by
  have ha : HasDerivAt (fun t : ℂ => 2*Complex.I*t) (2*Complex.I) 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).const_mul (2*Complex.I)
  have hd : HasDerivAt (numeratorFull f) (deriv (numeratorFull f) 0) (2*Complex.I*0) := by
    rw [mul_zero]; exact (differentiableFull hf).hasDerivAt
  simpa only [Function.comp_apply,zero_add,mul_zero,numeratorFull_zero,sub_zero,smul_eq_mul] using
    (hd.comp 0 ha).tendsto_slope_zero

theorem complex_zeroFull (hf : FoldPairs.test f) (v : ℂ) :
    Tendsto (transform false f v) (𝓝[≠] (0:ℂ)) (𝓝 (value0Full f)) := by
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hl := ((slope_numFull hf).div slope_den hp).const_mul (2*Real.pi*Complex.I)
  have hh (a : ℂ) : 2 * Real.pi * Complex.I * (a * (2 * Complex.I) / Real.pi) = -4 * a := by
    field_simp
    linear_combination 4*a*Complex.I_sq
  rw [hh] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  simp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ (inv_ne_zero hn),transform,ite_eq_right (by decide : ¬ false = true),ite_eq_right hn]
  change _ = _ / _ * (∫ x in Ioi (0:ℝ), integrand f (2*Complex.I*t) x)
  rw [on_supportFull hf]
  ring

theorem tendsto_zeroFull (hf : FoldPairs.test f) :
    Tendsto (Scalar208.kernel false f) (𝓝[>] (0:ℝ)) (𝓝 (value0Full f)) := by
  have hr : Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht using Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  refine ((complex_zeroFull hf 0).comp hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using real_transform false f 0 (Or.inl (ne_of_gt ht))

theorem actual_zeroFull (hf : FoldPairs.test f) :
    realLine false f 0 = value0Full f := by
  rw [realLine,ite_eq_left ⟨rfl,rfl⟩,(tendsto_zeroFull hf).limUnder_eq]


#print axioms actual_zeroFull
#print axioms complex_zeroFull
end FullTest
end GoldbachBelowTwo.Hydra051.Independent
