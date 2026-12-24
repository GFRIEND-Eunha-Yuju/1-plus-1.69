import OnlyValue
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

open GoldbachBelowTwo.Hydra051
namespace R6

/-- Complex radial kernels, using the invariant variable cosh d. -/
def Profile (p : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ p ∧ ∃ R : ℝ, 0 < R ∧ ∀ t, Real.cosh R ≤ t → p t = 0

def weight (r t : ℝ) : ℝ :=
  Real.smoothTransition ((Real.cosh r - t) / (Real.cosh r - 1))

def bump (r t : ℝ) : ℂ := weight r t

def K (p : ℝ → ℂ) (z w : ℍ) : ℂ := p (Real.cosh (dist z w))

def act (p : ℝ → ℂ) (v : ℍ → ℂ) (z : ℍ) : ℂ := ∫ w, K p z w * v w

/-- Hyperbolic Laplacian with the project's sign convention. -/
def radial (p : ℝ → ℂ) (t : ℝ) : ℂ :=
  -((t:ℂ)^2-1) * deriv (deriv p) t - (2*(t:ℂ)) * deriv p t

theorem cosh_order {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  simpa only [Real.cosh_le_cosh,abs_of_nonneg hx,abs_of_nonneg (hx.trans hxy)] using hxy

theorem radial_profile {p : ℝ → ℂ} (hp : Profile p) : Profile (radial p) := by
  obtain ⟨smooth,R,hR,h⟩ := hp
  have hd : ContDiff ℝ ∞ (deriv p) := ContDiff.deriv' (n:=∞) (by simpa using smooth)
  have hdd : ContDiff ℝ ∞ (deriv (deriv p)) := ContDiff.deriv' (n:=∞) (by simpa using hd)
  refine ⟨?_,R+1,by positivity,?_⟩
  · unfold radial
    have hc : ContDiff ℝ ∞ (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
    exact ((((hc.pow 2).sub contDiff_const).neg).mul hdd).sub
      ((contDiff_const.mul hc).mul hd)
  · intro t ht
    have lt : Real.cosh R < Real.cosh (R+1) := by
      rw [Real.cosh_lt_cosh, abs_of_pos hR,abs_of_pos (show 0 < R+1 by positivity)]
      linarith
    have eq : p =ᶠ[𝓝 t] (fun _ => 0) :=
      (eventually_gt_nhds (lt.trans_le ht)).mono fun x hx => h x hx.le
    unfold radial
    rw [eq.deriv_eq,eq.deriv.deriv_eq]
    simp

theorem weight_one {r : ℝ} (hr : 0 < r) : weight r 1 = 1 := by
  have h : 1 < Real.cosh r := Real.one_lt_cosh.mpr hr.ne'
  exact Real.smoothTransition.one_of_one_le (by rw [div_self (sub_pos.mpr h).ne'])

theorem weight_zero {r t : ℝ} (hr : 0 < r) (ht : Real.cosh r ≤ t) :
    weight r t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) (sub_nonneg.mpr (Real.one_lt_cosh.mpr hr.ne').le))

theorem weight_smooth (r : ℝ) : ContDiff ℝ ∞ (weight r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem bump_profile {r : ℝ} (hr : 0 < r) : Profile (bump r) :=
  ⟨Complex.ofRealCLM.contDiff.comp (weight_smooth r),r,hr,fun t ht => by
    simp [bump,weight_zero hr ht]⟩

theorem rad_sup {E : Type} [Zero E] [TopologicalSpace E] {p : ℝ → E}
    {R : ℝ} (hr : 0 < R) (h : ∀ t, Real.cosh R ≤ t → p t = 0) (z : ℍ) :
    HasCompactSupport (fun w : ℍ => p (Real.cosh (dist z w))) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z R) ?_
  intro w hw
  rw [Metric.mem_closedBall,dist_comm]
  by_contra! he
  exact hw (h _ (cosh_order hr.le he.le))

theorem mass_pos [Measure.IsOpenPosMeasure (volume : Measure ℍ)]
    {r : ℝ} (hr : 0 < r) (z : ℍ) :
    0 < ∫ w, weight r (Real.cosh (dist z w)) := by
  have cont : Continuous (fun w : ℍ => weight r (Real.cosh (dist z w))) :=
    (weight_smooth r).continuous.comp (by fun_prop)
  exact cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (rad_sup hr (fun _ => weight_zero hr) z) (fun _ => Real.smoothTransition.nonneg _)
    (x:=z) (by simp [weight_one hr])

theorem int_K {p : ℝ → ℂ} (hp : Profile p) (z : ℍ) {v : ℍ → ℂ} (hv : Continuous v) :
    Integrable (fun w => K p z w * v w) := by
  obtain ⟨sm,R,hR,h⟩ := hp
  have hc : Continuous (K p z) := sm.continuous.comp (by fun_prop)
  exact (hc.mul hv).integrable_of_hasCompactSupport ((rad_sup hR h z).mul_right)

theorem area_finite {q : ℕ} (hq : 1 ≤ q) : IsFiniteMeasure (areaAt q) := by
  have n : Nice (fun _ : ℍ => (1:ℂ)) := ⟨continuous_const,1,fun _ => by simp⟩
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℂ) ≠ 0)).mp
  simpa using PairArea58.int hq n n

#print axioms radial_profile
#print axioms area_finite
end R6
end GoldbachBelowTwo.Hydra051.Independent
