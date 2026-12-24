import EKReadLine051
/-! At fixed t use a Fourier expansion only on the actual generating functions.
    The same horizontal moments give all negative coordinates, including on
    linear dependencies in the span. No independence of Eisenstein rows. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open MeasureTheory GoldbachBelowTwo.V7Port.Spectral Review208
namespace GoldbachBelowTwo.Hydra051.FoldPairs.ReadLine
open EKBlock RaySum

/-- Coefficient of sqrt(y) K_it in the Fourier series, not a spectral weight. -/
def mode (t : ℝ) (w : ℍ → ℂ) (b : Bool) (k : ℕ) : ℂ :=
  2 * measureFactor t * readAt 1 t (Review101.idx b k) w

def term (t : ℝ) (w : ℍ → ℂ) (y : ℍ) (i : ℕ) : ℂ :=
  mode t w false (i+1) * chartKernel 1 (besselK ((t:ℂ)*Complex.I)) y (i+1) +
  mode t w true (i+1) * chartKernel (-1) (besselK ((t:ℂ)*Complex.I)) y (i+1)

/-- A two-sided expansion on one function at one spectral parameter. -/
def Full (z : ℕ) (t : ℝ) (w : ℍ → ℂ) : Prop :=
  (∀ y : ℍ, w (rayGamma z • y) = w y) ∧
  (∀ y : ℍ, DifferentiableAt ℝ (↑ₕ w) (y : ℂ)) ∧
  ∃ (p r : ℂ) (C : ℝ),
    (∀ y : ℍ, HasSum (term t w y)
      (w y - dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r y.im)) ∧
    ∀ i : ℕ, i ≠ 0 → ‖mode t w false i‖ ≤ C * (i:ℝ)

variable {z : ℕ} {t : ℝ} {f g : ℍ → ℂ}

private theorem mode_add (hf : Continuous (fun x => f (pt 1 t x)))
    (hg : Continuous (fun x => g (pt 1 t x))) (b : Bool) (i : ℕ) :
    mode t (f + g) b i = mode t f b i + mode t g b i := by
  let d := Review101.idx b i
  have hi (u : ℍ → ℂ) (hu : Continuous (fun x => u (pt 1 t x))) :
      IntegrableOn (fun x => u (pt 1 t x) * eAdd (-(d:ℝ)*x)) (Set.Ioc (0:ℝ) 1) volume := by
    apply (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mp
    refine Continuous.integrableOn_Icc (hu.mul ?_)
    unfold eAdd
    fun_prop
  simp only [mode, readAt, moment, Pi.add_apply, add_mul, integral_add (hi f hf) (hi g hg),
    add_div, mul_add, d]

private theorem mode_smul (a : ℂ) (b : Bool) (i : ℕ) :
    mode t (a • f) b i = a * mode t f b i := by
  simp only [mode, readAt, moment, Pi.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul, mul_div_assoc]
  ring

theorem Full.span {S : Set (ℍ → ℂ)} (hc : ∀ w ∈ S, Continuous (fun x => w (pt 1 t x)))
    (hf : ∀ w ∈ S, Full z t w) (w : Submodule.span ℂ S) : Full z t w.val := by
  have all : ∀ v ∈ Submodule.span ℂ S, Full z t v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact hf v hv
    | zero =>
      refine ⟨fun _ => rfl, fun _ => differentiableAt_const _, 0,0,0,?_,?_⟩
      · intro y
        have hz : term t 0 y = (fun _ : ℕ => (0:ℂ)) := by
          funext i; simp [term, mode, readAt, moment]
        rw [hz]; simp only [dc, Pi.zero_apply, zero_mul, add_zero, sub_zero]
        exact hasSum_zero
      · intro i _; simp [mode, readAt, moment]
    | add f g fm gm f1 g1 =>
      obtain ⟨fi,fd,p,r,C,fs,fc⟩ := f1
      obtain ⟨gi,gd,u,v,D,gs,gc⟩ := g1
      have ma := mode_add (f := f) (g := g) (on_span hc ⟨f,fm⟩) (on_span hc ⟨g,gm⟩)
      refine ⟨fun y => by simp only [Pi.add_apply, fi y, gi y],
        fun y => (fd y).add (gd y), p+u,r+v,C+D,?_,?_⟩
      · intro y
        have h := (fs y).add (gs y)
        rw [show (f+g) y - dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) (p+u) (r+v) y.im =
          (f y - dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r y.im) +
          (g y - dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) u v y.im) by
          simp only [Pi.add_apply, dc]; ring]
        refine h.congr_fun fun i => ?_
        simp only [term, ma]; ring
      · intro i hi
        rw [ma, add_mul]; exact (norm_add_le _ _).trans (add_le_add (fc i hi) (gc i hi))
    | smul a f fm f1 =>
      obtain ⟨fi,fd,p,r,C,fs,fc⟩ := f1
      refine ⟨fun y => by simp only [Pi.smul_apply, fi y],
        fun y => (differentiableAt_const a).mul (fd y), a*p,a*r,‖a‖*C,?_,?_⟩
      · intro y
        rw [show (a • f) y - dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) (a*p) (a*r) y.im =
          a * (f y - dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r y.im) by
          simp only [Pi.smul_apply, smul_eq_mul, dc]; ring]
        refine ((fs y).mul_left a).congr_fun fun i => ?_
        simp only [term, mode_smul]; ring
      · intro i hi
        rw [mode_smul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (fc i hi) (norm_nonneg _)
  exact all _ w.property

/-- On the common negative kernel all terms with phase -n vanish.
    This step makes no assumption on the row labels or their relations. -/
theorem Full.ray (hf : Full z t f)
    (neg : ∀ j, readAt 1 t (Review101.idx true (j+1)) f = 0) : ContRay z t f := by
  obtain ⟨fi,fd,p,r,C,fs,fc⟩ := hf
  refine ⟨fi,fd,mode t f false,p,r,1/2,C,?_,?_⟩
  · intro y
    refine (fs y).congr_fun fun i => ?_
    simp only [term, mode, neg i, mul_zero, zero_mul, add_zero]
  · intro i hi
    rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num, Real.rpow_one]
    exact fc i hi

#print axioms Full.span
#print axioms Full.ray
end GoldbachBelowTwo.Hydra051.FoldPairs.ReadLine
