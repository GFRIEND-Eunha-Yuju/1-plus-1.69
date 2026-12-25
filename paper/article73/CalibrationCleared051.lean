import CalibrationCross051
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Local proof for Appendix R. The high integral transforms and the Mellin identities
    are supplied separately. No statement about numerical data at a pole is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
open Filter Set Topology
namespace GoldbachBelowTwo.Hydra051.Calibration.Split

/-- The two shifts are 1/2+ν, 1/2-ν. -/
def G (α β : ℂ) (x : ℝ) : ℂ :=
  Complex.Gamma ((x + α) / 2) * Complex.Gamma ((x + β) / 2)
def A (α β : ℂ) (x : ℝ) : ℂ := 2 * G α β (x+1) / G α β x

private theorem gamma_safe {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℝ Complex.Gamma z := by
  have h : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m hm
    change 0 < w.re at hw
    rw [hm] at hw
    simp at hw
    exact (not_lt_of_ge (Nat.cast_nonneg m : (0:ℝ) ≤ m)) hw
  exact (h.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)).restrictScalars

private theorem gstep {α : ℂ} {x : ℝ} (h : -α.re < x) :
    AnalyticAt ℝ (fun y : ℝ => Complex.Gamma ((y+α)/2)) x ∧ Complex.Gamma ((x+α)/2) ≠ 0 := by
  have pos : 0 < (((x:ℂ)+α)/2).re := by
    rw [Complex.div_ofNat_re,Complex.add_re,Complex.ofReal_re]; linarith
  have aff : AnalyticAt ℝ (fun y : ℝ => ((y:ℂ)+α)/2) x :=
    ((Complex.ofRealCLM.analyticAt x).fun_add (analyticAt_const (v:=α))).fun_div
      (analyticAt_const (v:=(2:ℂ))) (by norm_num)
  exact ⟨AnalyticAt.comp (f:=fun y : ℝ => ((y:ℂ)+α)/2) (x:=x) (gamma_safe pos) aff,
    Complex.Gamma_ne_zero_of_re_pos pos⟩

theorem ratio {α β : ℂ} {x : ℝ} (h : max (-α.re) (-β.re) < x) :
    AnalyticAt ℝ (A α β) x ∧ A α β x ≠ 0 := by
  have hx := max_lt_iff.mp h
  obtain ⟨a,p⟩ := gstep hx.1
  obtain ⟨b,q⟩ := gstep hx.2
  obtain ⟨c,r⟩ := gstep (α:=α) (x:=x+1) (by linarith [hx.1])
  obtain ⟨d,s⟩ := gstep (α:=β) (x:=x+1) (by linarith [hx.2])
  have e : AnalyticAt ℝ (fun t : ℝ => t+1) x := analyticAt_id.fun_add analyticAt_const
  have f : AnalyticAt ℝ (G α β) x := a.fun_mul b
  have g : AnalyticAt ℝ (G α β) (x+1) := c.fun_mul d
  have n : G α β x ≠ 0 := mul_ne_zero p q
  have gg : AnalyticAt ℝ (fun t : ℝ => G α β (t+1)) x :=
    AnalyticAt.comp (f:=fun t : ℝ => t+1) (x:=x) g e
  have gg₀ : G α β (x+1) ≠ 0 := mul_ne_zero r s
  have two : (2:ℂ) ≠ 0 := by norm_num
  unfold A
  exact ⟨((analyticAt_const (v:=(2:ℂ))).fun_mul gg).fun_div f n,
    div_ne_zero (mul_ne_zero two gg₀) n⟩

def factor (α : ℂ) (x : ℝ) : ℂ := (x:ℂ)^2 - α^2
def Q (α β : ℂ) (x : ℝ) : ℂ := factor α x * factor β x
def correction (α β p r : ℂ) (x : ℝ) : ℂ :=
  2*α*p*factor β x + 2*β*r*factor α x

def remainder (α β p r : ℂ) (x : ℝ) : ℂ :=
  p * (1/((x:ℂ)-α) - 1/((x:ℂ)+α)) + r * (1/((x:ℂ)-β) - 1/((x:ℂ)+β))

private theorem away {α : ℂ} {x : ℝ} (h : |α.re| < x) :
    (x:ℂ)-α ≠ 0 ∧ (x:ℂ)+α ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  constructor <;> intro e <;> have k := congrArg Complex.re e <;>
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.zero_re] at k <;> linarith

theorem clear {α β : ℂ} (p r : ℂ) :
    ∀ᶠ x : ℝ in atTop, Q α β x ≠ 0 ∧ Q α β x * remainder α β p r x = correction α β p r x := by
  filter_upwards [eventually_gt_atTop (max |α.re| |β.re|)] with x hx
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hx
  obtain ⟨a,b⟩ := away ha
  obtain ⟨c,d⟩ := away hb
  unfold Q remainder correction factor
  rw [sq_sub_sq,sq_sub_sq]
  constructor
  · exact mul_ne_zero (mul_ne_zero b a) (mul_ne_zero d c)
  · field_simp; ring

/-- The entire representative is a polynomial expression, *not* a totalized
    reciprocal multiplied by zero at the poles. -/
def val (α β p r : ℂ) (I J : ℝ → ℂ) (x : ℝ) : ℂ :=
  Q α β x * (I x + J (-x)) + correction α β p r x

def der (α β : ℂ) (K L : ℝ → ℂ) (x : ℝ) : ℂ := Q α β x * (K x - L (-x))

private theorem poly (α : ℂ) (x : ℝ) : AnalyticAt ℝ (factor α) x :=
  ((Complex.ofRealCLM.analyticAt x).fun_pow 2).fun_sub analyticAt_const

/-- The second ray need not have the same Dirichlet coefficients as the first.
    Only their common radial ratio is used. The scale B excludes Q. -/
theorem of_split {c a : ℕ → ℂ} {α β : ℂ} (p r : ℂ) {I J K L B : ℝ → ℂ} {M : ℝ}
    (ha : 0 < α.re) (hb : 0 < β.re)
    (hi : AnalyticOnNhd ℝ I univ) (hj : AnalyticOnNhd ℝ J univ)
    (hk : AnalyticOnNhd ℝ K univ) (hl : AnalyticOnNhd ℝ L univ)
    (hg : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ C * (n:ℝ)^M)
    (hw : ∀ i : ℕ, ∃ w : ℂ, w ≠ 0 ∧ a (i+1) = w * c i)
    (h : ∀ᶠ x : ℝ in atTop,
      K x - L (-x) = A α β x * (I x + J (-x) + remainder α β p r x) ∧
      L x - K (-x) = A α β x * (J x + I (-x) + remainder α β p r x) ∧
      B x ≠ 0 ∧ I x + J (-x) + remainder α β p r x = B x * LSeries a x) : RayExpansion c := by
  have h0 : max (-α.re) (-β.re) < 0 := max_lt (neg_neg_of_pos ha) (neg_neg_of_pos hb)
  have t (x : ℝ) : AnalyticAt ℝ (Q α β) x := (poly α x).fun_mul (poly β x)
  have nx (x : ℝ) : AnalyticAt ℝ (fun y : ℝ => -y) x := analyticAt_id.neg
  have e := clear (α:=α) (β:=β) p r
  refine ⟨a,val α β p r I J,der α β K L,A α β,fun x => Q α β x * B x,_,h0,?_,?_,
    fun _ hx => (ratio hx).1,(ratio h0).2,?_,?_,?_,?_,hw⟩
  · intro x _
    have v : AnalyticAt ℝ (correction α β p r) x :=
      (analyticAt_const.fun_mul (poly β x)).fun_add (analyticAt_const.fun_mul (poly α x))
    exact ((t x).fun_mul ((hi x trivial).fun_add ((hj (-x) trivial).comp (nx x)))).fun_add v
  · intro x _
    exact (t x).fun_mul ((hk x trivial).fun_sub ((hl (-x) trivial).comp (nx x)))
  · filter_upwards [h,e] with x hx ex
    unfold val der
    rw [hx.1,← ex.2]; ring
  · filter_upwards [h,e] with x hx ex
    have f (z : ℂ) : factor z (-x) = factor z x := by simp [factor]
    have q : Q α β (-x) = Q α β x := by simp only [Q,f]
    have u : correction α β p r (-x) = correction α β p r x := by simp only [correction,f]
    unfold val der
    rw [neg_neg,q,u,← ex.2,← neg_mul,← neg_sub, hx.2.1]; ring
  · refine (LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow hg).trans_lt ?_
    simpa only [EReal.coe_add,EReal.coe_one] using EReal.coe_lt_top (M+1)
  · filter_upwards [h,e] with x hx ex
    refine ⟨mul_ne_zero ex.1 hx.2.2.1,?_⟩
    unfold val
    rw [← ex.2, mul_assoc,← hx.2.2.2]; ring

#print axioms ratio
#print axioms clear
#print axioms of_split
end GoldbachBelowTwo.Hydra051.Calibration.Split
