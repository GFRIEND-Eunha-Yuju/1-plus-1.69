import RealCut68
import EKRowGrowth051
/-! A row remembers its wave, including both zero-mode coefficients. Negative
    windows now determine the whole weighted wave, not only its coefficients
    at infinity. The row types, positive growth exponents and DC terms may differ. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical ComplexConjugate UpperHalfPlane MatrixGroups
open Filter MeasureTheory GoldbachBelowTwo.V7Port.Spectral Audit236 Review208
open Review207.Budget.Fold.Journal (spec)
open Review200.PrintedRaw (poly)
namespace GoldbachBelowTwo.Hydra051.RealCut68
open FoldPairs FoldPairs.RaySum FoldPairs.EKBlock FoldPairs.ReadLine
variable {z h : ℕ} {x t : ℝ} {a : ℤ → ℂ} {w : ℍ → ℂ}

def Live (z : ℕ) (x : ℝ) (a : ℤ → ℂ) (w : ℍ → ℂ) : Prop :=
  PosPower a ∧ ∃ p r : ℂ,
    (∀ y : ℍ, w (rayGamma z • y) = w y) ∧
    (∀ y : ℍ, DifferentiableAt ℝ (↑ₕ w) (y : ℂ)) ∧
    Sym150 x a (fun v ↦ w v - dc (rayAlpha x) (rayBeta x) p r v.im)

theorem Live.forget (g : Live z x a w) : ContWRow z x a := ⟨g.1, w, g.2⟩

theorem Live.silent (g : Live z x a w) (hz : 0 < z) (hx : 0 < x)
    (neg : ∀ j, a (Review101.idx true (j+1)) = 0) : w = 0 := by
  obtain ⟨⟨M, bound⟩, p, r, inv, diff, hs⟩ := g
  have ch : Chart 1 (fun n ↦ 2 * (Real.sqrt (n : ℝ) : ℂ) * a (n : ℤ))
      (besselK (Complex.I * spec x)) (rayAlpha x) (rayBeta x) p r w := by
    intro v
    simpa only [dc, zero_mul, add_zero, sub_zero] using
      chart_of_sym_neg_zero hx hs neg (rayAlpha x) (rayBeta x) v
  have hor := fun ε : ℝ ↦ ch.horizontal_of_ray hz ε (fun _ _ ↦ diff _)
    (fun _ _ ↦ weighted_chart hx hs _)
  have hab := bound.twists z (show M+1 < M+2 by linarith)
  exact zero_of_bessel_chart hx ch (hor 1) (hor (-1)) hab.1 inv diff

/-- Keep the two coordinates together under all finite linear combinations. -/
private def graph (z : ℕ) (x : ℝ) : Submodule ℂ ((ℤ → ℂ) × (ℍ → ℂ)) where
  carrier := {u | Live z x u.1 u.2}
  zero_mem' := by
    refine ⟨⟨0, 0, by simp⟩, 0, 0, fun _ ↦ rfl, ?_, ?_⟩
    · intro y
      change DifferentiableAt ℝ (fun _ : ℂ ↦ (0 : ℂ)) _
      exact differentiableAt_const _
    · intro y hy u
      simp [dc, poly, mode150]
  add_mem' := by
    rintro ⟨a,w⟩ ⟨b,v⟩ ⟨⟨M, ha⟩, p, r, iw, dw, sw⟩ ⟨⟨N, hb⟩, q, s, iv, dv, sv⟩
    change Live z x (a+b) (w+v)
    obtain ⟨C, hC⟩ := ha.mono (le_max_left M N)
    obtain ⟨D, hD⟩ := hb.mono (le_max_right M N)
    refine ⟨⟨max M N, C+D, fun n hn ↦ ?_⟩, p+q, r+s, ?_,
      fun y ↦ (dw y).add (dv y), ?_⟩
    · rw [Pi.add_apply, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hC n hn) (hD n hn))
    · intro y; exact congrArg₂ (· + ·) (iw y) (iv y)
    · have h (y : ℍ) : (w+v) y - dc (rayAlpha x) (rayBeta x) (p+q) (r+s) y.im =
          (w y - dc (rayAlpha x) (rayBeta x) p r y.im) +
          (v y - dc (rayAlpha x) (rayBeta x) q s y.im) := by
        simp only [dc, Pi.add_apply]; ring
      intro y hy u
      have e (m : ℤ) : mode150 x (a+b) y m = mode150 x a y m + mode150 x b y m := by
        by_cases hm : m = 0 <;> simp [mode150, hm, add_mul]
      simpa only [h, poly, zero_add, e, add_mul, Finset.sum_add_distrib]
        using (sw y hy u).add (sv y hy u)
  smul_mem' := by
    rintro c ⟨a,w⟩ ⟨⟨M, C, hC⟩, p, r, iw, dw, sw⟩
    change Live z x (c • a) (c • w)
    refine ⟨⟨M, ‖c‖*C, fun n hn ↦ ?_⟩, c*p, c*r, ?_,
      fun y ↦ (dw y).const_smul c, ?_⟩
    · rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC n hn) (norm_nonneg c)
    · intro y; exact congrArg (c • ·) (iw y)
    · have h (y : ℍ) : (c • w) y - dc (rayAlpha x) (rayBeta x) (c*p) (c*r) y.im =
          c * (w y - dc (rayAlpha x) (rayBeta x) p r y.im) := by
        simp only [dc, Pi.smul_apply, smul_eq_mul]; ring
      intro y hy u
      have e (m : ℤ) : mode150 x (c • a) y m = c * mode150 x a y m := by
        by_cases hm : m = 0 <;> simp [mode150, hm, mul_assoc]
      simpa only [h, poly, zero_add, e, Finset.mul_sum, mul_assoc]
        using (sw y hy u).const_mul c

variable {T F : Maa} {X Y : Type} [Fintype X] [Fintype Y]
    {r : ℝ → X → ℤ → ℂ} {s : ℝ → Y → ℤ → ℂ}
    {U : ℝ → X → ℍ → ℂ} {V : ℝ → Y → ℍ → ℂ}

def right (U : ℝ → X → ℍ → ℂ) (c : SL2R) (d : ℤ) (t : ℝ) (i : X) : ℂ :=
  readAt c t d (U t i)

theorem scale_ne (t : ℝ) {d : ℤ} (hd : d ≠ 0) : contScale t d ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd)) (Real.cosh_pos _))).ne'

private def observeLive (z : ℕ) (t : ℝ) (c : SL2R) (d : ℤ) :
    Module.Dual ℂ (graph z (1/4+t^2)) where
  toFun u := readAt c t d u.val.2
  map_add' u v := by
    have hi (g : graph z (1/4+t^2)) : IntegrableOn
        (fun a => g.val.2 (pt c t a) * eAdd (-(d:ℝ)*a)) (Set.Ioc (0:ℝ) 1) volume := by
      have gl : Live z (1/4+t^2) g.val.1 g.val.2 := g.property
      obtain ⟨_,_,_,_,dif,_⟩ := gl
      apply (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mp
      refine Continuous.integrableOn_Icc ((Row32.horizontal_cont dif c t).mul ?_)
      unfold eAdd
      fun_prop
    simp only [readAt, moment, Submodule.coe_add, Prod.snd_add, Pi.add_apply, add_mul,
      integral_add (hi u) (hi v), add_div]
  map_smul' a u := by
    change readAt c t d (a • u.val.2) = a * readAt c t d u.val.2
    simp only [readAt, moment, Pi.smul_apply,
      smul_eq_mul, mul_assoc, integral_const_mul, mul_div_assoc]

private def minusLive (z : ℕ) (t : ℝ) (j : ℕ) : Module.Dual ℂ (graph z (1/4+t^2)) where
  toFun u := let d := Review101.idx true (j+1); contScale t d * u.val.1 d
  map_add' u v := by simp [mul_add]
  map_smul' a u := by simp [mul_left_comm]

/-- A single conull set works for all charts and all integer right readings.
    No comparison at a mixed cusp and no extra spectral-window assumption. -/
theorem allCharts (hz : 0 < z)
    (cmp : Windows T F h (fun j => densityII h r (Review101.idx true (j+1)))
      (fun j => densityII h s (Review101.idx true (j+1))))
    (rows : ∀ᵐ t : ℝ, 0 < t → (∀ i, Live z (1/4+t^2) (r t i) (U t i)) ∧
      (∀ i, Live z (1/4+t^2) (s t i) (V t i))) :
    ∀ᵐ t ∂plusMeasure, ∀ (c : SL2R) (d : ℤ),
      product (wCol r h) (right U c d) t = product (wCol s h) (right V c d) t := by
  filter_upwards [cmp.continuous_all,(ae_restrict_iff' measurableSet_Ioi).mpr rows] with t he hr
  let W := graph z (1/4+t^2)
  let u : X → W := fun i => ⟨(r t i,U t i),hr.1 i⟩
  let v : Y → W := fun i => ⟨(s t i,V t i),hr.2 i⟩
  intro c d
  refine contII_kernel u v (wCol r h t) (wCol s h t) (observeLive z t c d) (minusLive z t) ?_ he
  intro w hw
  have g : Live z (1/4+t^2) w.val.1 w.val.2 := w.property
  have zero := g.silent hz (by positivity) (fun j =>
    (mul_eq_zero.mp (show contScale t (Review101.idx true (j+1)) *
      w.val.1 (Review101.idx true (j+1)) = 0 from hw j)).resolve_left
        (scale_ne t (Z216.Fold.Print.T17.idx_ne true (Nat.succ_pos j))))
  change readAt c t d w.val.2 = 0
  simp [zero,readAt,moment]

#print axioms Live.silent
#print axioms allCharts
end GoldbachBelowTwo.Hydra051.RealCut68
