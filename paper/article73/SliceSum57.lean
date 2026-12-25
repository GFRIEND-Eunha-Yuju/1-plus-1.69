import Vertical57
import HorizontalBessel57
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! R57. Bessel on each horizontal slice after enlarging the nonnegative
vertical energies. The moving strips may overlap arbitrarily. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open MeasureTheory Set GoldbachBelowTwo.V7Port.Spectral

namespace GoldbachBelowTwo.Hydra051.SliceSum57

variable {L U : ℝ}

/-- Horizontal Fourier coefficient in the project's additive convention. -/
def hor (F : ℝ → ℝ → ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, F y x * eAdd (-(n : ℝ) * x)

/-- Clamp both coordinates only for the continuity argument. In particular,
the original integrand need not be continuous below the positive lower edge. -/
private theorem continuousOn_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : ℝ → ℝ → E} (hLU : L ≤ U)
    (hG : ContinuousOn (Function.uncurry G) (Icc L U ×ˢ Icc 0 1)) :
    ContinuousOn (fun y => ∫ x in (0 : ℝ)..1, G y x) (Icc L U) := by
  let p : ℝ × ℝ → ℝ × ℝ := fun z => (max L (min U z.1), max 0 (min 1 z.2))
  have hp : Continuous p := by unfold p; fun_prop
  have hm : MapsTo p univ (Icc L U ×ˢ Icc 0 1) := fun z _ =>
    ⟨⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let B : ℝ → ℝ → E := fun y x => Function.uncurry G (p (y, x))
  have hB : Continuous (Function.uncurry B) :=
    continuousOn_univ.mp (hG.comp hp.continuousOn hm)
  have hi : Continuous (fun y => ∫ x in (0 : ℝ)..1, B y x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hB 0 1
  refine hi.continuousOn.congr ?_
  intro y hy
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  simp only [B, p, Function.uncurry, min_eq_right hy.2, max_eq_right hy.1,
    min_eq_right hx.2, max_eq_right hx.1]

theorem hor_continuousOn {F : ℝ → ℝ → ℂ} (hLU : L ≤ U)
    (hF : ContinuousOn (Function.uncurry F) (Icc L U ×ˢ Icc 0 1)) (n : ℕ) :
    ContinuousOn (hor F n) (Icc L U) := by
  have he : Continuous (fun z : ℝ × ℝ => eAdd (-(n : ℝ) * z.2)) := by
    unfold eAdd; fun_prop
  exact continuousOn_slice (G := fun y x => F y x * eAdd (-(n : ℝ) * x)) hLU
    (hF.mul he.continuousOn)

/-- Each frequency costs its own strip energy. Enlarge to the common interval
before summing so the horizontal Bessel bound is used just once per height. -/
theorem slice_sum (F : ℝ → ℝ → ℂ) (s : Finset ℕ) (t : ℕ → ℝ)
    (hL : 0 < L) (hLU : L ≤ U)
    (hF : ContinuousOn (Function.uncurry F) (Icc L U ×ˢ Icc 0 1))
    (hrow : ∀ y ∈ Icc L U, Continuous (F y))
    (ht : ∀ n ∈ s, 0 < t n ∧ L ≤ 1 / t n ∧ 2 / t n ≤ U) :
    (∑ n ∈ s, ‖∫ v in (1 : ℝ)..2,
      (hor F n (v / t n) / (Real.sqrt (v / t n) : ℂ)) / (v : ℂ)‖ ^ 2) ≤
      ∫ y in L..U, (∫ x in (0 : ℝ)..1, ‖F y x‖ ^ 2) / y ^ 2 := by
  let g (n : ℕ) (y : ℝ) := ‖hor F n y‖ ^ 2 / y ^ 2
  have hne : ∀ y ∈ Icc L U, y ^ 2 ≠ 0 :=
    fun _ hy => pow_ne_zero 2 (hL.trans_le hy.1).ne'
  have hc := hor_continuousOn hLU hF
  have hi : ∀ n ∈ s, IntervalIntegrable (g n) volume L U := by
    intro n _
    exact (((hc n).norm.pow 2).div (continuousOn_id.pow 2) hne).intervalIntegrable_of_Icc hLU
  have hr : ContinuousOn (fun y => ∫ x in (0 : ℝ)..1, ‖F y x‖ ^ 2) (Icc L U) := by
    refine continuousOn_slice (G := fun y x => ‖F y x‖ ^ 2) hLU ?_
    simp only [sq]
    exact hF.norm.mul hF.norm
  calc
    _ ≤ ∑ n ∈ s, ∫ y in L..U, g n y := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨htn, ha, hb⟩ := ht n hn
      refine (Vertical57.vertical_one htn (hor F n)
        ((hc n).mono (Icc_subset_Icc ha hb))).trans ?_
      have hab : 1 / t n ≤ 2 / t n := div_le_div_of_nonneg_right (by norm_num) htn.le
      exact intervalIntegral.integral_mono_interval ha hab hb
        (Filter.Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (hi n hn)
    _ = ∫ y in L..U, ∑ n ∈ s, g n y := (intervalIntegral.integral_finsetSum hi).symm
    _ ≤ _ := by
      have hs : IntervalIntegrable (fun y => ∑ n ∈ s, g n y) volume L U := by
        convert IntervalIntegrable.sum s hi using 1
        ext y
        simp only [Finset.sum_apply]
      refine intervalIntegral.integral_mono_on hLU hs
        ((hr.div (continuousOn_id.pow 2) hne).intervalIntegrable_of_Icc hLU) ?_
      intro y hy
      dsimp only [g]
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right
        (HorizontalBessel57.horizontal_bessel (hrow y hy) s) (sq_nonneg _)

#check slice_sum
#print axioms slice_sum

end GoldbachBelowTwo.Hydra051.SliceSum57
