import RealProjection
import RealConstant
import A05Fricke
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.Independent
open Projective59 FoldPairs FoldPairs.ReadLine
variable {q : ℕ} [NeZero q] {k : ℝ}
open RealProjection

theorem real_line_continuous (i : IndexB q) (hk : 0 < k) (s : ℂ) :
    Continuous (fun x => Regular60.E i (upperLine k hk x) s) := by
  have h := (regular_N_continuous_upperLine i k hk).comp
    (continuous_id.prodMk (continuous_const (y := s)))
  exact h.div_const _

theorem real_coeff_bounded (i : IndexB q) (hk : 0 < k) (s : ℂ) :
    ∃ C : ℝ, ∀ d : ℤ, ‖RealProjection.coeff (Regular60.E i) d hk s‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (real_line_continuous i hk s).continuousOn
  refine ⟨C,fun d => ?_⟩
  unfold RealProjection.coeff
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C) ?_).trans (by simp)
  intro x hx
  rw [norm_mul, phase_norm, mul_one]
  rw [Set.uIoc_of_le zero_le_one] at hx
  exact hC x (Set.Ioc_subset_Icc_self hx)

def OrdinaryConstant (i : IndexB q) : Prop :=
  ∀ s : HalfPlane, ∃ p r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
    (∫ x in (0:ℝ)..1, Review205.heightSeries (seed i).val (upperLine k hk x) s) =
      dc s.val (1-s.val) p r k

theorem real_constant (i : IndexB q) (hh : OrdinaryConstant i)
    (t : ℝ) (ht : RealConstant.det (spectral t) ≠ 0) :
    ∃ p r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
      (∫ x in (0:ℝ)..1, Regular60.E i (upperLine k hk x) (spectral t)) =
        dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r k := by
  let N := fun (k : ℝ) (hk : 0 < k) => RealProjection.coeff (Regular60.N i) 0 hk
  have identity (k : ℝ) (hk : 0 < k) (s : ℂ) :
      N k hk s / Packet60.D q s = ∫ x in (0:ℝ)..1, Regular60.E i (upperLine k hk x) s := by
    unfold N
    rw [← RealProjection.div]
    simp [RealProjection.coeff,eAdd]
  have hQ : ∀ s : HalfPlane, ∃ p r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
      N k hk s.val / Packet60.D q s.val = dc s.val (1-s.val) p r k := by
    intro s
    obtain ⟨p,r,h⟩ := hh s
    refine ⟨p,r,fun k hk => ?_⟩
    rw [identity,← h k hk]
    exact intervalIntegral.integral_congr (fun x _ =>
      (Regular60.numerator i).choose_spec.2.2 (upperLine k hk x) s)
  obtain ⟨p,r,h⟩ := RealConstant.good_quotient N (fun _ hk => entire i 0 hk)
    (Packet60.D q) (fun _ hs => Packet60.D_ne q hs) hQ t ht
  exact ⟨p,r,fun k hk => (identity k hk (spectral t)).symm.trans (h k hk)⟩

#print axioms real_coeff_bounded
#print axioms real_constant
end GoldbachBelowTwo.Hydra051.Independent
