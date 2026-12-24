import Page151
import B1Reduction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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
namespace B1
open BesselPort214.Ord.T17Paper Audit235 T24Projection
open EKLimit
def energy (g : ℝ → ℝ) (x : ℝ) := ‖(g x : ℂ)/(x : ℂ)‖^2
def Small (g : ℝ → ℝ) (w : ℝ) : Prop :=
  IntegrableOn (energy g) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), energy g x) ≤ w^2

/-- Arbitrary finite-energy real input. No support, scale or derivatives. -/
theorem k_energy {g : ℝ → ℝ} {w : ℝ} (hw : 0 < w) (e : Small g w) (t : ℝ) :
    T24Projection.scalar true g t ≤ 4 * (Real.pi^2/4 + 1) * w := by
  obtain ⟨hi,he⟩ := kernel_l2 t
  let v := fun x : ℝ => (g x : ℂ)/(x:ℂ)
  have h : ‖∫ x in Ioi (0:ℝ), tailKernel t x * v x‖ ≤
      (w^2 * (∫ x in Ioi (0:ℝ), ‖tailKernel t x‖^2) +
        (∫ x in Ioi (0:ℝ), energy g x)) / (2*w) := by
    rw [← integral_const_mul, ← integral_add (hi.const_mul _) e.1, ← integral_div]
    refine norm_integral_le_of_norm_le (((hi.const_mul _).add e.1).div_const _)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul,le_div_iff₀ (by positivity)]
    change ‖tailKernel t x‖ * ‖v x‖ * (2*w) ≤ w^2 * ‖tailKernel t x‖^2 + ‖v x‖^2
    nlinarith only [sq_nonneg (w * ‖tailKernel t x‖ - ‖v x‖)]
  have id : checkK (Complex.ofRealCLM ∘ g) t =
      8 * ∫ x in Ioi (0:ℝ), tailKernel t x * v x := by
    unfold checkK
    rw [← integral_const_mul, ← integral_const_mul (8:ℂ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [v, tailKernel_complex, Function.comp_apply, Complex.ofRealCLM_apply]
    ring
  refine (signed_le true g t).trans ?_
  rw [BesselPort214.Ord.T17Paper.formula_zero]
  change ‖checkK (Complex.ofRealCLM ∘ g) t‖ ≤ _
  rw [id,norm_mul,show ‖(8:ℂ)‖ = (8:ℝ) by simp]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [e.2,mul_le_mul_of_nonneg_left he (sq_nonneg w)]

/-- At both scales the K estimate is needed only above the energy threshold. -/
def HighEnergy : Prop :=
  ∀ b : Bool, ∃ S G H C L R A : ℝ, 0 < S ∧ 0 < R ∧ 0 < A ∧
    (∀ X : ℝ, 0 < X → ∀ g, RealTest X (X/S) g → ∀ r : ℚ, 0 < (r:ℝ) →
      G * max X 1 < (r:ℝ) →
      (b = true → ¬ Small g ((X/(X/S))^2 * T24Projection.D X r)) →
      T24Projection.scalar b g r ≤ H * (X/(X/S))^2 * T24Projection.D X r) ∧
    (∀ X : ℝ, 0 < X → ∀ n : ℕ, C < (2:ℝ)^n →
      ∀ g, RealTest X (X/2^n) g → ∀ r : ℚ, 0 < (r:ℝ) →
      (b = true → R * Real.sqrt X * (1+|Real.log (X/2^n)|) < 1+X/2^n) →
      ((r:ℝ) ≤ G * max X 1 ∨
        A * T24Projection.W (X/2^n) < (X/(X/2^n))^2 * T24Projection.D X r) →
      (b = true → ¬ Small g (T24Projection.W (X/2^n))) →
      T24Projection.scalar b g r ≤ L * T24Projection.W (X/2^n))

theorem energy_samples (h : HighEnergy) : Samples := by
  intro b
  obtain ⟨S,G,H,C,L,R,A,hs,hr,ha,q,m⟩ := h b
  let B := 4 * (Real.pi^2/4+1)
  refine ⟨S,G,max H B,C,max L B,R,A,hs,hr,ha,?_,?_⟩
  · intro X hx g hg r ht hgt
    have hw : 0 < (X/(X/S))^2 * T24Projection.D X r := by unfold T24Projection.D; positivity
    rw [mul_assoc]
    by_cases he : b = true → ¬ Small g ((X/(X/S))^2 * T24Projection.D X r)
    · have hq := q X hx g hg r ht hgt he
      rw [mul_assoc] at hq
      exact hq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le)
    push Not at he
    obtain ⟨rfl,he⟩ := he
    exact (k_energy hw he r).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le)
  · intro X hx n hn g hg r ht hk hc
    have hw : 0 < T24Projection.W (X/2^n) := by unfold T24Projection.W; positivity
    by_cases he : b = true → ¬ Small g (T24Projection.W (X/2^n))
    · exact (m X hx n hn g hg r ht hk hc he).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le)
    push Not at he
    obtain ⟨rfl,he⟩ := he
    exact (k_energy hw he r).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le)

theorem energy_topa (u : HighEnergy) : Topa24 := topa_of_samples (energy_samples u)

theorem energy_strict (u : HighEnergy) (p : Article4.T17p151) (s : P39.Selected39)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) : StrictPair.pairs :=
  strict (energy_samples u) p s r m h g k
end B1
end GoldbachBelowTwo.Hydra051.Independent
