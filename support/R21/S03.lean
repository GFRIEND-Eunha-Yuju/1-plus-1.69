import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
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
namespace R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Cell03

open FourierTransform

/-- A common interval of support suffices for smooth dependence on the parameter. -/
theorem contDiff_integral_half {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : H → ℝ → ℂ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) (fun z : H × ℝ => g z.1 z.2))
    (hz : ∀ x t, 1 / 2 ≤ |t| → g x t = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ t : ℝ, g x t) := by
  let K := Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hK : IsCompact K := isCompact_Icc
  have heq : (fun x => ∫ t in K, g x t) = (fun x => ∫ t : ℝ, g x t) := by
    funext x
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    exact hz x t (le_of_not_gt fun h => ht (abs_le.mp h.le))
  rw [← heq]
  exact ContDiff.parametric_integral (μ := volume) (f := g) hK
    (Subset.rfl) hK.measure_lt_top.ne hg

/-- Smoothness in the first variable of a fixed Fourier coefficient. -/
theorem contDiff_fourier_coeff (f : ℝ → ℝ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => f z.1 z.2))
    (hz : ∀ x t, 1 / 2 ≤ |t| → f x t = 0) (l : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => 𝓕 (f x) (l : ℝ)) := by
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  refine contDiff_integral_half (fun x t =>
    Complex.exp (↑(-2 * Real.pi * t * (l : ℝ)) * Complex.I) * f x t) ?_ ?_
  · have hp : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => -2 * Real.pi * z.2 * (l : ℝ)) :=
      (contDiff_const.mul contDiff_snd).mul contDiff_const
    exact ((Complex.ofRealCLM.contDiff.comp hp).mul contDiff_const).cexp.mul hf
  · intro x t ht
    rw [hz x t ht, mul_zero]

#print axioms contDiff_integral_half
#print axioms contDiff_fourier_coeff

end Cell03
end R21
end GoldbachBelowTwo.Hydra051.Independent
