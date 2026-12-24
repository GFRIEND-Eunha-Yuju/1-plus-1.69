import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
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
namespace R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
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
namespace Lemma16

variable {ι : Type} [Fintype ι] (P : R26.ScatterR26.Scattering ι) (j l : ι) (t : ℝ)

/-- Rescaling the argument cancels the common factor in the two derivatives. -/
private theorem rescale_deriv {f : ℝ → ℂ} {z : ℂ} {u : ℝ}
    (h : HasDerivAt f (2 * (Real.pi : ℂ) * z) (u / (2 * Real.pi))) :
    HasDerivAt (fun v : ℝ ↦ f (v / (2 * Real.pi))) z u := by
  have hπ : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hd := h.scomp (h := fun v : ℝ ↦ v / (2 * Real.pi)) u
    ((hasDerivAt_id' u).div_const (2 * Real.pi))
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat, one_div, inv_mul_cancel_left₀ hπ] at hd
  exact hd

theorem value_deriv (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ R27.ConstantR27.value P j l t (v / (2 * Real.pi)))
      (R27.ConstantR27.slope P j l t (u / (2 * Real.pi))) u :=
  rescale_deriv (R27.ConstantR27.d1 P j l t (u / (2 * Real.pi)))

theorem slope_deriv (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ R27.ConstantR27.slope P j l t (v / (2 * Real.pi)))
      (-(↑(t ^ 2) : ℂ) * R27.ConstantR27.value P j l t (u / (2 * Real.pi))) u := by
  apply rescale_deriv
  simpa only [Complex.ofReal_pow, neg_mul, mul_neg, mul_assoc] using
    R27.ConstantR27.d2 P j l t (u / (2 * Real.pi))

private theorem level_div (n : ℕ) : R27.EdgeR27.level n / (2 * Real.pi) = (n : ℝ) :=
  mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)

theorem value_level (n : ℕ) :
    R27.ConstantR27.value P j l t (R27.EdgeR27.level n / (2 * Real.pi)) =
      R26.FluxR26.boundary P j l n t := by
  rw [level_div]
  rfl

theorem slope_level (n : ℕ) :
    R27.ConstantR27.slope P j l t (R27.EdgeR27.level n / (2 * Real.pi)) =
      R26.FluxR26.normal P j l n t := by
  rw [level_div]
  rfl

theorem value_continuous :
    Continuous (fun u : ℝ ↦ R27.ConstantR27.value P j l t (u / (2 * Real.pi))) :=
  continuous_iff_continuousAt.2 fun u ↦ (value_deriv P j l t u).continuousAt

theorem slope_continuous :
    Continuous (fun u : ℝ ↦ R27.ConstantR27.slope P j l t (u / (2 * Real.pi))) :=
  continuous_iff_continuousAt.2 fun u ↦ (slope_deriv P j l t u).continuousAt

#print axioms value_deriv
#print axioms slope_deriv
#print axioms value_level
#print axioms slope_level
#print axioms value_continuous
#print axioms slope_continuous

end Lemma16
end R28
end GoldbachBelowTwo.Hydra051.Independent
