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
namespace R27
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

namespace Lemma20

/-- Green's identity for two oscillators in the scaled first-order system. -/
theorem green_ode (f g f' g' : ℝ → ℂ) (t s : ℝ) (a b : ℝ)
    (hf : ∀ x, HasDerivAt f (2 * (Real.pi : ℂ) * f' x) x)
    (hg : ∀ x, HasDerivAt g (2 * (Real.pi : ℂ) * g' x) x)
    (hf' : ∀ x, HasDerivAt f' (-(2 * (Real.pi : ℂ)) * (t : ℂ)^2 * f x) x)
    (hg' : ∀ x, HasDerivAt g' (-(2 * (Real.pi : ℂ)) * (s : ℂ)^2 * g x) x) :
    ((t : ℂ)^2 - (s : ℂ)^2) * (∫ x in a..b, (2 * (Real.pi : ℂ)) * (f x * conj (g x))) =
      (f b * conj (g' b) - f' b * conj (g b)) -
      (f a * conj (g' a) - f' a * conj (g a)) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => f x * conj (g' x) - f' x * conj (g x)) ?_ ?_
  · intro x _
    have hc {u : ℝ → ℂ} {v : ℂ} (h : HasDerivAt u v x) :
        HasDerivAt (fun y => conj (u y)) (conj v) x := h.star
    refine (((hf x).mul (hc (hg' x))).sub ((hf' x).mul (hc (hg x)))).congr_deriv ?_
    simp [map_ofNat]
    ring
  · have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
    have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
    exact (continuous_const.mul (continuous_const.mul
      (cf.mul (Complex.conjCLE.continuous.comp cg)))).intervalIntegrable a b

#print axioms green_ode

end Lemma20
end R27
end GoldbachBelowTwo.Hydra051.Independent
