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
namespace Lemma09

/-- Horizontal integration by parts on the unit interval with matching endpoint values. -/
theorem parts (f g df dg : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) (hdf : Continuous df) (hdg : Continuous dg)
    (hf' : ∀ x, HasDerivAt f (df x) x) (hg' : ∀ x, HasDerivAt g (dg x) x)
    (hf10 : f 1 = f 0) (hg10 : g 1 = g 0) :
    (∫ x, (df x * conj (g x)).re ∂R26.CollarR26.dx) =
      -(∫ x, (f x * conj (dg x)).re ∂R26.CollarR26.dx) := by
  have hcg : Continuous (fun x => conj (g x)) := hg.star
  have hcdg : Continuous (fun x => conj (dg x)) := hdg.star
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (u := f) (v := fun x => conj (g x))
    (u' := df) (v' := fun x => conj (dg x))
    hf.continuousOn hcg.continuousOn (fun x _ => hf' x) (fun x _ => (hg' x).star)
    (hdf.intervalIntegrable 0 1) (hcdg.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one] at h
  have hb : (∫ x, f x * conj (dg x) ∂R26.CollarR26.dx) =
      -(∫ x, df x * conj (g x) ∂R26.CollarR26.dx) := by
    simpa only [hf10, hg10, sub_self, zero_sub, R26.CollarR26.dx] using h
  have hre (p : ℝ → ℂ) (hp : Continuous p) :
      (∫ x, (p x).re ∂R26.CollarR26.dx) = (∫ x, p x ∂R26.CollarR26.dx).re := by
    have hi : Integrable p R26.CollarR26.dx := hp.integrableOn_Ioc
    exact Complex.reCLM.integral_comp_comm hi
  rw [hre (fun x => df x * conj (g x)) (hdf.mul hcg),
      hre (fun x => f x * conj (dg x)) (hf.mul hcdg), hb, Complex.neg_re, neg_neg]

#print axioms parts

end Lemma09
end R28
end GoldbachBelowTwo.Hydra051.Independent
