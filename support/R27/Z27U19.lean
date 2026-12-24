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

namespace Lemma19

theorem osc_deriv (t x : ℝ) :
    HasDerivAt (fun u : ℝ => R26.FourierR26.osc u t)
      ((2 * (Real.pi : ℂ)) * ((t : ℂ) * Complex.I) * R26.FourierR26.osc x t) x := by
  have h : HasDerivAt (fun u : ℝ => 2 * Real.pi * u * t) (2 * Real.pi * t) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (2 * Real.pi)).mul_const t
  have he := (h.ofReal_comp.mul_const Complex.I).cexp
  have hc : ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I =
      (2 * (Real.pi : ℂ)) * ((t : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hc, mul_comm (Complex.exp _)] at he
  exact he

theorem osc_deriv_neg (t x : ℝ) :
    HasDerivAt (fun u : ℝ => R26.FourierR26.osc (-u) t)
      (-(2 * (Real.pi : ℂ)) * ((t : ℂ) * Complex.I) * R26.FourierR26.osc (-x) t) x := by
  have hn : HasDerivAt (fun u : ℝ => -u) (-1) x := (hasDerivAt_id' x).neg
  simpa only [Function.comp_def, neg_smul, one_smul, neg_mul] using
    (osc_deriv t (-x)).scomp (h := fun u : ℝ => -u) x hn

#print axioms osc_deriv
#print axioms osc_deriv_neg

end Lemma19
end R27
end GoldbachBelowTwo.Hydra051.Independent
