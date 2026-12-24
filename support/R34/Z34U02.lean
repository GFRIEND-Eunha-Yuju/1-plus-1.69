import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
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
namespace R34
open R33
open R32 R31
open R30
open R29
open R28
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
namespace Lemma02
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Superposition of the two modes with frequencies `t` and `-t`. -/
def val (t : ℝ) (a b : ℂ) (u : ℝ) : ℂ :=
  a * Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I) +
    b * Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I)

/-- The real-variable derivative of the superposition. -/
def slope (t : ℝ) (a b : ℂ) (u : ℝ) : ℂ :=
  (t : ℂ) * Complex.I * (a * Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I) -
    b * Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I))

theorem osc (t : ℝ) (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a * Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I) +
      b * Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I))
      ((t : ℂ) * Complex.I * (a * Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) -
        b * Complex.exp (-(x : ℂ) * (t : ℂ) * Complex.I))) x := by
  have hp : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 x := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp
  have hn : HasDerivAt (fun u : ℝ ↦ -(u : ℂ)) (-1) x := hp.neg
  have ha := ((hp.mul_const (t : ℂ)).mul_const Complex.I).cexp.const_mul a
  have hb := ((hn.mul_const (t : ℂ)).mul_const Complex.I).cexp.const_mul b
  convert ha.add hb using 1
  ring

theorem slope_deriv (t : ℝ) (a b : ℂ) (x : ℝ) :
    HasDerivAt (slope t a b) (-((t ^ 2 : ℝ) : ℂ) * val t a b x) x := by
  have hd := (osc t a (-b) x).const_mul ((t : ℂ) * Complex.I)
  simp only [neg_mul b, ← sub_eq_add_neg, sub_neg_eq_add] at hd
  rw [← mul_assoc ((t : ℂ) * Complex.I), ← pow_two, mul_pow, Complex.I_sq,
    mul_neg_one, ← Complex.ofReal_pow] at hd
  exact hd

#print axioms osc
#print axioms slope_deriv

end Lemma02
end R34
end GoldbachBelowTwo.Hydra051.Independent
