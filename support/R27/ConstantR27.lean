import Z27U19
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
namespace ConstantR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open R26.FourierR26
variable (P : Scattering ι) (j l : ι) (t : ℝ)
def value (x : ℝ) := delta j l * FourierR26.osc x t + P.phi j l t * FourierR26.osc (-x) t
def slope (x : ℝ) := ((t:ℂ) * Complex.I) *
  (delta j l * FourierR26.osc x t - P.phi j l t * FourierR26.osc (-x) t)
def wave0 (x : ℝ) := (Real.exp (Real.pi*x) : ℂ) * value P j l t x

theorem d1 (x : ℝ) :
    HasDerivAt (value P j l t) (2*(Real.pi:ℂ) * slope P j l t x) x := by
  have h := ((Lemma19.osc_deriv t x).const_mul (delta j l)).add
    ((Lemma19.osc_deriv_neg t x).const_mul (P.phi j l t))
  convert h using 1
  · rfl
  unfold slope
  ring
theorem d2 (x : ℝ) :
    HasDerivAt (slope P j l t) (-(2*(Real.pi:ℂ)) * (t:ℂ)^2 * value P j l t x) x := by
  have h := (((Lemma19.osc_deriv t x).const_mul (delta j l)).sub
    ((Lemma19.osc_deriv_neg t x).const_mul (P.phi j l t))).const_mul ((t:ℂ)*Complex.I)
  convert h using 1
  · rfl
  unfold value
  ring_nf
  rw [Complex.I_sq]
  ring
theorem continuous : Continuous (value P j l t) := continuous_iff_continuousAt.2
  fun x => (d1 P j l t x).continuousAt

#print axioms d1
#print axioms d2
#print axioms continuous
end ConstantR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
