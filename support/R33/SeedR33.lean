import ActualR33
import WavesR33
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
namespace R33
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
namespace SeedR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open ExplicitR33
set_option maxHeartbeats 470000
def num (J : Incident q) (j l : J.ι) (y : ℝ) (s : ℂ) :=
  ∫ x, Regular60.N (ExplicitR33.index J j) (curve J l y x) s ∂CollarR26.dx

def val (J : Incident q) (j l : J.ι) (y : ℝ) (s : ℂ) :=
  num J j l y s / Packet60.D q s

def hor (J : Incident q) (j l : J.ι) (y : ℝ) (s : HalfPlane) :=
  ∫ x, Review205.heightSeries (seed (ExplicitR33.index J j)).val (curve J l y x) s ∂CollarR26.dx

theorem entire (J : Incident q) (j l : J.ι) (y : ℝ) :
    Differentiable ℂ (num J j l y) := by
  have hc := JointR33.curve (ExplicitR33.index J j) (curve J l y) (Lemma10.lineAt J l y)
  have a := Moments60.integral_entire (F := fun x ↦ Regular60.N (ExplicitR33.index J j) (curve J l y x))
    hc (fun x => (Regular60.numerator _).choose_spec.1 _)
  simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)] at a
  exact a

theorem half (J : Incident q) (j l : J.ι) (y : ℝ) (s : HalfPlane) :
    val J j l y s.1 = hor J j l y s := by
  unfold val num hor
  rw [← MeasureTheory.integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x =>
    (Regular60.numerator (ExplicitR33.index J j)).choose_spec.2.2 (curve J l y x) s))

theorem axis_val (J : Incident q) (j l : J.ι) (y t : ℝ) :
    val J j l y (spectral t) = ExplicitR33.mean J j l y t := by
  unfold val num
  rw [← MeasureTheory.integral_div]
  rfl

def powY (y : ℝ) (s : ℂ) := Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * s)
def Seed (J : Incident q) : Prop := ∀ (j l : J.ι) (y : ℝ), 0 < y → ∀ s : HalfPlane,
    hor J j l y s = delta j l * powY y s.val + (hor J j l 0 s - delta j l) * powY y (1 - s.val)

theorem pow_axis (y t : ℝ) :
    powY y (spectral t) = (Real.exp (Real.pi*y):ℂ) * FourierR26.osc y t ∧
    powY y (1 - spectral t) = (Real.exp (Real.pi*y):ℂ) * FourierR26.osc (-y) t := by
  unfold powY spectral FourierR26.osc
  rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  constructor <;> congr 1 <;> push_cast <;> ring

#print axioms entire
#print axioms half
#print axioms axis_val
#print axioms pow_axis
end SeedR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
