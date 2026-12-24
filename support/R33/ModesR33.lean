import JointR33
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
namespace ModesR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open Projective59 R26.FourierR26

def mode (i : IndexB q) (z : ℝ → ℍ) (n : ℤ) (s : ℂ) :=
  ∫ x, FourierR26.osc (-x) n * Regular60.E i (z x) s ∂CollarR26.dx

def numerator (i : IndexB q) (z : ℝ → ℍ) (n : ℤ) (s : ℂ) :=
  ∫ x, FourierR26.osc (-x) n * Regular60.N i (z x) s ∂CollarR26.dx

set_option maxHeartbeats 420000 in
theorem entire (i : IndexB q) (z : ℝ → ℍ) (hz : Continuous z) (n : ℤ) :
    Differentiable ℂ (numerator i z n) := by
  have hxy : Continuous (fun p : ℝ × ℂ ↦ (-p.1, (n:ℝ))) :=
    continuous_fst.neg.prodMk continuous_const
  have hosc : Continuous (fun p : ℝ × ℂ ↦ FourierR26.osc (-p.1) (n:ℝ)) :=
    by
      have ho := FourierR26.continuous_osc.comp hxy
      exact ho
  have hf := Moments60.integral_entire
    (F := fun x s ↦ FourierR26.osc (-x) n * Regular60.N i (z x) s)
    (hosc.mul (JointR33.curve i z hz))
    (fun x ↦ ((Regular60.numerator i).choose_spec.1 (z x)).const_mul _)
  simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)] at hf
  exact hf

theorem desc (i : IndexB q) (z : ℝ → ℍ) (n : ℤ) :
    mode i z n = fun s ↦ numerator i z n s / Packet60.D q s := by
  funext s
  change (∫ x, FourierR26.osc (-x) n * (Regular60.N i (z x) s / Packet60.D q s) ∂CollarR26.dx) = _
  simp only [← mul_div_assoc, MeasureTheory.integral_div,numerator]

theorem regular (i : IndexB q) (z : ℝ → ℍ) (hz : Continuous z) (n : ℤ) (t : ℝ) :
    AnalyticAt ℂ (mode i z n) (spectral t) := by
  rw [desc]
  exact ((entire i z hz n).analyticAt _).div ((Packet60.entire_D q).analyticAt _)
    (Regular60.denominator q t)

theorem mero (i : IndexB q) (z : ℝ → ℍ) (hz : Continuous z) (n : ℤ) :
    MeromorphicOn (mode i z n) Set.univ := by
  rw [desc]
  intro s _
  exact ((entire i z hz n).analyticAt s).meromorphicAt.div
    ((Packet60.entire_D q).analyticAt s).meromorphicAt

#print axioms entire
#print axioms desc
#print axioms regular
#print axioms mero
end ModesR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
