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
namespace Lemma13
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
theorem cross (a b P Q R S : ℂ) :
    (a * P + b * Q - (a + b) * Q) * (R - S) =
      (a * R + b * S - (a + b) * S) * (P - Q) := by
  ring

#print axioms cross

theorem eliminate (f u v : ℝ → ℂ) (a : ℂ) (hu : ∀ y, u y ≠ 0)
    (h : ∀ y r, (f y - f 0 * v y) * (u r - v r) = (f r - f 0 * v r) * (u y - v y))
    (hv : Tendsto (fun n : ℕ ↦ v n / u n) atTop (𝓝 0))
    (hf : Tendsto (fun n : ℕ ↦ f n / u n) atTop (𝓝 a)) (y : ℝ) :
    f y = a * u y + (f 0 - a) * v y := by
  have hdiv (n : ℕ) : (f y - f 0 * v y) * (1 - v n / u n) =
      (f n / u n - f 0 * (v n / u n)) * (u y - v y) := by
    calc
      _ = (f y - f 0 * v y) * (u n - v n) / u n := by
        rw [mul_div_assoc, sub_div, div_self (hu _)]
      _ = (f n - f 0 * v n) * (u y - v y) / u n := by rw [h y n]
      _ = _ := by rw [mul_div_right_comm, sub_div, mul_div_assoc]
  have hlim := tendsto_nhds_unique_of_forall
    (((tendsto_const_nhds (x := (1 : ℂ))).sub hv).const_mul (f y - f 0 * v y))
    ((hf.sub (hv.const_mul (f 0))).mul_const (u y - v y)) hdiv
  simp only [sub_zero, mul_one, mul_zero] at hlim
  calc
    f y = (f y - f 0 * v y) + f 0 * v y := (sub_add_cancel _ _).symm
    _ = _ := by rw [hlim]; ring

#print axioms eliminate

end Lemma13
end R34
end GoldbachBelowTwo.Hydra051.Independent
