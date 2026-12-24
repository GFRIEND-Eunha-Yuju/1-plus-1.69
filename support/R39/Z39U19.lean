import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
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
namespace R39
open R38
open R37
open R36
open R35
open R34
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
namespace Lemma19
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem hor_conj (q : ℕ) [NeZero q] (n : ℕ) (f : ℍ → ℂ) (y : ℝ) :
    conj (Reading23.hor q true n f y) =
      ∫ x in Ico (0 : ℝ) 1, conj (f (Period21.chart q true • Strip22.point x y)) *
        eAdd ((Kuz.signed true n : ℝ) * x) := by
  rw [Reading23.hor, ← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x _
  simp only [map_mul, neg_mul, Atom22.conj_e]

private theorem point_eq_hpt (y : ℝ) (hy : 0 < y) (x : ℝ) :
    Strip22.point x y = hpt x y hy :=
  UpperHalfPlane.ofComplex_apply (hpt x y hy)

theorem hor_interval (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (f : ℍ → ℂ)
    (y : ℝ) (hy : 0 < y) :
    Reading23.hor q b n f y =
      ∫ x in (0 : ℝ)..1, f (Period21.chart q b • hpt x y hy) *
        eAdd (-(Kuz.signed b n : ℝ) * x) := by
  rw [Reading23.hor, integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  simp only [point_eq_hpt y hy x]

theorem hor_conj_interval (q : ℕ) [NeZero q] (n : ℕ) (f : ℍ → ℂ) (y : ℝ) (hy : 0 < y) :
    conj (Reading23.hor q true n f y) =
      ∫ x in (0 : ℝ)..1, conj (f (Period21.chart q true • hpt x y hy)) *
        eAdd ((Kuz.signed true n : ℝ) * x) := by
  rw [hor_conj, integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  simp only [point_eq_hpt y hy x]

theorem hor_intervalIntegrable (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (f : ℍ → ℂ)
    (y : ℝ) (hy : 0 < y)
    (hf : IntegrableOn (fun x ↦ f (Period21.chart q b • hpt x y hy)) (Ico (0 : ℝ) 1)) :
    IntervalIntegrable (fun x ↦ f (Period21.chart q b • hpt x y hy) *
      eAdd (-(Kuz.signed b n : ℝ) * x)) volume 0 1 := by
  have hi : IntervalIntegrable (fun x ↦ f (Period21.chart q b • hpt x y hy)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one]
    exact hf
  apply hi.mul_continuousOn
  unfold eAdd
  fun_prop

/-- Package the strip hypotheses as the coefficient identity and interval integrability. -/
theorem hor_interval_of_integrable (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (f : ℍ → ℂ)
    (y : ℝ) (hy : 0 < y ∧
      IntegrableOn (fun x ↦ f (Period21.chart q b • Strip22.point x y)) (Ico (0 : ℝ) 1)) :
    (Reading23.hor q b n f y =
      ∫ x in (0 : ℝ)..1, f (Period21.chart q b • hpt x y hy.1) *
        eAdd (-(Kuz.signed b n : ℝ) * x)) ∧
    IntervalIntegrable (fun x ↦ f (Period21.chart q b • hpt x y hy.1) *
      eAdd (-(Kuz.signed b n : ℝ) * x)) volume 0 1 := by
  refine ⟨hor_interval q b n f y hy.1, hor_intervalIntegrable q b n f y hy.1 ?_⟩
  simpa only [point_eq_hpt y hy.1] using hy.2

/-- A periodic horizontal slice gives the same coefficient on any unit interval. -/
theorem hor_interval_shift (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (f : ℍ → ℂ)
    (y : ℝ) (hy : 0 < y)
    (hp : Function.Periodic (fun x ↦ f (Period21.chart q b • hpt x y hy)) 1) (t : ℝ) :
    Reading23.hor q b n f y =
      ∫ x in t..t + 1, f (Period21.chart q b • hpt x y hy) *
        eAdd (-(Kuz.signed b n : ℝ) * x) := by
  have he : Function.Periodic (fun x : ℝ ↦ eAdd (-(Kuz.signed b n : ℝ) * x)) 1 := by
    intro x
    simpa only [Int.cast_neg, Int.cast_one] using N16.eAdd_int_shift (-Kuz.signed b n) 1 x
  rw [hor_interval q b n f y hy]
  simpa only [zero_add, Pi.mul_apply] using (hp.mul he).intervalIntegral_add_eq 0 t

#print axioms hor_conj
#print axioms hor_interval
#print axioms hor_conj_interval
#print axioms hor_intervalIntegrable
#print axioms hor_interval_of_integrable
#print axioms hor_interval_shift

end Lemma19
end R39
end GoldbachBelowTwo.Hydra051.Independent
