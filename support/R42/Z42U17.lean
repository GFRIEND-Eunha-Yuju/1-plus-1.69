import PairedR41
import PublishedR40
import PublishedR39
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
namespace R42
open R41
open R40
open R39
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
namespace Lemma17
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A common full-measure set of parameters works for every horizontal slice. -/
theorem series_unique {α : Type} [MeasurableSpace α] (X Y : ℝ → α → ℂ)
    (e : ∀ᵐ t : ℝ, ∀ z, X t z = Y t z) (σ : ℝ → ℝ → α) (m : ℤ) :
    ∀ᵐ t : ℝ, ∀ y : ℝ,
      (∫ x in Ico (0 : ℝ) 1, X t (σ x y) * eAdd (-(m : ℝ) * x)) =
        ∫ x in Ico (0 : ℝ) 1, Y t (σ x y) * eAdd (-(m : ℝ) * x) := by
  filter_upwards [e] with t ht
  intro y
  rw [funext ht]

/-- Translating a one-periodic slice by `c` multiplies its mode `m` by the positive phase. -/
theorem phase_shift (f : ℝ → ℂ) (hf : Function.Periodic f 1) (m : ℤ) (c : ℝ) :
    (∫ x in Ico (0 : ℝ) 1, f (x + c) * eAdd (-(m : ℝ) * x)) =
      eAdd ((m : ℝ) * c) * ∫ x in Ico (0 : ℝ) 1, f x * eAdd (-(m : ℝ) * x) := by
  let g (x : ℝ) := f x * eAdd (-(m : ℝ) * x)
  have he : Function.Periodic (fun x : ℝ ↦ eAdd (-(m : ℝ) * x)) 1 := by
    intro x
    simpa only [Int.cast_neg, Int.cast_one] using N16.eAdd_int_shift (-m) 1 x
  have hg : Function.Periodic g 1 := hf.mul he
  have hshift : (∫ x in Ico (0 : ℝ) 1, g (x + c)) = ∫ x in Ico (0 : ℝ) 1, g x := by
    simp only [integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_comp_add_right g c, zero_add, add_comm (1 : ℝ) c]
    simpa only [zero_add] using hg.intervalIntegral_add_eq c 0
  calc
    _ = ∫ x in Ico (0 : ℝ) 1, eAdd ((m : ℝ) * c) * g (x + c) := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [g]
      rw [mul_left_comm (eAdd ((m : ℝ) * c)) (f (x + c)), ← Kl.eAdd_add,
        show (m : ℝ) * c + -(m : ℝ) * (x + c) = -(m : ℝ) * x by ring]
    _ = _ := by rw [MeasureTheory.integral_const_mul, hshift]

#print axioms series_unique
#print axioms phase_shift

end Lemma17
end R42
end GoldbachBelowTwo.Hydra051.Independent
