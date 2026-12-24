import SeriesR28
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
namespace Lemma25
open SeriesR28 EKLimit

theorem rapid_amp {x : ℝ} {r : ℤ → ℂ} {F : ℍ → ℂ}
    (hs : Sym150 x r F) (hx : 1/4 ≤ x) : Rapid (Spatial70.amp r) := by
  have hzero : Spatial70.amp r 0 = 0 := by simp [Spatial70.amp]
  refine ⟨hzero, ?_⟩
  intro b hb
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    ?_ (Spatial70.weights hs hx hb)
  intro m
  by_cases hm : m = 0
  · simp [hm, Spatial70.weight, hzero]
  · have h1 : (1 : ℝ) ≤ m.natAbs := by
      exact_mod_cast (Int.natAbs_pos.mpr hm)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) h1)
      (Real.exp_pos _).le

#print axioms rapid_amp

theorem norm_freqX (m : ℤ) : ‖freqX m‖ = SeriesR28.freq m := by
  rw [freqX, SeriesR28.freq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
    ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

#print axioms norm_freqX

theorem norm_freq (m : ℤ) : ‖(SeriesR28.freq m : ℂ)‖ = SeriesR28.freq m := by
  exact Complex.norm_of_nonneg (by unfold SeriesR28.freq; positivity)

#print axioms norm_freq

end Lemma25
end R28
end GoldbachBelowTwo.Hydra051.Independent
