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
namespace Lemma26
open SeriesR28 EKLimit

private theorem freq_weight_le {b : ℝ} (hb : 0 < b) (n : ℝ) :
    n * Real.exp (-(b / 2 * n)) ≤ 2 / b := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hb]
  linarith only [Real.add_one_le_exp (b / 2 * n)]

private theorem rapid_mul_freq {c : Coef} (h : Rapid c) (u : ℤ → ℂ)
    (hu : ∀ m, ‖u m‖ = SeriesR28.freq m) : Rapid (fun m ↦ c m * u m) := by
  refine ⟨by simp only [h.1, zero_mul], ?_⟩
  intro b hb
  have hs := (h.2 (b / 2) (half_pos hb)).mul_left (2 * Real.pi * (2 / b))
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) ?_ hs
  intro m
  dsimp only
  rw [norm_mul, hu, SeriesR28.freq]
  have he : Real.exp (-(b * (m.natAbs : ℝ))) =
      Real.exp (-(b / 2 * m.natAbs)) * Real.exp (-(b / 2 * m.natAbs)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  calc
    _ = 2 * Real.pi * ((m.natAbs : ℝ) * Real.exp (-(b / 2 * m.natAbs))) *
        (‖c m‖ * Real.exp (-(b / 2 * m.natAbs))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (freq_weight_le hb (m.natAbs : ℝ)) (by positivity))
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

theorem rapid_cx {c : Coef} (h : Rapid c) : Rapid (cx c) := by
  refine rapid_mul_freq h freqX ?_
  intro m
  rw [freqX, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity), ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast, SeriesR28.freq]

#print axioms rapid_cx

theorem rapid_cy {c : Coef} (h : Rapid c) : Rapid (cy c) := by
  refine rapid_mul_freq h (fun m ↦ (SeriesR28.freq m : ℂ)) ?_
  intro m
  have hf : 0 ≤ SeriesR28.freq m := by unfold SeriesR28.freq; positivity
  rw [Complex.norm_real, Real.norm_of_nonneg hf]

#print axioms rapid_cy

end Lemma26
end R28
end GoldbachBelowTwo.Hydra051.Independent
