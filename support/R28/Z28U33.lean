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
namespace Lemma33
open SeriesR28 EKLimit

/-- Identify the nonzero spatial mode with the normalized radial Fourier term. -/
lemma mode_eq (r : ℤ → ℂ) (t : ℝ) (ht : 0 ≤ t) (m : ℤ) (hm : m ≠ 0)
    (x y : ℝ) (hy : 0 < y) :
    mode (Spatial70.amp r) (t / 2) m (D18.xy x y) =
      (r m * R9.radial (1 / 4 + t ^ 2) m y) * eAdd ((m : ℝ) * x) := by
  have hi : (D18.xy x y).im = y := by simp [D18.xy]
  have hp : Spatial70.phase m (D18.xy x y) = eAdd ((m : ℝ) * x) := by
    unfold Spatial70.phase eAdd
    rw [show (D18.xy x y).re = x by simp [D18.xy]]
    congr 1
    push_cast
    ring
  have hs : spec (1 / 4 + t ^ 2) = (t : ℂ) := by
    rw [Spatial70.principal (le_add_of_nonneg_right (sq_nonneg t)),
      add_sub_cancel_left, Real.sqrt_sq ht]
  have horder : 2 * Complex.I * ((t / 2 : ℝ) : ℂ) = Complex.I * (t : ℂ) := by
    push_cast
    ring
  have harg : 4 * Real.pi * m.natAbs * y / 2 = SeriesR28.freq m * y := by
    unfold SeriesR28.freq
    ring
  have hn := Int.natAbs_pos.mpr hm
  have hscale : Real.sqrt (4 * Real.pi * m.natAbs * y / Real.pi) =
      2 * Real.sqrt m.natAbs * Real.sqrt y := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    rw [← sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hy.le]
    field_simp
    ring
  rw [SeriesR28.mode, SeriesR28.atom, hi, hp, Spatial70.amp, kMoment_zero, horder,
    R9.radial, W0, hs, hscale, harg,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

#print axioms mode_eq

/-- The amplitude kills the zero mode for every spectral parameter. -/
lemma mode_zero (r : ℤ → ℂ) (t : ℝ) :
    mode (Spatial70.amp r) t 0 = fun _ ↦ 0 := by
  funext z
  simp [SeriesR28.mode, SeriesR28.atom, Spatial70.amp]

#print axioms mode_zero

end Lemma33
end R28
end GoldbachBelowTwo.Hydra051.Independent
