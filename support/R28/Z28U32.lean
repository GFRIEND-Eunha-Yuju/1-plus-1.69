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
namespace Lemma32
open SeriesR28 EKLimit

theorem profile_eq {t : ℝ} {r : ℤ → ℂ} {w : ℍ → ℂ} (ht : 0 ≤ t)
    (h : Sym150 (1/4+t^2) r w) (v : ℍ) :
    profile (Spatial70.amp r) (t/2) v = w v := by
  -- As in R8.E13.sym_of_fourier, the principal spectral parameter is t.
  have hx : (1:ℝ)/4 ≤ 1/4+t^2 := le_add_of_nonneg_right (sq_nonneg t)
  have hsp : spec (1/4+t^2) = (t : ℂ) := by
    rw [Spatial70.principal hx, add_sub_cancel_left, Real.sqrt_sq ht]
  rw [SeriesR28.profile, SeriesR28.total, ← tsum_mul_left, ← (h.sum (by linarith) v).tsum_eq]
  apply tsum_congr
  intro m
  -- Adapt Spatial70.term_mode at the half-parameter used by kMoment.
  change (Real.sqrt v.im : ℂ) * Spatial70.term r (t/2) m v =
    mode150 (1/4+t^2) r v.im m * eAdd ((m:ℝ)*v.re)
  by_cases hm : m = 0
  · simp [hm, Spatial70.term, Spatial70.amp, mode150]
  have hh : Spatial70.phase m v = eAdd ((m:ℝ)*v.re) := by
    unfold Spatial70.phase eAdd
    congr 1
    push_cast
    change _ * (v.re:ℂ) * _ = _
    ring
  rw [Spatial70.term, hh, Spatial70.amp, Spatial70.radial, kMoment_zero, mode150,
    ite_eq_right hm, hsp]
  change _ * (_ * (besselK _ (2*Real.pi*m.natAbs*v.im) * _)) =
    r m * Review200.PrintedRaw.wk _ _ * _
  rw [wk_eq, Review208.Wzero, Real.sqrt_mul (by positivity), Complex.ofReal_mul,
    show 2*Complex.I*↑(t/2) = Complex.I*(t:ℂ) by push_cast; ring]
  ring

#print axioms profile_eq

end Lemma32
end R28
end GoldbachBelowTwo.Hydra051.Independent
