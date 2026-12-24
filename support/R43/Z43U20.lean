import SelectedR42
import PhaseR42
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
namespace R43
open R42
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
namespace Lemma20
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The Fricke cutoff stabilizes at the weight of the unique sampled modulus. -/
theorem supports (q h n : ℕ) [NeZero q] (hh : 0 < h) (hn : 0 < n) (c : AdmC q)
    (f : ℝ → ℂ) (t : FoldPairs.test f) (e : R11.Sampling.UnitAt q h n c f) (b : Bool) :
    ∀ᶠ N : ℕ in atTop, R18.ClassicalTrace.geom q true b h n f N =
      R11.H10.geoWeight q b h n c := by
  filter_upwards [R42.Lemma16.cut_eventually_eq q true b hh hn f t] with N hN
  exact hN.trans ((R17.N06.side q true b h n f).trans (R11.Sampling.unit_geo b e))

/-- The single sampled term enters exactly at the inclusive Fricke cutoff.
No smoothness or positivity of the frequencies is needed for this identity. -/
theorem supports_sharp (q h n : ℕ) [NeZero q] (c : AdmC q) (f : ℝ → ℂ)
    (e : R11.Sampling.UnitAt q h n c f) (b : Bool) (N : ℕ) :
    R18.ClassicalTrace.geom q true b h n f N =
      if c.val * Real.sqrt q ≤ (N : ℝ) then R11.H10.geoWeight q b h n c else 0 := by
  calc
    _ = ∑' d : AdmC q, if d.val * Real.sqrt q ≤ (N : ℝ) then
          R11.H10.geoTerm q b h n f d else 0 := by
      unfold R18.ClassicalTrace.geom
      rw [show R13.TwoCusps.chart q true = fricke q (NeZero.pos q) by rfl]
      rw [moduli_eq (fricke_shifts (NeZero.pos q)), ← (modEquiv (NeZero.pos q)).tsum_eq]
      refine tsum_congr fun d ↦ ?_
      change (if d.val * Real.sqrt q ≤ (N : ℝ) then
        kloostermanSum q 1 (fricke q (NeZero.pos q)) h (R10.Kuz.signed b n)
          (d.val * Real.sqrt q) / ((d.val * Real.sqrt q : ℝ) : ℂ) *
          R11.H10.cutoff q h n f d else 0) = _
      rw [R10.G07.fricke_term d.property.1 d.property.2, R11.H10.geoTerm, R11.H10.geoWeight]
    _ = _ := by
      rw [tsum_eq_single c]
      · simp [R11.H10.geoTerm, e c]
      · intro d hd
        simp [R11.H10.geoTerm, e d, hd]

#print axioms supports
#print axioms supports_sharp

end Lemma20
end R43
end GoldbachBelowTwo.Hydra051.Independent
