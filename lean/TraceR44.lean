import OrderedR44
import Z44U11
import Z44U12
import Z44U13
import Z44U14
import Z44U19
import CommonR43
import Operator10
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
namespace R44
open R43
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
namespace TraceR44
open R33.FixedR33 R42.DuoR42 R42.QuadR42 R28.Lemma42 R28.Lemma44
open R10.Resolution
open scoped InnerProductSpace
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ} {w b : Bool}
set_option maxHeartbeats 680000

open RawR44 OrderedR44
variable (A : RawR44.Atlas) (W : RawR44.Count A) (k : RawR44.Gap A)

theorem geometry (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    kloostermanSide q 1 (TwoCusps.chart q w) h (Kuz.signed b n) f = RawR44.geo q w b h n f := by
  cases w
  · exact Lemma13.both_geo q b h n f
  · exact Lemma12.mixed_geo_nat q b h n f

theorem continuous_part (D : GermR42.SeriesData q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    FormR42.waves D w b h n f = RawR44.waves q w b h n f :=
  Lemma19.one_axis q D w b (h:=h) (n:=n) f

theorem rhs (q : ℕ) [NeZero q] (D : GermR42.SeriesData q) {H : HolData}
    (ha : B2.AreaHol q H) (w b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    FormR42.rhs (OrderedR44.bases A W k q) D H w b h n f =
      RawR44.disc (A q) w b h n f + RawR44.waves q w b h n f + RawR44.regular q w b h n f := by
  unfold FormR42.rhs
  rw [OrderedR44.discrete, continuous_part, Lemma11.tail_eq H (FixedR33.hol q) ha (area q)
    w b hh hn f, RawR44.blocks]

theorem supply (p : RawR44.Kuznetsov A w) (q : ℕ) [NeZero q] (D : GermR42.SeriesData q)
    {H : HolData} (ha : B2.AreaHol q H) (b : Bool) (hh : 0 < h) (hn : 0 < n)
    (hf : FoldPairs.test f) :
    kloostermanSide q 1 (TwoCusps.chart q w) h (Kuz.signed b n) f =
      FormR42.rhs (OrderedR44.bases A W k q) D H w b h n f := by
  rw [geometry, rhs A W k q D ha w b hh hn f]
  exact p q b h n hh hn f hf

include W k in
theorem selected (p : RawR44.Kuznetsov A w) : SelectedR42.Selected w := by
  intro q inst
  exact ⟨OrderedR44.bases A W k q,GateR42.fixed q,FixedR33.hol q,area q,
    fun b _ _ hh hn _ hf => supply A W k p q (GateR42.fixed q) (area q) b hh hn hf⟩

include W k in
theorem at_height (q : ℕ) [NeZero q] (i : (A q).ι) (w b : Bool)
    (hn : 0 < n) (y : ℝ) (hy : 0 < y) :
    ModesR42.integral ((A q).form i) (TwoCusps.chart q w) (Kuz.signed b n) y =
      RawR44.rho (A q) i w b n * ModesR42.radial (spec ((A q).lam i)) n y := by
  have e := Lemma14.window_atoms (OrderedR44.bases A W k q) w b ((perm A W k q).symm i) hn y hy
  change ModesR42.integral ((A q).form (perm A W k q ((perm A W k q).symm i)))
      (TwoCusps.chart q w) (Kuz.signed b n) y =
      RawR44.rho (A q) (perm A W k q ((perm A W k q).symm i)) w b n *
        ModesR42.radial (spec ((A q).lam (perm A W k q ((perm A W k q).symm i)))) n y at e
  simpa only [Equiv.apply_symm_apply] using e

#print axioms geometry
#print axioms continuous_part
#print axioms rhs
#print axioms supply
#print axioms selected
#print axioms at_height
end TraceR44
end R44
end GoldbachBelowTwo.Hydra051.Independent
