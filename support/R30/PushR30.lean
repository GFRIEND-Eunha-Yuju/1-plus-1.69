import CoreR30
import HorizontalR30
import InverseR30
import Z30U08
import Z30U09
import Z30U10
import Z30U17
import Z30U22
import Z30U23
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
namespace R30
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
namespace PushR30
open R18.ClassicalTrace R29.FanR29 R27.AtlasR27
attribute [local instance] Incident.fin Packet24.finite_area CollarR26.finite_x
variable {q : ℕ} [NeZero q] {J : Incident q} (P : Fans J) {H : ℍ → ℂ}

open GridR30 LocationR30
variable {P} (C : Cuts P) (L : Locator P)

attribute [local instance] VolumeR27.finite
abbrev mu (J : Incident q) := (VolumeR27.cyl J.ι).prod CollarR26.dx

theorem inverse : ∀ᵐ p ∂mu J, L.r (GridR30.chart C p) = p.1 :=
  Lemma17.strip_ae _ (InverseR30.reverse C L)
    (Lemma23.snd_param _ (CoordinateR30.meas C) _ L.mr)

theorem balance (hc : Continuous H) (hb : ∃ B : ℝ, ∀ z, ‖H z‖ ≤ B) (N : ℕ) :
    (∫ z in {z | 0 < (L.r z).2 ∧ (L.r z).2 ≤ (N:ℝ)}, H z ∂areaAt q) =
      ∫ p in {p : Base J.ι × ℝ | 0 < p.1.2 ∧ p.1.2 ≤ (N:ℝ)},
         H (GridR30.chart C p) ∂mu J := by
  letI : IsFiniteMeasure (areaAt q) := R6.area_finite (NeZero.pos q)
  have hm := CoordinateR30.meas C
  have hH := (Lemma22.bounded_map (mu J) _ hm H hc hb).1
  rw [CoreR30.difference L (Lemma08.integrable_test hc hb) N]
  refine (HorizontalR30.strip C hc hb N).symm.trans ?_
  exact (Lemma10.integral_strip (VolumeR27.cyl J.ι) Prod.snd measurable_snd _ hH N).symm

theorem push : (areaAt q).restrict {z | 0 < (L.r z).2} =
    Measure.map (GridR30.chart C) (mu J) := by
  letI : IsFiniteMeasure (areaAt q) := R6.area_finite (NeZero.pos q)
  refine Lemma08.cont_ext fun H hc hb => ?_
  obtain ⟨hH,hg⟩ := Lemma22.bounded_map (mu J) _ (CoordinateR30.meas C) H hc hb
  rw [hg]
  have h₁ := Lemma09.restrict_limit (μ:=areaAt q) H (Lemma08.integrable_test hc hb)
    (fun z => (L.r z).2) L.mr.snd
  have h₂ := Lemma09.restrict_limit_of_ae_pos _ hH (fun p => p.1.2)
    measurable_fst.snd Lemma17.strip_pos_ae
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Eventually.of_forall (balance C L hc hb))
#print axioms inverse
#print axioms balance
#print axioms push
end PushR30
end R30
end GoldbachBelowTwo.Hydra051.Independent
