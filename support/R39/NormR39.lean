import ModeR39
import Z39U21
import Z39U22
import Z39U23
import Z39U24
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
namespace NormR39
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open RepR39
variable {n : ℕ}

theorem norm_weight (hn : 0 < n) (hh : FoldPairs.test H) (hx : Auto q X) :
    (∫ y in Ioi (0:ℝ), ‖StripR39.weight q true n X H y‖) ≤
    ∫ z, ‖X z‖ * ∑' i, ‖Period21.term q n true H i z‖ ∂areaAt q := by
  rw [← Lemma21.abs_unfold hn hh hx]
  refine le_trans (le_of_eq ?_) (Lemma22.strip_bound _
    (Lemma06.twisted_meas q true n hh hx.meas) (StripR39.strip true hn hh hx))
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  exact congrArg (fun a : ℂ => ‖a / (y:ℂ)^2‖) (Reading23.horizontal q true n X H hy).symm

theorem bound (hn : 0 < n) (hh : FoldPairs.test H) (hx : Auto q X) (hy : Auto q Y) :
    (∫ y in Ioi (0:ℝ), ‖StripR39.weight q true n X H y - StripR39.weight q true n Y H y‖) ≤
    ∫ z, ‖X z - Y z‖ * ∑' i, ‖Period21.term q n true H i z‖ ∂areaAt q := by
  refine le_trans (le_of_eq ?_) (norm_weight hn hh (hx.sub hy))
  apply integral_congr_ae
  filter_upwards [Lemma24.diff_l1 hn hh hx hy] with y h
  exact congrArg norm h.symm

def truncation (C : Spatial.CuspBasis q) (X : ℍ → ℂ) (n : ℕ) (H : ℝ → ℂ) (N : ℕ) :=
  StripR39.weight q true n (Packet24.packet C (incident q) X N) H

theorem packet_auto (C : Spatial.CuspBasis q) (hx : Space23.Good q X) (N : ℕ) :
    Auto q (Packet24.packet C (incident q) X N) := by
  obtain ⟨p,_⟩ := LimitR38.converges C hx
  exact ⟨Lemma04.packet_meas C hx.meas N,Lemma03.packet_inv C X N,p N⟩

theorem strong (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (hn : 0 < n) (hh : FoldPairs.test H) :
    Tendsto (fun N => ∫ y in Ioi (0:ℝ),
      ‖truncation C X n H N y - StripR39.weight q true n (version C hx) H y‖) atTop (𝓝 0) := by
  obtain ⟨p,hp⟩ := LimitR38.converges C hx
  have hl := R38.Lemma05.residual _ p _ hp _ (RepR39.auto C hx).two
  have hz : (∫ z, ‖LimitR38.output C hx z - version C hx z‖^2 ∂areaAt q) = 0 :=
    integral_eq_zero_of_ae ((agrees C hx).mono (fun z hz => by simp [hz]))
  rw [hz] at hl
  have hb := Lemma23.tends
    (fun N z => Packet24.packet C (incident q) X N z - version C hx z)
    _ (fun N => (p N).sub (RepR39.auto C hx).two) (Norm22.abs_L2 hn hh true) hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun N => bound hn hh (packet_auto C hx N) (RepR39.auto C hx))

#print axioms norm_weight
#print axioms bound
#print axioms packet_auto
#print axioms strong
end NormR39
end R39
end GoldbachBelowTwo.Hydra051.Independent
