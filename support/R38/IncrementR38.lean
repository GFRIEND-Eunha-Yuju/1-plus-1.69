import Z38U01
import Z38U02
import Z38U03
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
namespace R38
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
namespace IncrementR38
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25
variable {o : Bool} {S T : Set ℝ}

theorem wave_sq (ho : SpectrumR25.Orthogonal A o) (b : ℝ → A.J.ι → ℂ)
    (ht : segment T) (ht' : T ⊆ side o) (hb : Sq T b)
    (hs : MeasurableSet S) (h : S ⊆ T) :
    (∫ z, ‖SpectrumR25.wave A.J b T z - SpectrumR25.wave A.J b S z‖^2 ∂areaAt q) =
      SpectrumR25.factor * (∫ t in T, SpectrumR25.energy b t) - SpectrumR25.factor * (∫ t in S, SpectrumR25.energy b t) := by
  have u := Lemma02.wave_diff ho b ht ht' hb hs h
  have g := ho.packet b (T \ S) (sub_segment ht (ht.1.diff hs) sdiff_subset)
    (sdiff_subset.trans ht') (sq_sub hb sdiff_subset)
  rw [← mul_sub, ← setIntegral_sdiff hs (integrable_energy hb) h, ← g.2.2.1]
  exact integral_congr_ae (u.mono fun z hz => congrArg (fun x : ℂ => ‖x‖^2) hz)

theorem disc (C : Spatial.CuspBasis q) (a : ℕ → ℂ)
    (ha : Summable (fun i => ‖a i‖ ^ 2)) :
    ∃ h : ∀ n, MemLp (SpectrumR25.disc C a n) 2 (areaAt q),
      CauchySeq (fun n => (h n).toLp (SpectrumR25.disc C a n)) := by
  have h (n : ℕ) : MemLp (SpectrumR25.disc C a n) 2 (areaAt q) :=
    (R25.Lemma07.cusp_gram C n a).1
  refine ⟨h,Lemma03.cauchy _ _ ha.hasSum.tendsto_sum_nat ?_⟩
  intro m n hmn
  exact (DenseR31.sq (h n) (h m)).symm.trans (Lemma01.disc_diff C a hmn)
#print axioms wave_sq
#print axioms disc
end IncrementR38
end R38
end GoldbachBelowTwo.Hydra051.Independent
