import BalanceR40
import GateR40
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
namespace R40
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
namespace PivotR40
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open HalfR40 KernelR40
def First (q : ℕ) [NeZero q] : Prop :=
  ∀ o G, Silent q o G → GateR40.vanishes q false 1 G

theorem from_single (C : Spatial.CuspBasis q) (h : MixR36.Single C) : First q := by
  obtain ⟨A,hc,hj,ho⟩ := FrameR36.obtain_frame C
  rw [← hc] at h
  intro o G hg
  apply (FirstR40.separates one_pos hg.auto).mp
  intro F hf
  have hx := Space23.seed q false one_pos hf
  have hk := (Small24.seed q false one_pos hf).2
  have he := (ErrorR38.identifies A.C hx hk).mp (DiagR36.all A.C h F hf)
  have hv := BalanceR40.recover hj hx hk ho he o
  apply GateR40.flip
  refine Eq.trans (integral_congr_ae ?_) ((hg.perp hj).project ho hx)
  filter_upwards [hv] with z hz
  rw [hz]

theorem single (C : Spatial.CuspBasis q) (d : First q) : MixR36.Single C := by
  obtain ⟨A,hc,hj,ho⟩ := FrameR36.obtain_frame C
  rw [← hc]
  intro F hf _ _
  have hx := Space23.seed q false one_pos hf
  have hk := (Small24.seed q false one_pos hf).2
  have hv (o : Bool) : ⇑(proj hx ho o) =ᵐ[areaAt q] Period21.series q 1 false F := by
    obtain ⟨G,hg,he⟩ := KernelR40.realize hj hx hk ho o
    have h := (FirstR40.separates one_pos hg.auto).mpr (d o G hg) F hf
    apply BestR40.restore hj hx hk ho o
    apply GateR40.flip
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [he] with z hz
    rw [hz]
  apply (ErrorR38.identifies A.C hx hk).mpr
  filter_upwards [CrossR40.average hj hx ho,hv true,hv false] with z hm ht hf'
  rw [hm,ht,hf']
  ring

theorem iff_single (C : Spatial.CuspBasis q) : First q ↔ MixR36.Single C :=
  ⟨single C,from_single C⟩

theorem from_di (d : PaperR37.Law) (p : PositiveR37.Law) : GateR40.Law := by
  have D := (R37.Lemma18.bases (PositiveR37.printed p)).some
  intro q _ n _ o G hg
  exact Or.inl (from_single (D q) (FreeR37.single (D q) (PaperR37.use_di d q)) o G hg)

#print axioms from_single
#print axioms single
#print axioms iff_single
#print axioms from_di
end PivotR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
