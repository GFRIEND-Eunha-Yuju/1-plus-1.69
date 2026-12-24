import SectionR27
import RealizationR27
import Z27U15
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
namespace R27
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
namespace ModelsR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open RealizationR27 SectionR27 AtlasR27 ChartR27 TruncateR27
variable (J : Incident q) (a : Atlas q J.ι)
def Decay := ∀ j, ∀ᵐ t : ℝ, 0 < t → Horizontal a (RealizationR27.E J j t)
theorem horiz (hd : Decay J a) (j : J.ι) (hs : Band S) :
    ∀ᵐ t ∂volume.restrict S, Horizontal a (RealizationR27.E J j t) := by
  filter_upwards [ae_restrict_mem hs.seg.1,ae_restrict_of_ae (hd j)] with t ht h
  exact h (ScatterR26.positive hs ht)

theorem mem (hd : Decay J a) (j : J.ι) (hs : Band S) (N : ℕ) :
    ∀ᵐ t ∂volume.restrict S, MemLp (RealizationR27.U J a N j t) 2 (areaAt q) := by
  filter_upwards [horiz J a hd j hs,ae_restrict_of_ae (Lemma15.spatial q J j)] with t ht hc
  exact SectionR27.mem a _ hc ht N

theorem collars (hd : Decay J a) (hs : Band S) (M : ℕ) :
    (∀ k, ∀ᵐ t ∂volume.restrict S,
      zero_mean (ChartR27.collar a M) (RealizationR27.U J a M k t)) ∧
    ∀ N ≥ M, AtlasR27.D a M ⊆ AtlasR27.D a N ∧ ∀ j, ∀ᵐ t ∂volume.restrict S,
      constant_tail (ChartR27.collar a M) (RealizationR27.U J a N j t - RealizationR27.U J a M j t) := by
  constructor
  · intro k
    filter_upwards [horiz J a hd k hs] with t ht
    exact TruncateR27.mean a M _ (ht.1.mono fun _ h => h.integrable (by norm_num))
  · intro N hN
    exact ⟨ChartR27.mono a hN,fun j => Eventually.of_forall fun t =>
      TruncateR27.constant a N M _⟩
#print axioms horiz
#print axioms mem
#print axioms collars
end ModelsR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
