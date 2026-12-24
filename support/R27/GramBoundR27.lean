import UniformR27
import ModelsR27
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
namespace GramBoundR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 RealizationR27 ModelsR27 LocalBoundR26
variable (J : Incident q) (a : Atlas q J.ι) (P : Scattering J.ι)
def FiniteGreen : Prop := ∀ S, Band S → ∀ N j k, ∀ᵐ p ∂sqμ S,
    ((p.1:ℂ)^2 - (p.2:ℂ)^2) *
      (∫ z, RealizationR27.U J a N j p.1 z * conj (RealizationR27.U J a N k p.2 z) ∂areaAt q) =
        FluxR26.flux P j k N p.1 p.2

theorem single (h : FiniteGreen J a P) (hs : Band S) (N : ℕ) (j k : J.ι) :
    ∀ᵐ p ∂sqμ S,
      (∫ z, RealizationR27.U J a N j p.1 z * conj (RealizationR27.U J a N k p.2 z) ∂areaAt q) =
        ms P j k N p := by
  unfold sqμ
  filter_upwards [h S hs N j k,R26.Lemma04.off_diag S,R26.Lemma04.mem_prod S hs.seg.1] with p he hn hp
  exact BoundaryR26.solve _ _ _ _ (ScatterR26.positive hs hp.1) (ScatterR26.positive hs hp.2) hn _ he

theorem column (hd : Decay J a) (h : FiniteGreen J a P) (hs : Band S) (N : ℕ) (j : J.ι) :
    ColumnR26.Column S (areaAt q) (RealizationR27.U J a N j) := by
  have hm := ModelsR27.mem J a hd j hs N
  refine ⟨RealizationR27.meas J a N j S,hm,?_⟩
  obtain ⟨B,hB⟩ := UniformR27.kernel P j hs N
  refine ⟨B,UniformR27.bounded _ _ hm B ?_⟩
  filter_upwards [hB,single J a P h hs N j j] with p hp he
  rw [he]
  exact hp

#print axioms single
#print axioms column
end GramBoundR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
