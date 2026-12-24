import GreenR31
import CrossR31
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
namespace R31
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
namespace RawR31
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 CutoffR27 IncomingR27 OrbitR27 DecomposeR27 LocalBoundR26
open RealizationR27

structure Exterior (A : Frame q true) where
  a : Atlas q A.J.ι
  P : Scattering A.J.ι
  measure : a.ν = VolumeR27.cyl A.J.ι
  orbits : Orbits A.J a
  modes : Expansion A.J a P

variable (b : Exterior A)
def MainGreen := ∀ S, Band S → ∀ j k, ∀ᵐ p ∂sqμ S,
    Tendsto (fun N => ((p.1:ℂ)^2 - (p.2:ℂ)^2) *
      gram b.a N (RealizationR27.E A.J j p.1) (RealizationR27.E A.J k p.2) -
      FluxR26.flux b.P j k N p.1 p.2) atTop (𝓝 0)

def CuspGreen := ∀ i j, ∀ᵐ t : ℝ, 0 < t →
    Tendsto (fun N => gram b.a N (RealizationR27.E A.J j t) (A.C.form i)) atTop (𝓝 0)

theorem freq (j : A.J.ι) (hs : Band S) :
    ∀ᵐ t ∂volume.restrict S, Stable A b.a b.P (RealizationR27.E A.J j t) j t := by
  have h := IncomingR27.regular A b.a b.P b.orbits b.measure b.modes j
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem hs.seg.1] with t ht hp
  exact ht (ScatterR26.positive hs hp)

theorem green (h : MainGreen b) : GramBoundR27.FiniteGreen A.J b.a b.P := by
  intro S hs M j k
  filter_upwards [h S hs j k,CrossR31.first (freq b j hs), CrossR31.second (freq b k hs)]
    with p hp hf hg
  exact LiftR27.identify b.a M hf.1 hg.1 hf.2.1.1 hg.2.1.1
    (SectionR27.mem b.a _ hf.1 hf.2.1 M) (SectionR27.mem b.a _ hg.1 hg.2.1 M)
    ((p.1:ℂ)^2 - (p.2:ℂ)^2) (fun N => FluxR26.flux b.P j k N p.1 p.2)
    (ShellR27.boundary b.P j k p.1 p.2 b.a b.measure _ _ hf.2.2 hg.2.2 M) hp

#print axioms freq
#print axioms green
end RawR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
