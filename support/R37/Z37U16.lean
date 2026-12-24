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
namespace R37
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
namespace Lemma16
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

variable {q : ℕ} [NeZero q]

/-- The raw cusp and continuation data of an arbitrary incident family, with
regularity and both Fourier expansions on one full-measure set for every cusp. -/
theorem catalog (J : Incident q) :
    Nonempty (Fintype J.ι) ∧
    (∀ j, IsScalingMatrix q (J.σ j)) ∧
    Review200.PrintedRaw.Covers q J.σ ∧
    (∀ j k, SameCusp q (J.σ j) (J.σ k) → j = k) ∧
    (∀ j z, MeromorphicOn (J.E j z) Set.univ ∧
      ∀ s : HalfPlane, HasSum (cosetTerm (J.hs j) z s) (J.E j z s.val)) ∧
    (∀ᵐ t : ℝ, ∀ j, (∀ z, AnalyticAt ℂ (J.E j z) (spectral t)) ∧
      Fourier t (fun z => J.E j z (spectral t)) (J.X t j) ∧
      Fourier t (fun z => J.E j (fricke q (NeZero.pos q) • z) (spectral t)) (J.Y t j)) :=
  ⟨⟨J.fin⟩, J.hs, J.hc, J.hi, J.cont, ae_all_iff.mpr J.coeff⟩

/-- For each cusp the exceptional set is independent of the spatial point. -/
theorem regular (J : Incident q) :
    ∀ j, ∀ᵐ t : ℝ, ∀ z, AnalyticAt ℂ (J.E j z) (spectral t) :=
  fun j => (J.coeff j).mono fun _ ht => ht.1

/-- Finitely many cusps share a single full-measure set of regular parameters. -/
theorem all (J : Incident q) :
    ∀ᵐ t : ℝ, ∀ j z, AnalyticAt ℂ (J.E j z) (spectral t) :=
  ae_all_iff.mpr (regular J)

/-- The chosen cusp reindexing works simultaneously at all spatial points. -/
theorem common (J : Incident q) :
    ∀ᵐ t : ℝ, ∀ j z,
      RealizationR27.E J j t z = Regular60.E (ExplicitR33.index J j) z (spectral t) :=
  ae_all_iff.mpr (ExplicitR33.agree J)

#print axioms catalog
#print axioms regular
#print axioms all
#print axioms common

end Lemma16
end R37
end GoldbachBelowTwo.Hydra051.Independent
