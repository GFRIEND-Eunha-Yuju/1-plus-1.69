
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
namespace GreenR31
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26 ColumnR26 LocalBoundR26 CollarR26
structure Geometry (A : Frame q true) where
  P : Scattering A.J.ι
  U : ℕ → A.J.ι → ℝ → ℍ → ℂ
  D : ℕ → Set ℍ
  cover : AECover (areaAt q) atTop D
  match_on : ∀ S, Band S → ∀ N j, ∀ᵐ p ∂(volume.restrict S).prod (areaAt q),
    p.2 ∈ D N → U N j p.1 p.2 = A.J.E j p.2 (spectral p.1)
  columns : ∀ S, Band S → ∀ N j, Column S (areaAt q) (U N j)
  collars : ∀ S, Band S → ∀ᶠ M in atTop, ∃ a : Collar A.J.ι (areaAt q) (D M),
    (∀ k, ∀ᵐ t ∂volume.restrict S, zero_mean a (U M k t)) ∧
    ∀ N ≥ M, D M ⊆ D N ∧
      ∀ j, ∀ᵐ t ∂volume.restrict S, constant_tail a (U N j t - U M j t)
  green : ∀ S, Band S → ∀ᶠ M in atTop, ∀ j k, ∀ᵐ p ∂sqμ S,
    ((p.1:ℂ)^2 - (p.2:ℂ)^2) *
      (∫ z, U M j p.1 z * conj (U M k p.2 z) ∂areaAt q) = FluxR26.flux P j k M p.1 p.2
  eigval : ℕ → ℝ
  green_cusp : ∀ S, Band S → ∀ᶠ M in atTop, ∀ i j, ∀ᵐ t ∂volume.restrict S,
    Complex.ofReal ((1/4 : ℝ) + t^2 - eigval i) *
      (∫ z, U M j t z * conj (A.C.form i z) ∂areaAt q) = 0

variable (c : Geometry A)
theorem ordinary (hs : Band S) :
    ∀ᶠ M in atTop, ∀ j k, ∀ᵐ p ∂sqμ S,
      (∫ z, c.U M j p.1 z * conj (c.U M k p.2 z) ∂areaAt q) = ms c.P j k M p := by
  filter_upwards [c.green S hs] with M hm
  intro j k
  unfold sqμ
  filter_upwards [hm j k,R26.Lemma04.off_diag S,R26.Lemma04.mem_prod S hs.seg.1] with p he hn hp
  exact BoundaryR26.solve _ _ _ _ (ScatterR26.positive hs hp.1) (ScatterR26.positive hs hp.2) hn _ he

theorem vanish (hs : Band S) :
    ∀ᶠ M in atTop, ∀ i j, ∀ᵐ t ∂volume.restrict S,
      (∫ z, c.U M j t z * conj (A.C.form i z) ∂areaAt q) = 0 := by
  filter_upwards [c.green_cusp S hs] with M hm
  exact fun i j => ResonanceR26.nonresonant hs (c.eigval i) _ (hm i j)
#print axioms ordinary
#print axioms vanish
end GreenR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
