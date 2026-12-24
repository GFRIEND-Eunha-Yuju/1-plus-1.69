import NegativeR25
import RevDenseR25
import Z25U18
import ReconR25
import CuspPatch24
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
namespace R25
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
namespace OneRayR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}
open ResidualR25
theorem spectral_law (p : ResidualR25.Positive) : SpectrumR25.Spectral := by
  intro q _
  obtain ⟨A,ho,hr⟩ := p q
  refine ⟨A, ?_⟩
  intro o
  cases o
  · have hm := NegativeR25.transfer ho
    refine ⟨hm,?_⟩
    intro X hx hk
    obtain ⟨hx',hk'⟩ := Lemma18.good_conj hx hk
    have t := RevDenseR25.flipped (A:=A) (X:=X) (hr _ hx' hk')
    exact ResidualR25.dense hm hx t
  · exact ⟨ho,fun X hx hk => ResidualR25.dense ho hx (hr X hx hk)⟩

theorem inversion (p : ResidualR25.Positive) : Adapt24.Inversion := ReconR25.inversion (spectral_law p)
theorem minus (p : ResidualR25.Positive) : Frames21.Row true := Adapt24.minus (inversion p)
#print axioms spectral_law
#print axioms inversion
#print axioms minus
end OneRayR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
