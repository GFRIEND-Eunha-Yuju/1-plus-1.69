import TrialR31
import Z31U07
import Z31U08
import Z31U03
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
namespace ShrinkR31
open R18.ClassicalTrace R26.ScatterR26
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {J : Incident q} {A : Frame q true} {S : Set ℝ}

open TrialR31
theorem estimate (hi : TrialR31.Isometry J) (j : J.ι) (k : ℕ) (hk : 0 < k) (n : ℕ) :
    MemLp (trial J j k n) 2 (areaAt q) ∧
      (∫ z, ‖trial J j k n z‖^2 ∂areaAt q) ≤ SpectrumR25.factor * Lemma04.scale n := by
  have hb : SpectrumR25.Sq (band n) (coeff J j k n) :=
    Lemma07.weight_sq j k _ (Lemma04.pos n)
  obtain ⟨ha,he⟩ := hi (coeff J j k n) _ (TrialR31.slice n) hb
  exact ⟨ha,he.le.trans (Lemma08.cost _ _ (Lemma04.pos n) (TrialR31.cost j hk n))⟩

theorem vanish (hi : TrialR31.Isometry J) (j : J.ι) (k : ℕ) (hk : 0 < k) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
    ∀ᵐ z ∂areaAt q,Tendsto (fun n => trial J j k (u n) z) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (areaAt q) := R6.area_finite (NeZero.pos q)
  have h := estimate hi j k hk
  exact Lemma03.vanish (trial J j k) (fun n => (h n).1)
    (Lemma08.tend_squeeze _ Lemma04.scale (fun n =>
      ⟨integral_nonneg (fun _ => sq_nonneg _),(h n).2⟩) Lemma04.lim)
#print axioms estimate
#print axioms vanish
end ShrinkR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
