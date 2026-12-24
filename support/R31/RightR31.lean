import TrialR31
import Z31U01
import Z31U02
import Z31U06
import Z31U10
import Z31U11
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
namespace RightR31
open R18.ClassicalTrace R26.ScatterR26
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {J : Incident q} {A : Frame q true} {S : Set ℝ}

def localSq (J : Incident q) (j : J.ι) (z : ℍ) := ∀ n : ℕ, MemLp
    (fun t => J.E j z (spectral t)) 2 (volume.restrict (Set.Icc (((n:ℝ)+1)⁻¹) (n+1:ℝ)))
def decay (J : Incident q) (j : J.ι) (z : ℍ) := ∀ k : ℕ, 0 < k →
    ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun n => TrialR31.trial J j k (u n) z) atTop (𝓝 0)

theorem bound {j : J.ι} {z : ℍ} (hm : localSq J j z) (hd : decay J j z) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ‖J.E j z (spectral t)‖ ≤ B := by
  rcases Lemma01.dichotomy (J.E j z) ((J.cont j z).1 _ (Set.mem_univ _)) with h|⟨k,hk,c,hc,ht⟩
  · exact h
  · exfalso
    apply hc
    refine Lemma11.pole_exclusion (fun t => J.E j z (spectral t)) Lemma04.scale ?_ ?_ k hk c ht
    · intro m _ a ha
      exact Lemma02.average _ a ha _ Lemma04.pos Lemma04.lim
        (fun n => Lemma10.compact_to_band hm m _ (Lemma04.pos n))
    · intro m hp
      obtain ⟨u,hu,h⟩ := hd m hp
      refine ⟨u,hu,?_⟩
      simp_rw [TrialR31.one] at h
      exact h

theorem mem {j : J.ι} {z : ℍ} (hm : localSq J j z) (hd : decay J j z)
    (hs : SpectrumR25.segment S) (hp : S ⊆ SpectrumR25.side true) :
    MemLp (fun t => J.E j z (spectral t)) 2 (volume.restrict S) :=
  Lemma06.positive_mem hm (bound hm hd) hs hp
#print axioms bound
#print axioms mem
end RightR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
