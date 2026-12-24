import PublishedR40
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
namespace R41
open R40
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
namespace Lemma06
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem cut_bound {q : ℕ} [NeZero q] {f : ℍ → ℂ → ℂ}
    (hc : Continuous (Function.uncurry f))
    (hi : ∀ γ, InGamma0 q γ → ∀ z s, f (γ • z) s = f z s)
    {G : ℍ → ℂ} (hk : Small24.CompactMod q G) (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ z, G z ≠ 0 → ∀ s ∈ K, ‖f z s‖ ≤ C := by
  obtain ⟨L, hL, horbit⟩ := hk
  obtain ⟨C, hC⟩ := (hL.prod hK).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun z hz s hs ↦ ?_⟩
  obtain ⟨γ, hγ, hmem⟩ := horbit z hz
  rw [← hi γ hγ z s]
  exact hC (γ • z, s) ⟨hmem, hs⟩

#print axioms cut_bound

theorem cut_integrable {q : ℕ} [NeZero q] {f : ℍ → ℂ → ℂ}
    (hc : Continuous (Function.uncurry f))
    (hi : ∀ γ, InGamma0 q γ → ∀ z s, f (γ • z) s = f z s)
    {G : ℍ → ℂ} (hk : Small24.CompactMod q G) (hG : Integrable G (areaAt q)) (s : ℂ) :
    Integrable (fun z ↦ f z s * conj (G z)) (areaAt q) := by
  obtain ⟨C, hC⟩ := cut_bound hc hi hk {s} isCompact_singleton
  have hp : Continuous (fun z : ℍ ↦ (z, s)) := continuous_id.prodMk continuous_const
  have hf : Continuous (fun z ↦ f z s) := hc.comp hp
  refine (hG.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul
    (Complex.continuous_conj.comp_aestronglyMeasurable hG.aestronglyMeasurable)) ?_
  refine Eventually.of_forall fun z ↦ ?_
  rw [norm_mul, Complex.norm_conj]
  by_cases hz : G z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (hC z hz s (mem_singleton s)) (norm_nonneg _)

#print axioms cut_integrable

end Lemma06
end R41
end GoldbachBelowTwo.Hydra051.Independent
