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
namespace Lemma21

open R18.ClassicalTrace

/-- The meromorphic identity principle gives equality off the centre of each small disc.
Continuity of both representatives at the centre determines their values there. -/
theorem eq_of_halfPlane {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (he : ∀ s : ℂ, 1 < s.re → f s = g s) (z : ℂ)
    (ha : ContinuousAt f z) (hb : ContinuousAt g z) : f z = g z := by
  have h₂ : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hzero : meromorphicOrderAt (f - g) (2 : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [h₂.filter_mono nhdsWithin_le_nhds] with s hs
    exact sub_eq_zero.mpr (he s hs)
  have hz := (hf.sub hg).meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (mem_univ _) (mem_univ z) hzero
  have hfg : f =ᶠ[𝓝[≠] z] g := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz] with s hs
    exact sub_eq_zero.mp hs
  exact ((ha.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hb).mp hfg).eq_of_nhds

/-- Reflection on the spectral line at two points of continuity. -/
theorem reflect_of_continuousAt (f : ℂ → ℂ) (h : Meromorphic f)
    (hc : Meromorphic (fun s : ℂ ↦ conj (f (conj s))))
    (he : ∀ s : ℂ, 1 < s.re → f s = conj (f (conj s))) (t : ℝ)
    (ha : ContinuousAt f (spectral t)) (hb : ContinuousAt f (spectral (-t))) :
    f (spectral (-t)) = conj (f (spectral t)) := by
  have hs : conj (spectral (-t)) = spectral t := by
    apply Complex.ext <;> simp [spectral]
  have hcont : ContinuousAt (fun s : ℂ ↦ conj (f (conj s))) (spectral (-t)) :=
    Complex.continuous_conj.continuousAt.comp
      (ha.comp_of_eq Complex.continuous_conj.continuousAt hs)
  exact (eq_of_halfPlane h hc he _ hb hcont).trans (congrArg (fun s ↦ conj (f s)) hs)

/-- Reflection at a pair of analytic spectral points. -/
theorem reflect (f : ℂ → ℂ) (h : Meromorphic f)
    (hc : Meromorphic (fun s : ℂ ↦ conj (f (conj s))))
    (he : ∀ s : ℂ, 1 < s.re → f s = conj (f (conj s))) (t : ℝ)
    (ha : AnalyticAt ℂ f (spectral t)) (hb : AnalyticAt ℂ f (spectral (-t))) :
    f (spectral (-t)) = conj (f (spectral t)) :=
  reflect_of_continuousAt f h hc he t ha.continuousAt hb.continuousAt

#print axioms eq_of_halfPlane
#print axioms reflect_of_continuousAt
#print axioms reflect

end Lemma21
end R25
end GoldbachBelowTwo.Hydra051.Independent
