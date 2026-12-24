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
namespace Lemma11

lemma pole_exclusion (f : ℝ → ℂ) (d : ℕ → ℝ)
    (ha : ∀ k : ℕ, 0 < k → ∀ c : ℂ,
      Tendsto (fun t : ℝ => (t : ℂ)^k * f t) (𝓝[>] (0 : ℝ)) (𝓝 c) →
      Tendsto (fun n => (d n : ℂ)⁻¹ *
        ∫ t in Set.Ioc (d n / 2) (d n), (t : ℂ)^k * f t) atTop (𝓝 (c / 2)))
    (hv : ∀ k : ℕ, 0 < k → ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun n => (SpectrumR25.factor : ℂ) * ((d (u n) : ℂ)⁻¹ *
        ∫ t in Set.Ioc (d (u n) / 2) (d (u n)), (t : ℂ)^k * f t)) atTop (𝓝 0)) :
    ∀ k : ℕ, 0 < k → ∀ c : ℂ,
      Tendsto (fun t : ℝ => (t : ℂ)^k * f t) (𝓝[>] (0 : ℝ)) (𝓝 c) → c = 0 := by
  intro k hk c hc
  obtain ⟨u, hu, hvu⟩ := hv k hk
  have hsub := (ha k hk c hc).comp hu.tendsto_atTop
  have hzero : (SpectrumR25.factor : ℂ) * (c / 2) = 0 :=
    tendsto_nhds_unique (hsub.const_mul (SpectrumR25.factor : ℂ)) hvu
  have hne : (SpectrumR25.factor : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr SpectrumR25.pos.ne'
  by_contra h
  exact mul_ne_zero hne (div_ne_zero h two_ne_zero) hzero

#print axioms pole_exclusion

end Lemma11
end R31
end GoldbachBelowTwo.Hydra051.Independent
