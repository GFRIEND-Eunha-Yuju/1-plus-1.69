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
namespace R20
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

namespace R26

open scoped FourierTransform SchwartzMap

/-- On the closed half-period, all nonzero translates vanish, including at the endpoints. -/
private theorem periodization_eq {F : ℝ → ℂ} (hzero : ∀ x : ℝ, 1 / 2 ≤ |x| → F x = 0)
    (θ : ℝ) (hθ : |θ| ≤ 1 / 2) :
    (∑' n : ℤ, F (θ + (n : ℝ))) = F θ := by
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn
    apply hzero
    obtain ⟨hl, hr⟩ := abs_le.mp hθ
    rcases (show n ≤ -1 ∨ 1 ≤ n by omega) with hn' | hn'
    · have h : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
      linarith [neg_le_abs (θ + (n : ℝ))]
    · have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
      linarith [le_abs_self (θ + (n : ℝ))]

/-- Positive-phase Fourier expansion on the full closed half-period. -/
theorem hasSum_fourier_exp (F : ℝ → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hzero : ∀ x : ℝ, 1 / 2 ≤ |x| → F x = 0) (θ : ℝ) (hθ : |θ| ≤ 1 / 2) :
    HasSum (fun p : ℤ ↦ 𝓕 F (p : ℝ) *
      Complex.exp (((2 * Real.pi * (p : ℝ) * θ : ℝ) : ℂ) * Complex.I)) (F θ) := by
  have hc : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)) ?_
    intro x hx
    exact hzero x (le_of_not_ge fun h ↦ hx (abs_le.mp h))
  let f : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hF
  have hsum : Summable (fun p : ℤ ↦ 𝓕 F (p : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have hseries : Summable (fun p : ℤ ↦ 𝓕 F (p : ℝ) * fourier p (θ : UnitAddCircle)) := by
    refine Summable.of_norm_bounded hsum.norm fun p ↦ ?_
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have hpoisson : (∑' n : ℤ, F (θ + (n : ℝ))) =
      ∑' p : ℤ, 𝓕 F (p : ℝ) * fourier p (θ : UnitAddCircle) :=
    f.tsum_eq_tsum_fourier θ
  have hphase (p : ℤ) : fourier p (θ : UnitAddCircle) =
      Complex.exp (((2 * Real.pi * (p : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  have hs := hseries.hasSum
  rw [← hpoisson, periodization_eq hzero θ hθ] at hs
  simp_rw [hphase] at hs
  exact hs

#print axioms hasSum_fourier_exp

end R26
end R20
end GoldbachBelowTwo.Hydra051.Independent
