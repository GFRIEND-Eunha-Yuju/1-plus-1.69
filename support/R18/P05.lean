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
namespace R18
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
namespace P05

/-- T17, p. 151, κ = 0. The argument of the punctured limit is real.
The opposite-sign transform (true) needs no exceptional value. -/
def K (b : Bool) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  if b then
    8 * Complex.cosh (Real.pi * z) *
      ∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * z) x * f x / (x : ℂ)
  else if z = 0 then
    limUnder (𝓝[≠] (0 : ℝ)) (fun t : ℝ ↦
      2 * Real.pi * Complex.I / (Real.sinh (Real.pi * t) : ℂ) *
        ∫ x in Ioi (0 : ℝ), (besselJ (2 * Complex.I * t) x -
          besselJ (-(2 * Complex.I * t)) x) * f x / (x : ℂ))
  else
    2 * Real.pi * Complex.I / Complex.sinh (Real.pi * z) *
      ∫ x in Ioi (0 : ℝ), (besselJ (2 * Complex.I * z) x -
        besselJ (-(2 * Complex.I * z)) x) * f x / (x : ℂ)

variable {f : ℝ → ℂ}

/-- The printed quotient on the punctured real line actually converges. -/
theorem real_limit (hf : FoldPairs.test f) :
    Tendsto (fun t : ℝ ↦ R10.G12.jRaw f t) (𝓝[≠] (0 : ℝ)) (𝓝 (K false f 0)) := by
  have he : K false f 0 = R10.G12.jZero f := by
    simp only [K, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_sinh, Complex.ofReal_mul]
    exact (R10.G12.zero_limit hf).limUnder_eq
  rw [he]
  exact R10.G12.zero_limit hf

theorem K_eq_transform (b : Bool) (hf : FoldPairs.test f) (z : ℂ) :
    K b f z = R10.Kuz.transform b f z := by
  cases b
  · by_cases hz : z = 0
    · subst z
      simp only [R10.Kuz.transform, Bool.false_eq_true, ↓reduceIte]
      exact tendsto_nhds_unique (real_limit hf) (R10.G12.zero_limit hf)
    · simp only [K, R10.Kuz.transform, R10.G12.jRaw, Bool.false_eq_true, ↓reduceIte, hz]
  · rfl

theorem K_cont_zero (hf : FoldPairs.test f) :
    ContinuousAt (K false f) 0 := by
  rw [show K false f = R10.Kuz.transform false f from funext (K_eq_transform false hf),
    R10.Kuz.normalized]
  exact FullTest.cont_zero hf

/-- Even agreement only near the real puncture determines the central value. -/
theorem unique_zero (hf : FoldPairs.test f) (g : ℝ → ℂ) (hc : ContinuousAt g 0)
    (hp : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t = R10.G12.jRaw f t) :
    g 0 = K false f 0 := by
  exact tendsto_nhds_unique ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' hp)
    (real_limit hf)

/-- For full complex equality the printed formulas must hold at every prescribed
point. Only real-axis continuity is required at the missing J value. -/
theorem unique (hf : FoldPairs.test f) (L : Bool → (ℝ → ℂ) → ℂ → ℂ)
    (hk : ∀ z : ℂ, L true f z = R10.G12.kRaw f z)
    (hj : ∀ z : ℂ, z ≠ 0 → L false f z = R10.G12.jRaw f z)
    (hc : ContinuousAt (fun t : ℝ ↦ L false f t) 0) (b : Bool) :
    L b f = K b f := by
  funext z
  cases b
  · by_cases hz : z = 0
    · subst z
      have he := unique_zero hf (fun t : ℝ ↦ L false f t) hc (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hj t (Complex.ofReal_ne_zero.mpr ht))
      simpa only [Complex.ofReal_zero] using he
    · rw [hj z hz]
      simp only [K, Bool.false_eq_true, ↓reduceIte, hz, R10.G12.jRaw]
  · exact hk z

end P05
end R18
end GoldbachBelowTwo.Hydra051.Independent
