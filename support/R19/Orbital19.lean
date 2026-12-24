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
namespace R19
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
namespace Orbital19

open scoped FourierTransform RealInnerProductSpace SchwartzMap
open Real
/-- Frequency is measured in turns. At the two heights u,w, it is
(w-u)/(2π). The factor √(1+s²) is absorbed before taking the transform. -/
def lifted (g : ℝ → ℂ) (r v : ℝ) : ℂ :=
  R17.N12.η v * (g (r * Real.sqrt (1 + v^2)) * (Real.sqrt (1+v^2):ℂ))

def four (g : ℝ → ℂ) (r ξ : ℝ) : ℂ := 𝓕 (lifted g r) ξ

def recover (g : ℝ → ℂ) (r s : ℝ) : ℂ :=
  ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ*s) : ℝ) : ℂ) * Complex.I) * four g r ξ

theorem smooth (g : ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (lifted g r) := by
  have t : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => r * Real.sqrt (1+v^2)) := by
    fun_prop (disch := intros; positivity)
  have m : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => Real.sqrt (1+v^2)) := by
    fun_prop (disch := intros; positivity)
  exact R17.N12.smooth_η.mul ((hg.comp t).mul (Complex.ofRealCLM.contDiff.comp m))

theorem compact (g : ℝ → ℂ) (r : ℝ) : HasCompactSupport (lifted g r) :=
  R17.N12.compact_η.mul_right

theorem inversion (g : ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (r s : ℝ) :
    recover g r s = lifted g r s := by
  let f : 𝓢(ℝ,ℂ) := (compact g r).toSchwartzMap (smooth g hg r)
  have hf : (f : ℝ → ℂ) = lifted g r := rfl
  have ht : Integrable (⇑(𝓕 f : 𝓢(ℝ,ℂ))) (volume : Measure ℝ) := (𝓕 f : 𝓢(ℝ,ℂ)).integrable
  rw [SchwartzMap.fourier_coe,hf] at ht
  have e := congrFun ((smooth g hg r).continuous.fourierInv_fourier_eq
    ((smooth g hg r).continuous.integrable_of_hasCompactSupport (compact g r)) ht) s
  rw [Real.fourierInv_eq'] at e
  unfold recover four
  simpa only [Real.inner_apply,smul_eq_mul,mul_comm s] using e

theorem right_inverse (g : ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ) :
    (∫ s : ℝ, recover g (x / Real.sqrt (1+s^2)) s / (Real.sqrt (1+s^2):ℂ)) = g x := by
  have e (s : ℝ) : recover g (x / Real.sqrt (1+s^2)) s / (Real.sqrt (1+s^2):ℂ) = R17.N12.η s * g x := by
    rw [inversion g hg,lifted,div_mul_cancel₀ _ (by positivity)]
    have h : (Real.sqrt (1+s^2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [← mul_assoc, mul_div_cancel_right₀ _ h]
  simp_rw [e]
  rw [MeasureTheory.integral_mul_const, R17.Bruhat.mass, one_mul]

#print axioms inversion
#print axioms right_inverse

end Orbital19
end R19
end GoldbachBelowTwo.Hydra051.Independent
