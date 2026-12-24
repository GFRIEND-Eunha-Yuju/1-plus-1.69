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
namespace R21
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

namespace Cell08
open R18.ClassicalTrace
attribute [local instance] Incident.fin

variable {q : ℕ} [NeZero q]

/-- The continuous integrand in the mixed cutoff, summed over incident indices. -/
def cutoffIntegrand (A : Frame q true) (h n : ℕ) (P : ℂ → ℂ) (t : ℝ) : ℂ :=
  ∑ j : A.J.ι,
    conj (2 * (Real.sqrt h : ℂ) * A.J.X t j (h : ℤ)) *
      (2 * (Real.sqrt n : ℂ) * A.J.Y t j (Kuz.signed true n)) * P t

/-- At a fixed cutoff, strip summation passes through the Fourier pairing under
summability of the continuous integrands in L¹ on the cutoff interval. -/
theorem hasSum_cutoff {ι : Type*} [Countable ι] (A : Frame q true) (h n N : ℕ)
    {P : ℂ → ℂ} {F : ι → ℂ → ℂ}
    (hstrip : ∀ t : ℂ, |(Complex.I * t).re| ≤ 1 → HasSum (fun i ↦ F i t) (P t))
    (hint : ∀ i, IntegrableOn (cutoffIntegrand A h n (F i)) (Icc (-(N : ℝ)) N))
    (hsum : Summable fun i ↦ ∫ t in Icc (-(N : ℝ)) N, ‖cutoffIntegrand A h n (F i) t‖) :
    HasSum (fun i ↦ Fourier20.cutoff A h n (F i) N) (Fourier20.cutoff A h n P N) := by
  have hreal (t : ℝ) :
      HasSum (fun i ↦ cutoffIntegrand A h n (F i) t) (cutoffIntegrand A h n P t) := by
    unfold cutoffIntegrand
    exact hasSum_sum fun j _ ↦ (hstrip t (Joint20.strip_real t)).mul_left _
  have hcont := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Icc (-(N : ℝ)) N)) (F := fun i ↦ cutoffIntegrand A h n (F i))
    hint hsum
  have hN : -(N : ℝ) ≤ N := neg_le_self (Nat.cast_nonneg N)
  simp_rw [fun t ↦ (hreal t).tsum_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hN] at hcont
  unfold Fourier20.cutoff
  refine HasSum.add ?_ (hcont.mul_left (1 / (4 * Real.pi) : ℂ))
  exact hasSum_sum fun k _ ↦ (hstrip (A.t k) (Joint20.strip_frame A k)).mul_left _

#print axioms hasSum_cutoff
end Cell08
end R21
end GoldbachBelowTwo.Hydra051.Independent
