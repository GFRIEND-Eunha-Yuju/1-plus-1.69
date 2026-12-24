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

namespace W15

open R18.ClassicalTrace
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q]

/-- The opposite-sign kernel cancels the continuous spectral density at every
real parameter, including zero. The two columns use the same incident index. -/
theorem eis_mixed_true_term (J : Incident q) (h n : ℕ) (g : ℝ → ℂ) (j : J.ι) (t : ℝ) :
    conj (J.X t j (h : ℤ)) * J.Y t j (Kuz.signed true n) *
        ((Real.sqrt ((h : ℝ) * n) : ℂ) / (Real.cosh (Real.pi * t) : ℂ)) *
        P05.K true g t =
      conj (2 * (Real.sqrt h : ℂ) * J.X t j (h : ℤ)) *
        (2 * (Real.sqrt n : ℂ) * J.Y t j (Kuz.signed true n)) *
        (2 * ∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * t) x * g x / (x : ℂ)) := by
  have hc : (Real.cosh (Real.pi * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have he : Complex.cosh ((Real.pi : ℂ) * t) = (Real.cosh (Real.pi * t) : ℂ) := by
    rw [Complex.ofReal_cosh, Complex.ofReal_mul]
  simp only [P05.K, ↓reduceIte, he, Real.sqrt_mul (Nat.cast_nonneg h),
    Complex.ofReal_mul, map_mul, map_ofNat, Complex.conj_ofReal]
  field_simp [hc]
  ring

/-- Spatial normalization of the mixed Eisenstein contribution at the original
finite symmetric cutoff. No test, positivity or trace identity is needed. -/
theorem eis_mixed_true (A : Frame q true) (h n : ℕ) (g : ℝ → ℂ) (N : ℕ) :
    R18.ClassicalTrace.eis A true h n g N =
      (1 / (4 * Real.pi) : ℂ) * ∫ t in -(N : ℝ)..(N : ℝ), ∑ j : A.J.ι,
        conj (2 * (Real.sqrt h : ℂ) * A.J.X t j (h : ℤ)) *
          (2 * (Real.sqrt n : ℂ) * A.J.Y t j (Kuz.signed true n)) *
          (2 * ∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * t) x * g x / (x : ℂ)) := by
  unfold R18.ClassicalTrace.eis
  refine congrArg (fun z : ℂ => (1 / (4 * Real.pi) : ℂ) * z) ?_
  refine intervalIntegral.integral_congr fun t _ => Finset.sum_congr rfl fun j _ => ?_
  exact eis_mixed_true_term A.J h n g j t

#print axioms eis_mixed_true_term
#print axioms eis_mixed_true

end W15
end R20
end GoldbachBelowTwo.Hydra051.Independent
