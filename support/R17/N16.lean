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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace N16

/-- An integral Fourier mode is invariant under integral translations. -/
theorem eAdd_int_shift (n k : ℤ) (x : ℝ) :
    eAdd ((n : ℝ) * (x + (k : ℝ))) = eAdd ((n : ℝ) * x) := by
  rw [mul_add, Kl.eAdd_add, ← Int.cast_mul, HoloAL.eAdd_intCast, mul_one]

/-- The opposite mode cancels the real translation, leaving the rational phase. -/
theorem modulate (m n k : ℤ) (a c d x : ℝ) (hc : c ≠ 0) :
    eAdd ((m : ℝ) * (a / c)) * eAdd ((n : ℝ) * (x + (k : ℝ) + d / c)) *
      eAdd (-(n : ℝ) * x) = eAdd (((m : ℝ) * a + (n : ℝ) * d) / c) := by
  rw [mul_add (n : ℝ) (x + (k : ℝ)) (d / c), Kl.eAdd_add, eAdd_int_shift]
  simp only [← Kl.eAdd_add]
  apply congrArg eAdd
  field_simp
  ring

/-- Reducing the translated numerator gives the same phase after modulation. -/
theorem phase (m n k : ℤ) (a c d x : ℝ) (hc : c ≠ 0) :
    eAdd ((m : ℝ) * (a / c)) * eAdd ((n : ℝ) * ((d + c * k + c * x) / c)) *
      eAdd (-(n : ℝ) * x) = eAdd (((m : ℝ) * a + (n : ℝ) * d) / c) := by
  have h : (d + c * k + c * x) / c = x + (k : ℝ) + d / c := by
    apply (div_eq_iff hc).2
    rw [add_mul, div_mul_cancel₀ _ hc]
    ring
  rw [h]
  exact modulate m n k a c d x hc

#print axioms eAdd_int_shift
#print axioms modulate
#print axioms phase

end N16
end R17
end GoldbachBelowTwo.Hydra051.Independent
