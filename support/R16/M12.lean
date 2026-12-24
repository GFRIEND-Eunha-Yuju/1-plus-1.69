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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace M12

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase

/-- Same-cusp sampling has finite support, including when either index vanishes. -/
theorem finite_samples (q h n : ℕ) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    {d : R8.E11.Moduli q | f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / d.val) ≠ 0}.Finite := by
  let ι : R8.E11.Moduli q → AdmC 1 := fun d ↦ ⟨d.val, d.property.1, Nat.coprime_one_right _⟩
  have hi : Function.Injective ι := fun _ _ e ↦
    Subtype.ext (congrArg (fun a : AdmC 1 ↦ a.val) e)
  refine ((H10.cutoff_finite 1 h n hf).preimage (Set.injOn_of_injective hi)).subset ?_
  intro d hd
  change H10.cutoff 1 h n f (ι d) ≠ 0
  simp only [H10.cutoff, ι, Nat.cast_one, Real.sqrt_one, mul_one]
  exact hd

/-- For positive indices each sampling node determines its modulus. -/
theorem inj_node (q : ℕ) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    Function.Injective (fun d : R8.E11.Moduli q ↦
      4 * Real.pi * Real.sqrt ((h : ℝ) * n) / d.val) := by
  have hp : 0 < 4 * Real.pi * Real.sqrt ((h : ℝ) * n) := by positivity
  intro a b e
  simp only [div_eq_mul_inv] at e
  exact Subtype.ext (Nat.cast_injective (R := ℝ) (inv_inj.mp (mul_left_cancel₀ hp.ne' e)))

#print axioms finite_samples
#print axioms inj_node

end M12
end R16
end GoldbachBelowTwo.Hydra051.Independent
