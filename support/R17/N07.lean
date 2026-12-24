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

namespace N07

open Review205 (shift)

/-- An integral right translation can be absorbed into the left Γ₀(q) factor. -/
theorem right (q : ℕ) (σ : SL2R) (hs : IsScalingMatrix q σ) (k : ℤ) (g : SL2R)
    (hg : InGamma0 q g) :
    ∃ g' : SL2R, InGamma0 q g' ∧ g' * σ = (g * σ) * shift (k : ℝ) := by
  have hδ : InGamma0 q (σ * shift (k : ℝ) * σ⁻¹) := by
    refine ((hs (shift (k : ℝ))).mpr ⟨k, ?_⟩).2
    simp [Review205.shift, ent]
  refine ⟨_, inGamma0_mul hg hδ, ?_⟩
  simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- Right translation preserves the first column and sends d to c k + d. -/
theorem entries (A : SL2R) (k : ℤ) :
    ent (A * shift (k : ℝ)) 0 0 = ent A 0 0 ∧
    ent (A * shift (k : ℝ)) 1 0 = ent A 1 0 ∧
    ent (A * shift (k : ℝ)) 1 1 = ent A 1 0 * (k : ℝ) + ent A 1 1 := by
  simp only [lsEnt_mul A]
  simp [Review205.shift, ent]

#print axioms right
#print axioms entries

end N07
end R17
end GoldbachBelowTwo.Hydra051.Independent
