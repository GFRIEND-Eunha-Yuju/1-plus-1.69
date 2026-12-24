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
namespace R22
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

namespace Piece10

/-- Integral translations conjugated by a scaling matrix lie in Γ₀(q). -/
theorem normalizes (q : ℕ) {σ : SL2R} (hσ : IsScalingMatrix q σ) (k : ℤ) :
    InGamma0 q (σ * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
      (ModularGroup.T ^ k) * σ⁻¹) := by
  let τ : SL2R := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (ModularGroup.T ^ k)
  have hτ (i j : Fin 2) :
      ent τ i j = ((!![1, k; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := by
    rw [← ModularGroup.coe_T_zpow]
    rfl
  refine ((hσ τ).mpr ⟨k, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩).2
  all_goals simp [hτ]

/-- In either cusp chart the Poincaré series is invariant under integral translations. -/
theorem series_periodic (q : ℕ) [NeZero q] (b : Bool) (m : ℕ) (b' : Bool)
    (F : ℝ → ℂ) (k : ℤ) (z : ℍ) :
    Period21.series q m b' F (Period21.chart q b • ((ModularGroup.T ^ k) • z)) =
      Period21.series q m b' F (Period21.chart q b • z) := by
  have h := Series21.invariant (normalizes q (Period21.valid b) k) m b' F
    (Period21.chart q b • z)
  rw [mul_smul, inv_smul_smul, mul_smul] at h
  exact h

#print axioms normalizes
#print axioms series_periodic

end Piece10
end R22
end GoldbachBelowTwo.Hydra051.Independent
