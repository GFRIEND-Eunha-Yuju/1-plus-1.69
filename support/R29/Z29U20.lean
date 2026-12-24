import GeoR29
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
namespace R29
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
namespace Lemma20

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {I : Type*} [Fintype I]

/-- Split the dependent row index into cusps and their local indices. -/
theorem sum_row (row : (Σ j, Fin (n j)) → ℂ) :
    (∑ p, row p) = ∑ j : ι, ∑ k : Fin (n j), row ⟨j, k⟩ :=
  Fintype.sum_sigma row

/-- Replace each cusp's row sum by its prescribed value. -/
theorem regroup_row (row : (Σ j, Fin (n j)) → ℂ) (F : ι → ℂ)
    (hF : ∀ j, (∑ k : Fin (n j), row ⟨j, k⟩) = F j) :
    (∑ p, row p) = ∑ j, F j :=
  (sum_row row).trans (Finset.sum_congr rfl fun j _ ↦ hF j)

/-- Reindex a finite sum by the given equivalence and split it by cusp. -/
theorem sum_equiv (e : (Σ j, Fin (n j)) ≃ I) (h : I → ℂ) :
    (∑ i : I, h i) = ∑ j : ι, ∑ k : Fin (n j), h (e ⟨j, k⟩) :=
  (Equiv.sum_comp e h).symm.trans (sum_row (fun p ↦ h (e p)))

/-- Sum the prescribed cusp totals over an arbitrary equivalent index type. -/
theorem regroup (e : (Σ j, Fin (n j)) ≃ I) (h : I → ℂ) (F : ι → ℂ)
    (hF : ∀ j, (∑ k : Fin (n j), h (e ⟨j, k⟩)) = F j) :
    (∑ i : I, h i) = ∑ j, F j :=
  (sum_equiv e h).trans (Finset.sum_congr rfl fun j _ ↦ hF j)

/-- The horizontal collar measure integrates over the oriented unit interval. -/
theorem integral_dx (u : ℝ → ℂ) :
    (∫ x : ℝ, u x ∂CollarR26.dx) = ∫ x in (0 : ℝ)..1, u x :=
  (intervalIntegral.integral_of_le (f := u) (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)).symm

#print axioms sum_row
#print axioms regroup_row
#print axioms sum_equiv
#print axioms regroup
#print axioms integral_dx

end Lemma20
end R29
end GoldbachBelowTwo.Hydra051.Independent
