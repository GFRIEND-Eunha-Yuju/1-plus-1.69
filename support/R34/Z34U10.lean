import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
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
namespace R34
open R33
open R32 R31
open R30
open R29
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
namespace Lemma10
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A summable majorant permits taking the row limit inside the sum. -/
theorem row_tsum {α : Type} (v : ℂ) (a : α) (F : ℕ → α → ℂ) (G : α → ℝ)
    (hG : Summable G) (hb : ∀ n i, ‖F n i‖ ≤ G i)
    (hl : ∀ i, Tendsto (fun n ↦ F n i) atTop (𝓝 (if i = a then v else 0))) :
    Tendsto (fun n ↦ ∑' i, F n i) atTop (𝓝 v) := by
  classical
  have h := tendsto_tsum_of_dominated_convergence (f := F) (g := fun i ↦ if i = a then v else 0)
    hG hl (Eventually.of_forall hb)
  rw [tsum_ite_eq a (fun _ ↦ v)] at h
  exact h

/-- The sum of the majorant bounds every row, independently of convergence. -/
theorem norm_row_tsum_le {α : Type} (F : ℕ → α → ℂ) (G : α → ℝ)
    (hG : Summable G) (hb : ∀ n i, ‖F n i‖ ≤ G i) (n : ℕ) :
    ‖∑' i, F n i‖ ≤ ∑' i, G i :=
  tsum_of_norm_bounded hG.hasSum (hb n)

/-- The same uniform bound holds for the limit of the row sums. -/
theorem norm_row_limit_le {α : Type} (v : ℂ) (a : α) (F : ℕ → α → ℂ) (G : α → ℝ)
    (hG : Summable G) (hb : ∀ n i, ‖F n i‖ ≤ G i)
    (hl : ∀ i, Tendsto (fun n ↦ F n i) atTop (𝓝 (if i = a then v else 0))) :
    ‖v‖ ≤ ∑' i, G i :=
  le_of_tendsto (row_tsum v a F G hG hb hl).norm
    (Eventually.of_forall (norm_row_tsum_le F G hG hb))

#print axioms row_tsum
#print axioms norm_row_tsum_le
#print axioms norm_row_limit_le

end Lemma10
end R34
end GoldbachBelowTwo.Hydra051.Independent
