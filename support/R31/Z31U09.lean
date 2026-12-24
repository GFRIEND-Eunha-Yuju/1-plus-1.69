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
namespace R31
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
namespace Lemma09

lemma rectangles : ∀ n : ℕ,
    R26.ScatterR26.Band (Set.Icc (((n : ℝ) + 1)⁻¹) (n + 1 : ℝ)) := by
  intro n
  have hp : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨⟨measurableSet_Icc, n + 1, ?_⟩, (n + 1 : ℝ)⁻¹, inv_pos.mpr hp, fun _ hx ↦ hx.1⟩
  rw [Nat.cast_succ]
  exact Icc_subset_Icc ((neg_nonpos.mpr hp.le).trans (inv_pos.mpr hp).le) le_rfl

#print axioms rectangles

lemma positive_cover :
    Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Icc (((n : ℝ) + 1)⁻¹) (n + 1 : ℝ) := by
  ext x
  rw [Set.mem_Ioi, Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt (max x x⁻¹)
    have h : max x x⁻¹ ≤ (n : ℝ) + 1 := hn.le.trans (le_add_of_nonneg_right zero_le_one)
    exact ⟨n, inv_le_of_inv_le₀ hx ((le_max_right _ _).trans h), (le_max_left _ _).trans h⟩
  · rintro ⟨n, hn⟩
    exact R26.ScatterR26.positive (rectangles n) hn

#print axioms positive_cover

lemma aeglob {f : ℝ → ℂ}
    (hf : ∀ n : ℕ, MemLp f 2 (volume.restrict (Set.Icc (((n : ℝ) + 1)⁻¹) (n + 1 : ℝ)))) :
    AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) := by
  rw [positive_cover]
  exact AEStronglyMeasurable.iUnion fun n ↦ (hf n).aestronglyMeasurable

#print axioms aeglob

end Lemma09
end R31
end GoldbachBelowTwo.Hydra051.Independent
