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
namespace R26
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

/-- Uniform bounds for a finite family of C¹ entries on a compact positive interval. -/
theorem compact_bound {ι : Type} [Fintype ι] (Φ : ι → ι → ℝ → ℂ) (r R : ℝ) (hr : 0 < r)
    (h : ∀ j k, ContDiffOn ℝ 1 (Φ j k) (Ioi 0)) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ j k,
      (∀ t ∈ Icc r R, ‖Φ j k t‖ ≤ B) ∧
      ∀ t ∈ Icc r R, ∀ s ∈ Icc r R, ‖Φ j k t - Φ j k s‖ ≤ L * |t - s| := by
  have hsub : Icc r R ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hr.trans_le hx.1
  have uniform (f : ι → ι → ℝ → ℂ) (hf : ∀ j k, ContinuousOn (f j k) (Ioi 0)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j k, ∀ t ∈ Icc r R, ‖f j k t‖ ≤ C := by
    have hb (p : ι × ι) : ∃ c : ℝ, ∀ t ∈ Icc r R, ‖f p.1 p.2 t‖ ≤ c :=
      isCompact_Icc.exists_bound_of_continuousOn ((hf p.1 p.2).mono hsub)
    choose c hc using hb
    let d (p : ι × ι) := max 0 (c p)
    have hd (p : ι × ι) (_ : p ∈ Finset.univ) : 0 ≤ d p := le_max_left _ _
    refine ⟨∑ p, d p, Finset.sum_nonneg hd, ?_⟩
    intro j k t ht
    exact (hc (j, k) t ht).trans ((le_max_right _ _).trans
      (Finset.single_le_sum hd (Finset.mem_univ (j, k))))
  obtain ⟨B, hB, hb⟩ := uniform Φ (fun j k ↦ (h j k).continuousOn)
  obtain ⟨L, hL, hl⟩ := uniform (fun j k ↦ deriv (Φ j k))
    (fun j k ↦ (h j k).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
  refine ⟨B, L, hB, hL, fun j k ↦ ⟨hb j k, ?_⟩⟩
  intro t ht s hs
  have hd (x : ℝ) (hx : x ∈ Icc r R) : DifferentiableAt ℝ (Φ j k) x :=
    (h j k).differentiableOn_one.differentiableAt (isOpen_Ioi.mem_nhds (hsub hx))
  simpa only [Real.norm_eq_abs] using
    (convex_Icc r R).norm_image_sub_le_of_norm_deriv_le hd (hl j k) hs ht

#print axioms compact_bound

end Lemma20
end R26
end GoldbachBelowTwo.Hydra051.Independent
