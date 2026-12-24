import R08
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

namespace R22

variable (g : ℝ → ℂ)

/-- A fixed majorant is obtained by lifting a constant bound for the packet.
The cutoff η keeps this majorant compactly supported independently of the radius. -/
theorem exists_pos_norm_four_le (hg : FoldPairs.test g) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ξ : ℝ, ‖R19.Orbital19.four g r ξ‖ ≤ C := by
  obtain ⟨B, hB⟩ := hg.2.1.exists_bound_of_continuous hg.1.continuous
  have hb (x : ℝ) : ‖g x‖ ≤ ‖(B : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hB x).trans (le_abs_self B)
  let b : ℝ → ℂ := fun _ ↦ (B : ℂ)
  have hi : Integrable (R19.Orbital19.lifted b 0) :=
    (R19.Orbital19.smooth b contDiff_const 0).continuous.integrable_of_hasCompactSupport
      (R19.Orbital19.compact b 0)
  refine ⟨max 1 (∫ v : ℝ, ‖R19.Orbital19.lifted b 0 v‖),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro r ξ
  have hr : Integrable (R19.Orbital19.lifted g r) :=
    (R19.Orbital19.smooth g hg.1 r).continuous.integrable_of_hasCompactSupport
      (R19.Orbital19.compact g r)
  refine (Real.norm_fourier_le_integral_norm (R19.Orbital19.lifted g r) ξ).trans
    ((integral_mono hr.norm hi.norm ?_).trans (le_max_right _ _))
  intro v
  simp only [R19.Orbital19.lifted, b, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
    (norm_nonneg _)

/-- Below the lower bound on the first coordinate of the lifted support,
the entire Fourier slice vanishes. -/
theorem exists_pos_le_of_four_ne_zero (hg : FoldPairs.test g) :
    ∃ a : ℝ, 0 < a ∧ ∀ r ξ : ℝ, R19.Orbital19.four g r ξ ≠ 0 → a ≤ r := by
  obtain ⟨a, ha, hs⟩ := R20.R08.exists_pos_le_fst_tsupport_lifted g hg
  refine ⟨a, ha, ?_⟩
  intro r ξ hne
  by_contra hr
  apply hne
  have hz (v : ℝ) : R19.Orbital19.lifted g r v = 0 := by
    by_contra hv
    exact hr (hs (r, v) (subset_tsupport _ hv))
  simp [R19.Orbital19.four, Real.fourier_eq, hz]

#print axioms exists_pos_norm_four_le
#print axioms exists_pos_le_of_four_ne_zero

end R22
end R20
end GoldbachBelowTwo.Hydra051.Independent
