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
namespace R21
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

namespace Cell13

open scoped FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set E} {P : E → ℝ → ℂ}

/-- Differentiating in the last variable preserves joint smoothness. -/
theorem contDiff_iteratedDeriv_last
    (hP : ContDiff ℝ (⊤ : ℕ∞) (fun z : E × ℝ ↦ P z.1 z.2)) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : E × ℝ ↦ iteratedDeriv n (P z.1) z.2) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hP
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    refine ContDiff.fderiv_apply (m := (⊤ : ℕ∞))
      (f := fun z : E × ℝ ↦ iteratedDeriv n (P z.1)) (g := Prod.snd) (k := fun _ ↦ 1)
      ?_ contDiff_snd contDiff_const le_rfl
    exact ih.comp (contDiff_fst.fst.prodMk contDiff_snd)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- All derivatives have the same closed interval as a support bound. -/
theorem tsupport_iteratedDeriv_subset_Icc
    (hvan : ∀ p v, 1 ≤ |v| → P p v = 0) (p : E) (n : ℕ) :
    tsupport (iteratedDeriv n (P p)) ⊆ Icc (-1) 1 := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    refine closure_minimal ?_ isClosed_Icc
    intro v hv
    have hlt : |v| < 1 := lt_of_not_ge fun h ↦ hv (hvan p v h)
    exact abs_le.mp hlt.le
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

/-- A uniform integral bound for each fixed order of differentiation. -/
theorem uniform_integral_norm_iteratedDeriv (hK : IsCompact K)
    (hP : ContDiff ℝ (⊤ : ℕ∞) (fun z : E × ℝ ↦ P z.1 z.2))
    (hvan : ∀ p v, 1 ≤ |v| → P p v = 0) (n : ℕ) :
    ∃ B : ℝ, ∀ p ∈ K, (∫ v, ‖iteratedDeriv n (P p) v‖) ≤ B := by
  have hc := (contDiff_iteratedDeriv_last hP n).continuous
  obtain ⟨A, hA⟩ := (hK.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨A * volume.real (Icc (-1 : ℝ) 1), ?_⟩
  intro p hp
  have hz : ∀ v, v ∉ Icc (-1 : ℝ) 1 → ‖iteratedDeriv n (P p) v‖ = 0 := by
    intro v hv
    exact norm_eq_zero.mpr (image_eq_zero_of_notMem_tsupport
      (fun h ↦ hv (tsupport_iteratedDeriv_subset_Icc hvan p n h)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top ?_
  intro v hv
  rw [norm_norm]
  exact hA (p, v) ⟨hp, hv⟩

/-- Uniform sixth-order Fourier decay on a compact parameter set. -/
theorem uniform_fourier_decay (hK : IsCompact K)
    (hP : ContDiff ℝ (⊤ : ℕ∞) (fun z : E × ℝ ↦ P z.1 z.2))
    (hvan : ∀ p v, 1 ≤ |v| → P p v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ ξ : ℝ, (1 + |ξ| ^ 6) * ‖𝓕 (P p) ξ‖ ≤ C := by
  obtain ⟨A, hA⟩ := uniform_integral_norm_iteratedDeriv hK hP hvan 0
  simp only [iteratedDeriv_zero] at hA
  obtain ⟨B, hB⟩ := uniform_integral_norm_iteratedDeriv hK hP hvan 6
  refine ⟨max 1 (A + ((2 * Real.pi) ^ 6)⁻¹ * B), lt_max_of_lt_left zero_lt_one, ?_⟩
  intro p hp ξ
  have hs : ContDiff ℝ (⊤ : ℕ∞) (P p) :=
    hP.comp ((contDiff_const (c := p)).prodMk contDiff_id)
  have hi : ∀ k ≤ (6 : ℕ), Integrable (iteratedDeriv k (P p)) := by
    intro k _
    have hc : Continuous (iteratedDeriv k (P p)) :=
      (contDiff_iteratedDeriv_last hP k).continuous.comp
        ((continuous_const (y := p)).prodMk continuous_id)
    exact hc.integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_iteratedDeriv_subset_Icc hvan p k))
  refine (Real.one_add_pow_mul_norm_fourier_le (contDiff_infty.mp hs 6) hi ξ).trans ?_
  exact le_max_of_le_right
    (add_le_add (hA p hp) (mul_le_mul_of_nonneg_left (hB p hp) (by positivity)))

#print axioms contDiff_iteratedDeriv_last
#print axioms tsupport_iteratedDeriv_subset_Icc
#print axioms uniform_integral_norm_iteratedDeriv
#print axioms uniform_fourier_decay

end Cell13
end R21
end GoldbachBelowTwo.Hydra051.Independent
