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

namespace Cell14

open scoped FourierTransform

variable {f : ℝ → ℂ} {C : ℝ}

private lemma deriv_zero_outside (hs : ∀ t, 1 / 2 ≤ |t| → f t = 0)
    (k : ℕ) (t : ℝ) (ht : 1 / 2 < |t|) : iteratedDeriv k f t = 0 := by
  have he : f =ᶠ[𝓝 t] (0 : ℝ → ℂ) := by
    filter_upwards [(continuous_abs.tendsto t).eventually (Ioi_mem_nhds ht)] with y hy
    exact hs y (le_of_lt hy)
  rw [he.iteratedDeriv_eq k, iteratedDeriv_const_zero]

private lemma integral_norm_le_half (g : ℝ → ℂ) (hg : ∀ t, 1 / 2 < |t| → g t = 0)
    (hb : ∀ t, ‖g t‖ ≤ C) : (∫ t, ‖g t‖) ≤ C := by
  let I := Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hz : ∀ t, t ∉ I → ‖g t‖ = 0 := by
    intro t ht
    rw [hg t (lt_of_not_ge fun h ↦ ht (abs_le.mp h)), norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hvol : volume.real I = 1 := by
    norm_num [I, Real.volume_real_Icc]
  calc
    _ ≤ ‖∫ t in I, ‖g t‖‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ C * volume.real I := by
      apply norm_setIntegral_le_of_norm_le_const (isCompact_Icc.measure_lt_top)
      intro t _
      rw [norm_norm]
      exact hb t
    _ = C := by rw [hvol, mul_one]

/-- For a function supported in the half interval, the two bounds can be checked there. -/
theorem compact_bounds_iff (hs : ∀ t, 1 / 2 ≤ |t| → f t = 0) (hC : 0 ≤ C) :
    ((∀ t, ‖f t‖ ≤ C) ∧ (∀ t, ‖iteratedDeriv 2 f t‖ ≤ C)) ↔
    ((∀ t, |t| ≤ 1 / 2 → ‖f t‖ ≤ C) ∧
      (∀ t, |t| ≤ 1 / 2 → ‖iteratedDeriv 2 f t‖ ≤ C)) := by
  constructor
  · rintro ⟨h₀, h₂⟩
    exact ⟨fun t _ ↦ h₀ t, fun t _ ↦ h₂ t⟩
  rintro ⟨h₀, h₂⟩
  constructor
  · intro t
    rcases le_or_gt |t| (1 / 2) with ht | ht
    · exact h₀ t ht
    rw [hs t ht.le, norm_zero]
    exact hC
  · intro t
    rcases le_or_gt |t| (1 / 2) with ht | ht
    · exact h₂ t ht
    rw [deriv_zero_outside hs 2 t ht, norm_zero]
    exact hC

/-- Quadratic decay of the Fourier transform at integer frequencies. -/
theorem compact_fourier_bound (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : ∀ t, 1 / 2 ≤ |t| → f t = 0) (hC : 0 ≤ C)
    (h₀ : ∀ t, ‖f t‖ ≤ C) (h₂ : ∀ t, ‖iteratedDeriv 2 f t‖ ≤ C) :
    ∀ l : ℤ, (1 + (l : ℝ) ^ 2) * ‖𝓕 f (l : ℝ)‖ ≤ 2 * C := by
  have hi : ∀ k : ℕ, k ≤ 2 → Integrable (iteratedDeriv k f) := by
    intro k _
    apply ((contDiff_infty.mp hf k).continuous_iteratedDeriv' k).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))
    intro t ht
    exact deriv_zero_outside hs k t (lt_of_not_ge fun h ↦ ht (abs_le.mp h))
  have hc : (4 * Real.pi ^ 2)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    nlinarith [Real.two_le_pi]
  have hf₂ : ContDiff ℝ 2 f := by simpa using (contDiff_infty.mp hf 2)
  intro l
  refine (Real.one_add_sq_mul_norm_fourier_le hf₂ hi (l : ℝ)).trans ?_
  rw [two_mul]
  apply add_le_add (integral_norm_le_half f (fun t ht ↦ hs t ht.le) h₀)
  exact (mul_le_mul_of_nonneg_left
    (integral_norm_le_half _ (deriv_zero_outside hs 2) h₂) (by positivity)).trans
      (mul_le_of_le_one_left hC hc)

/-- The same estimate assuming the norm bounds only on the closed interval. -/
theorem compact_fourier_bound_on (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : ∀ t, 1 / 2 ≤ |t| → f t = 0) (hC : 0 ≤ C)
    (h₀ : ∀ t, |t| ≤ 1 / 2 → ‖f t‖ ≤ C)
    (h₂ : ∀ t, |t| ≤ 1 / 2 → ‖iteratedDeriv 2 f t‖ ≤ C) :
    ∀ l : ℤ, (1 + (l : ℝ) ^ 2) * ‖𝓕 f (l : ℝ)‖ ≤ 2 * C := by
  obtain ⟨hb, hd⟩ := (compact_bounds_iff hs hC).mpr ⟨h₀, h₂⟩
  exact compact_fourier_bound hf hs hC hb hd

#print axioms deriv_zero_outside
#print axioms integral_norm_le_half
#print axioms compact_bounds_iff
#print axioms compact_fourier_bound
#print axioms compact_fourier_bound_on

end Cell14
end R21
end GoldbachBelowTwo.Hydra051.Independent
