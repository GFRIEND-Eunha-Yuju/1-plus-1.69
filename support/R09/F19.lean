import Wave9
import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest


namespace F19

/-- A bounded solution of the radial ODE has uniformly bounded derivative on the tail. -/
theorem bounded_deriv {p v : ℝ → ℂ} {C : ℝ} (hp : ∀ y : ℝ, 1 ≤ y → ‖p y‖ ≤ C)
    (hv : ODE p v) (hb : ∃ M : ℝ, ∀ y : ℝ, 0 < y → ‖v y‖ ≤ M) :
    ∃ K : ℝ, ∀ y : ℝ, 1 ≤ y → ‖deriv v y‖ ≤ K := by
  obtain ⟨M, hM⟩ := hb
  have hC : 0 ≤ C := (norm_nonneg _).trans (hp 1 le_rfl)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 one_pos)
  refine ⟨M + M + C * M, ?_⟩
  intro y hy
  have hy0 : 0 < y := one_pos.trans_le hy
  have hstep : y ≤ y + 1 := le_add_of_nonneg_right zero_le_one
  have hl : y ∈ Icc y (y + 1) := left_mem_Icc.mpr hstep
  have hr : y + 1 ∈ Icc y (y + 1) := right_mem_Icc.mpr hstep
  have hs : Convex ℝ (Icc y (y + 1)) := convex_Icc _ _
  -- First mean value bound, using v'' = p v throughout this unit interval.
  have hd : ∀ t ∈ Icc y (y + 1),
      HasDerivWithinAt (deriv v) (p t * v t) (Icc y (y + 1)) t :=
    fun t ht ↦ (hv t (hy0.trans_le ht.1)).2.hasDerivWithinAt
  have hprod : ∀ t ∈ Icc y (y + 1), ‖p t * v t‖ ≤ C * M := by
    intro t ht
    rw [norm_mul]
    exact mul_le_mul (hp t (hy.trans ht.1)) (hM t (hy0.trans_le ht.1)) (norm_nonneg _) hC
  have hdiff : ∀ t ∈ Icc y (y + 1), ‖deriv v t - deriv v y‖ ≤ C * M := by
    intro t ht
    refine (hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun u ↦ p u * v u) hd hprod hl ht).trans ?_
    apply mul_le_of_le_one_right (mul_nonneg hC hM0)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [ht.2]
  -- Subtract the tangent slope and apply the mean value bound to the remainder.
  let r : ℝ → ℂ := fun t ↦ v t - t • deriv v y
  have hdr : ∀ t ∈ Icc y (y + 1),
      HasDerivWithinAt r (deriv v t - deriv v y) (Icc y (y + 1)) t := by
    intro t ht
    have hlin : HasDerivAt (fun u : ℝ ↦ u • deriv v y) (deriv v y) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (deriv v y)
    exact ((hv t (hy0.trans_le ht.1)).1.sub hlin).hasDerivWithinAt
  have hrem := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t ↦ deriv v t - deriv v y) hdr hdiff hl hr
  rw [add_sub_cancel_left, norm_one, mul_one] at hrem
  have heq : deriv v y = (v (y + 1) - v y) - (r (y + 1) - r y) := by
    dsimp only [r]
    rw [add_smul, one_smul]
    abel
  have hinc : ‖v (y + 1) - v y‖ ≤ M + M :=
    (norm_sub_le _ _).trans (add_le_add (hM _ (hy0.trans_le hstep)) (hM _ hy0))
  exact (congrArg norm heq).le.trans ((norm_sub_le _ _).trans (add_le_add hinc hrem))

end F19

#check @F19.bounded_deriv
#print axioms F19.bounded_deriv

end R9
end GoldbachBelowTwo.Hydra051.Independent
