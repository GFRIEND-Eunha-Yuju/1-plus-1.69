import EKHolJoint051

/-! Dilation of the holomorphic transform on a test supported in `[1,2]`. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal.Book
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

/-- Substitute `t = x*y` in `dt/t`, then restrict to the unscaled support. -/
theorem holo_subst (k : Weights false) (η : ℝ → ℝ) (hs : tsupport η ⊆ Set.Icc (1:ℝ) 2)
    {x : ℝ} (hx : 0 < x) :
    Z216.Fold.Print.holo (fun t => (η (t/x) : ℂ)) k.val / (x:ℂ)^(k.val-1) =
      4 * Complex.I^k.val * ∫ y in Set.Icc (1:ℝ) 2,
        (besselJ ((k.val-1:ℕ):ℂ) (x*y) / (x:ℂ)^(k.val-1)) * ((η y:ℂ) / (y:ℂ)) := by
  have hk : 1 ≤ k.val := le_trans (by decide : 1 ≤ 2) k.property.2.1
  have ho : ((k.val-1:ℕ):ℂ) = (k.val:ℂ)-1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  let g (t : ℝ) := besselJ ((k.val-1:ℕ):ℂ) t * (η (t/x) : ℂ) / (t:ℂ)
  let G (y : ℝ) := (besselJ ((k.val-1:ℕ):ℂ) (x*y) / (x:ℂ)^(k.val-1)) * ((η y:ℂ) / (y:ℂ))
  have subst : (∫ t in Set.Ioi (0:ℝ), g t) = (x:ℂ) * ∫ y in Set.Ioi (0:ℝ), g (x*y) := by
    simpa only [mul_zero, Complex.real_smul] using (integral_comp_mul_left_Ioi' g 0 hx).symm
  have hz (y : ℝ) (hy : y ∉ Set.Icc (1:ℝ) 2) : G y = 0 := by
    have he : η y = 0 := by
      by_contra hn
      exact hy (hs (subset_tsupport η hn))
    simp only [G, he, Complex.ofReal_zero, zero_div, mul_zero]
  rw [Z216.Fold.Print.holo, ← ho, mul_div_assoc]
  apply congrArg (4 * Complex.I^k.val * ·)
  change (∫ t in Set.Ioi (0:ℝ), g t) / (x:ℂ)^(k.val-1) = ∫ y in Set.Icc (1:ℝ) 2, G y
  rw [subst, ← integral_const_mul, ← integral_div]
  calc
    _ = ∫ y in Set.Ioi (0:ℝ), G y := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hy' : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < y from hy).ne'
      dsimp only [g, G]
      rw [mul_div_cancel_left₀ y hx.ne', Complex.ofReal_mul]
      field_simp
    _ = ∫ y in Set.Icc (1:ℝ) 2, G y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hz y
        (fun h => hy (lt_of_lt_of_le zero_lt_one h.1)))).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm

#check holo_subst
#print axioms holo_subst
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
