import ThetaMellin60

/-! Split the entire Mellin part at one. The lower half of the modified
kernel is the inverse pullback of the upper half of the dual kernel. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open Set MeasureTheory
namespace GoldbachBelowTwo.Hydra051.ThetaSplit60

variable (P : WeakFEPair ℂ)

private def upper : ℝ → ℂ := (Ioi 1).indicator P.f_modif

private theorem modif_conv (s : ℂ) : MellinConvergent P.f_modif s :=
  (P.isStrongFEPair_toStrongFEPair.hasMellin s).1

private theorem upper_hasMellin (s : ℂ) : HasMellin (upper P) s
    (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * (P.f t - P.f₀)) := by
  constructor
  · have hm := modif_conv P s
    unfold MellinConvergent at hm
    simp_rw [MellinConvergent, upper, ← indicator_smul]
    exact hm.indicator measurableSet_Ioi
  · simp_rw [mellin, upper, ← indicator_smul, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr ht),
      indicator_of_notMem (notMem_Ioo_of_ge ht.le), add_zero, smul_eq_mul]

private theorem lower_eq (hk : P.k = 1) (hε : P.ε = 1) (t : ℝ) (ht : 0 < t) :
    P.f_modif t - upper P t = (t : ℂ) ^ (-1 : ℂ) • upper P.symm t⁻¹ := by
  unfold upper
  rcases lt_or_ge t 1 with h | h
  · have hi : 1 < t⁻¹ := (one_lt_inv₀ ht).mpr h
    have he := P.hf_modif_FE t⁻¹ (inv_pos.mpr ht)
    rw [one_div, inv_inv, hk, hε, one_mul, Real.rpow_one, Complex.ofReal_inv] at he
    rw [indicator_of_notMem (notMem_Ioi.mpr h.le), sub_zero, he, Complex.cpow_neg_one,
      indicator_of_mem (mem_Ioi.mpr hi)]
    rfl
  · have hi : t⁻¹ ≤ 1 := (inv_le_one₀ ht).mpr h
    rw [indicator_of_notMem (notMem_Ioi.mpr hi), smul_zero]
    rcases h.eq_or_lt with rfl | h'
    · simp [WeakFEPair.f_modif]
    · rw [indicator_of_mem (mem_Ioi.mpr h'), sub_self]

/-- Both tails use the original kernels with their constant terms subtracted.
This holds for every complex parameter, including the two poles of the unmodified Λ. -/
theorem Λ₀_split (hk : P.k = 1) (hε : P.ε = 1) (s : ℂ) :
    P.Λ₀ s = (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * (P.f t - P.f₀)) +
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ ((1 - s) - 1) * (P.g t - P.g₀)) := by
  have hf := upper_hasMellin P s
  have hg := upper_hasMellin P.symm (1 - s)
  have hd := (hasMellin_sub (modif_conv P s) hf.1).2
  have hl : mellin (fun t ↦ P.f_modif t - upper P t) s = mellin (upper P.symm) (1 - s) := by
    calc
      _ = mellin (fun t : ℝ ↦ (t : ℂ) ^ (-1 : ℂ) • upper P.symm t⁻¹) s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        exact congrArg (fun z : ℂ ↦ (t : ℂ) ^ (s - 1) • z) (lower_eq P hk hε t ht)
      _ = _ := by rw [mellin_cpow_smul, mellin_comp_inv, show -(s + -1) = 1 - s by ring]
  exact (sub_eq_iff_eq_add'.mp (hd.symm.trans hl)).trans (congrArg₂ (· + ·) hf.2 hg.2)

#print axioms Λ₀_split
end GoldbachBelowTwo.Hydra051.ThetaSplit60
