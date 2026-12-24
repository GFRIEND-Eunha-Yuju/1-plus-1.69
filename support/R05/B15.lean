import Page151

/-! T17, p. 151, κ = 0. Complex linearity in the test function for the
positive sign at nonzero spectral parameter and for the holomorphic term. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ContDiff
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Z216.Fold.Print.T17
open Z216.Fold.Print (holo)
namespace GoldbachBelowTwo.Hydra051.Independent.B15
open FoldPairs

/-- Only apply the Gamma recurrence on the tail. In particular a negative
integral order is allowed, even if initial reciprocal Gamma values vanish. -/
private theorem invGamma_bound (w : ℂ) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(Complex.Gamma ((n:ℂ) + w + 1))⁻¹‖ ≤ C := by
  let u := fun n : ℕ => ‖(Complex.Gamma ((n:ℂ) + w + 1))⁻¹‖
  obtain ⟨N, hN⟩ := exists_nat_gt (-w.re)
  obtain ⟨C, hC⟩ := ((finite_Iic N).image u).bddAbove
  refine ⟨C, fun n => ?_⟩
  rcases le_total n N with hn | hn
  · exact hC ⟨n, hn, rfl⟩
  induction n, hn using Nat.le_induction with
  | base => exact hC ⟨N, mem_Iic.mpr (le_refl N), rfl⟩
  | succ n hn ih =>
    have hm : 1 ≤ ‖(n:ℂ) + w + 1‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      linarith [(Nat.cast_le.mpr hn : (N:ℝ) ≤ n)]
    have hz : (n:ℂ) + w + 1 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hm)
    rw [Nat.cast_succ, show (n:ℂ) + 1 + w + 1 = ((n:ℂ) + w + 1) + 1 by ring,
      Complex.Gamma_add_one _ hz, mul_inv_rev, norm_mul, norm_inv ((n:ℂ) + w + 1)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hm)).trans ih

/-- The defining J series converges uniformly on every compact subset of
the positive ray at any fixed complex order. -/
theorem continuousOn_besselJ_compact (w : ℂ) {S : Set ℝ} (hc : IsCompact S)
    (hs : S ⊆ Ioi 0) : ContinuousOn (besselJ w) S := by
  have hp (v : ℂ) : ContinuousOn (fun x : ℝ => ((x/2:ℝ):ℂ) ^ v) S := by
    intro x hx
    have h : ContinuousAt (fun y : ℝ => ((y/2:ℝ):ℂ)) x := by fun_prop
    exact (h.cpow (continuousAt_const (y := v))
      (Complex.ofReal_mem_slitPlane.mpr (half_pos (hs hx)))).continuousWithinAt
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (fun x : ℝ => ((x/2:ℝ):ℂ)^2) S by fun_prop)
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn (hp w)
  obtain ⟨C, hC⟩ := invGamma_bound w
  change ContinuousOn (fun x => ∑' n : ℕ, LocalJ.coeff n w x) S
  refine continuousOn_tsum (fun n => (continuousOn_const.mul (hp (2*(n:ℂ)+w))).div_const _)
    ((Real.summable_pow_div_factorial B).mul_right (D * C)) ?_
  intro n x hx
  have hz := Complex.ofReal_ne_zero.mpr (half_pos (show 0 < x from hs hx)).ne'
  have he : (2:ℂ) * n = ((2*n:ℕ):ℂ) := by simp
  unfold LocalJ.coeff
  rw [Complex.cpow_add _ _ hz, he, Complex.cpow_natCast, pow_mul, div_eq_mul_inv,
    mul_inv_rev, norm_mul, norm_mul, norm_pow (-1:ℂ), norm_neg, norm_one, one_pow, one_mul,
    norm_mul, norm_pow, norm_mul, norm_inv (n.factorial:ℂ), Complex.norm_natCast]
  calc
    _ ≤ (B ^ n * D) * (C * (n.factorial:ℝ)⁻¹) := by
      have hb := hB x hx
      have hd := hD x hx
      have hq := hC n
      have hd0 := (norm_nonneg _).trans hd
      have hb0 := (norm_nonneg _).trans hb
      have hq0 := (norm_nonneg _).trans hq
      gcongr
    _ = _ := by ring

variable {f g : ℝ → ℂ}

theorem test_add (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    FoldPairs.test (f + g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩

theorem test_smul (hf : FoldPairs.test f) (c : ℂ) : FoldPairs.test (c • f) := by
  have hs : tsupport (c • f) ⊆ tsupport f := tsupport_smul_subset_right (fun _ => c) f
  exact ⟨contDiff_const.smul hf.1, hf.2.1.mono' ((subset_tsupport _).trans hs), hs.trans hf.2.2⟩

/-- The factor 1/x is continuous on the test support, even if the
kernel has no extension to the origin. -/
private theorem integrable_weighted {F : ℝ → ℂ} (hf : FoldPairs.test f)
    (hF : ContinuousOn F (tsupport f)) :
    IntegrableOn (fun x => F x * f x / (x:ℂ)) (Ioi (0:ℝ)) := by
  have hc := (hF.mul hf.1.continuous.continuousOn).div Complex.continuous_ofReal.continuousOn
    (fun _ hx => Complex.ofReal_ne_zero.mpr (ne_of_gt (hf.2.2 hx)))
  have hS := hf.2.1.isCompact
  have hi := (hc.integrableOn_compact (μ := volume) hS).integrable_indicator hS.measurableSet
  refine hi.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro x _
  by_cases hx : x ∈ tsupport f
  · exact indicator_of_mem hx _
  · have hz : f x = 0 := by
      by_contra hn
      exact hx (subset_tsupport f hn)
    simp only [indicator_of_notMem hx, hz, mul_zero, zero_div]

theorem integrable_J (hf : FoldPairs.test f) (w : ℂ) :
    IntegrableOn (fun x => besselJ w x * f x / (x:ℂ)) (Ioi (0:ℝ)) :=
  integrable_weighted hf (continuousOn_besselJ_compact w hf.2.1.isCompact hf.2.2)

theorem integrable_J_sub (hf : FoldPairs.test f) (w : ℂ) :
    IntegrableOn (fun x => (besselJ w x - besselJ (-w) x) * f x / (x:ℂ)) (Ioi (0:ℝ)) :=
  integrable_weighted hf ((continuousOn_besselJ_compact w hf.2.1.isCompact hf.2.2).sub
    (continuousOn_besselJ_compact (-w) hf.2.1.isCompact hf.2.2))

private theorem integral_add_weighted (F : ℝ → ℂ) (a : ℂ)
    (hf : IntegrableOn (fun x => F x * f x / (x:ℂ)) (Ioi (0:ℝ)))
    (hg : IntegrableOn (fun x => F x * g x / (x:ℂ)) (Ioi (0:ℝ))) :
    a * (∫ x in Ioi (0:ℝ), F x * (f + g) x / (x:ℂ)) =
      a * (∫ x in Ioi (0:ℝ), F x * f x / (x:ℂ)) +
      a * (∫ x in Ioi (0:ℝ), F x * g x / (x:ℂ)) := by
  rw [← mul_add, ← integral_add hf hg]
  simp only [Pi.add_apply, mul_add, add_div]

private theorem integral_smul_weighted (F : ℝ → ℂ) (a c : ℂ) :
    a * (∫ x in Ioi (0:ℝ), F x * (c • f) x / (x:ℂ)) =
      c * (a * (∫ x in Ioi (0:ℝ), F x * f x / (x:ℂ))) := by
  simp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (F _) c, mul_div_assoc c]
  rw [integral_const_mul, mul_left_comm]

theorem transform_add (hf : FoldPairs.test f) (hg : FoldPairs.test g) {t : ℂ} (ht : t ≠ 0) :
    transform false (f + g) 0 t = transform false f 0 t + transform false g 0 t := by
  simp only [transform, Bool.false_eq_true, ite_false, ite_eq_right ht]
  exact integral_add_weighted _ _ (integrable_J_sub hf (2 * Complex.I * t))
    (integrable_J_sub hg (2 * Complex.I * t))

theorem transform_smul (f : ℝ → ℂ) (c : ℂ) {t : ℂ} (ht : t ≠ 0) :
    transform false (c • f) 0 t = c * transform false f 0 t := by
  simp only [transform, Bool.false_eq_true, ite_false, ite_eq_right ht]
  exact integral_smul_weighted _ _ c

theorem holo_add (hf : FoldPairs.test f) (hg : FoldPairs.test g) (k : ℕ) :
    holo (f + g) k = holo f k + holo g k :=
  integral_add_weighted _ _ (integrable_J hf ((k:ℂ)-1)) (integrable_J hg ((k:ℂ)-1))

theorem holo_smul (f : ℝ → ℂ) (c : ℂ) (k : ℕ) :
    holo (c • f) k = c * holo f k :=
  integral_smul_weighted (besselJ ((k:ℂ)-1)) (4 * Complex.I ^ k) c

end GoldbachBelowTwo.Hydra051.Independent.B15
