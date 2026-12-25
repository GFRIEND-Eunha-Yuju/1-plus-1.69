import Heat60

/-! A two-dimensional Gaussian at reciprocal time. The two shifts are uniform:
they may both depend on time, and the second can vary independently in each row.
The summability statement holds at every positive time, before taking limits. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open HurwitzZeta Real Asymptotics Filter
open scoped Topology
namespace GoldbachBelowTwo.Hydra051.ThetaSmall60

variable {A B t : ℝ}

/-- Sum over the first coordinate after the second has been summed as a heat kernel. -/
def theta (A B a : ℝ) (b : ℤ → UnitAddCircle) (t : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-π * ((n : ℝ) + a) ^ 2 * A / t) * evenKernel (b n) (B / t)

private theorem gaussian_sum (hA : 0 < A) (ht : 0 < t) (a : ℝ) :
    HasSum (fun n : ℤ ↦ Real.exp (-π * ((n : ℝ) + a) ^ 2 * A / t))
      (evenKernel (a : UnitAddCircle) (A / t)) := by
  refine (hasSum_int_evenKernel a (div_pos hA ht)).congr_fun ?_
  intro n
  rw [mul_div_assoc]

private theorem scaled (hA : 0 < A) (ht : 0 < t) (a : UnitAddCircle) :
    |√(A / t) * evenKernel a (A / t) - 1| ≤ cosKernel 0 (t / A) - 1 := by
  simpa only [Real.sqrt_eq_rpow, one_div_div] using
    (Heat60.evenKernel_scaled_error a (div_pos hA ht))

/-- In particular the totalized sum is an ordinary absolutely convergent series. -/
theorem theta_summable (hA : 0 < A) (hB : 0 < B) (ht : 0 < t)
    (a : ℝ) (b : ℤ → UnitAddCircle) :
    Summable (fun n : ℤ ↦ Real.exp (-π * ((n : ℝ) + a) ^ 2 * A / t) *
      evenKernel (b n) (B / t)) := by
  have hv := Real.sqrt_pos.2 (div_pos hB ht)
  apply Summable.of_norm_bounded
    ((gaussian_sum hA ht a).mul_right (cosKernel 0 (t / B) / √(B / t))).summable
  intro n
  rw [norm_mul, norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀' hv).mpr ?_) (Real.exp_pos _).le
  have hx := abs_sub_le (√(B / t) * evenKernel (b n) (B / t)) 1 0
  rw [sub_zero, sub_zero, abs_one, abs_mul, abs_of_pos hv] at hx
  exact hx.trans ((add_le_add_left (scaled hB ht (b n)) 1).trans_eq (sub_add_cancel _ _))

/-- If the two one-dimensional errors are at most `E`, the relative error is
at most `(1 + E) * E + E`. No interchange of a limit and an infinite sum. -/
theorem theta_error (hA : 0 < A) (hB : 0 < B) (ht : 0 < t)
    (a : ℝ) (b : ℤ → UnitAddCircle) {E : ℝ}
    (ha : cosKernel 0 (t / A) - 1 ≤ E) (hb : cosKernel 0 (t / B) - 1 ≤ E) :
    |theta A B a b t / t - (√A * √B)⁻¹| ≤ (√A * √B)⁻¹ * ((1 + E) * E + E) := by
  let W := evenKernel (a : UnitAddCircle) (A / t)
  let u := √(A / t)
  let v := √(B / t)
  have hW : |u * W - 1| ≤ E := (scaled hA ht a).trans ha
  have hE : 0 ≤ E := (abs_nonneg _).trans hW
  have hW' : u * W ≤ 1 + E := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans hW)
  have hg := gaussian_sum hA ht a
  have hsum : HasSum (fun n : ℤ ↦ Real.exp (-π * ((n : ℝ) + a) ^ 2 * A / t) *
      evenKernel (b n) (B / t)) (theta A B a b t) := (theta_summable hA hB ht a b).hasSum
  have herr : |v * theta A B a b t - W| ≤ W * E := by
    rw [← Real.norm_eq_abs]
    refine ((hsum.mul_left v).sub hg).norm_le_of_bounded (hg.mul_right E) ?_
    intro n
    rw [mul_left_comm v, ← mul_sub_one, norm_mul, norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((scaled hB ht (b n)).trans hb) (Real.exp_pos _).le
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hd : 0 < √A * √B := by positivity
  have huv : u * v = (√A * √B) / t := by
    rw [show u = √A / √t from Real.sqrt_div hA.le _,
      show v = √B / √t from Real.sqrt_div hB.le _, div_mul_div_comm, Real.mul_self_sqrt ht.le]
  apply (le_inv_mul_iff₀ hd).mpr
  rw [← abs_of_pos hd, ← abs_mul]
  calc
    _ = |u * v * theta A B a b t - 1| := by
      rw [abs_of_pos hd, mul_sub, mul_inv_cancel₀ hd.ne', huv, div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ |u * v * theta A B a b t - u * W| + |u * W - 1| := abs_sub_le _ _ _
    _ ≤ (1 + E) * E + E := by
      refine add_le_add ?_ hW
      rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hu]
      exact (mul_le_mul_of_nonneg_left herr hu).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hW' hE)

private theorem rescale {p q C : ℝ} (hC : 0 < C) (ht : 0 < t) (hq : q ≤ p / A)
    (h : |cosKernel 0 (t / A) - 1| ≤ C * Real.exp (-p * (t / A))) :
    cosKernel 0 (t / A) - 1 ≤ C * Real.exp (-q * t) := by
  refine (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) hC.le))
  rw [← mul_div_assoc, ← div_mul_eq_mul_div, neg_div]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hq) ht.le

/-- A common exponential rate and threshold, uniform over both shifts. -/
theorem theta_exp_uniform (hA : 0 < A) (hB : 0 < B) :
    ∃ q D : ℝ, 0 < q ∧ 0 < D ∧ ∀ᶠ t : ℝ in atTop, ∀ (a : ℝ) (b : ℤ → UnitAddCircle),
      |theta A B a b t / t - (√A * √B)⁻¹| ≤ D * Real.exp (-q * t) := by
  obtain ⟨p,C,hp,hC,h⟩ := Heat60.cosKernel_exp_uniform
  let q := min (p / A) (p / B)
  have hq : 0 < q := lt_min (div_pos hp hA) (div_pos hp hB)
  refine ⟨q, (√A * √B)⁻¹ * ((1 + C) * C + C), hq, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_id.atTop_div_const hA).eventually h,
      (tendsto_id.atTop_div_const hB).eventually h] with t ht ha hb a b
  have eA := rescale hC ht (show q ≤ p / A from min_le_left _ _) (ha 0)
  have eB := rescale hC ht (show q ≤ p / B from min_le_right _ _) (hb 0)
  have hE : C * Real.exp (-q * t) ≤ C :=
    mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) ht.le))
  refine (theta_error hA hB ht a b eA eB).trans ?_
  rw [mul_assoc (√A * √B)⁻¹, add_mul ((1 + C) * C), mul_assoc (1 + C)]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_right (add_le_add_right hE 1) (by positivity)) _) (by positivity)

/-- Even the constant can be fixed before the exponent. The cutoff may depend
on the exponent, but is common to every real shift and every circle-valued row. -/
theorem theta_rpow_uniform (hA : 0 < A) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, ∀ᶠ t : ℝ in atTop, ∀ (a : ℝ) (b : ℤ → UnitAddCircle),
      |theta A B a b t / t - (√A * √B)⁻¹| ≤ D * t ^ r := by
  obtain ⟨q,D,hq,hD,h⟩ := theta_exp_uniform hA hB
  refine ⟨D,hD,fun r ↦ ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ),
      (isLittleO_exp_neg_mul_rpow_atTop hq r).def zero_lt_one] with t he ht hb a b
  rw [one_mul, norm_of_nonneg (Real.exp_pos _).le,
    norm_of_nonneg (Real.rpow_pos_of_pos ht r).le] at hb
  exact (he a b).trans (mul_le_mul_of_nonneg_left hb hD.le)

/-- Moving both shifts, without any measurability or regularity requirement. -/
theorem theta_moving_isBigO (hA : 0 < A) (hB : 0 < B) (a : ℝ → ℝ)
    (b : ℝ → ℤ → UnitAddCircle) (r : ℝ) :
    (fun t : ℝ ↦ theta A B (a t) (b t) t / t - (√A * √B)⁻¹) =O[atTop]
      (fun t : ℝ ↦ t ^ r) := by
  obtain ⟨D,_,h⟩ := theta_rpow_uniform hA hB
  apply IsBigO.of_bound D
  filter_upwards [h r, eventually_gt_atTop (0 : ℝ)] with t he ht
  rw [Real.norm_eq_abs, norm_of_nonneg (Real.rpow_pos_of_pos ht r).le]
  exact he (a t) (b t)

/-- Explicit series interface with a fixed first shift and an arbitrary row shift. -/
theorem theta_small_isBigO (hA : 0 < A) (hB : 0 < B) (a : ℝ)
    (b : ℤ → UnitAddCircle) (r : ℝ) :
    (fun t : ℝ ↦ (∑' n : ℤ, Real.exp (-π * ((n : ℝ) + a) ^ 2 * A / t) *
      evenKernel (b n) (B / t)) / t - (√A * √B)⁻¹) =O[atTop] (fun t : ℝ ↦ t ^ r) :=
  theta_moving_isBigO hA hB (fun _ ↦ a) (fun _ ↦ b) r

/-- The normalized limit, also for shifts chosen anew at every time. -/
theorem theta_tendsto (hA : 0 < A) (hB : 0 < B) (a : ℝ → ℝ)
    (b : ℝ → ℤ → UnitAddCircle) :
    Tendsto (fun t : ℝ ↦ theta A B (a t) (b t) t / t) atTop (𝓝 (√A * √B)⁻¹) := by
  apply tendsto_sub_nhds_zero_iff.mp
  exact (theta_moving_isBigO hA hB a b (-1)).trans_tendsto (tendsto_rpow_neg_atTop zero_lt_one)

#print axioms theta_summable
#print axioms theta_error
#print axioms theta_exp_uniform
#print axioms theta_rpow_uniform
#print axioms theta_moving_isBigO
#print axioms theta_small_isBigO
#print axioms theta_tendsto

end GoldbachBelowTwo.Hydra051.ThetaSmall60
