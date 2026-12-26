import Route57.Base57

/-! Lower sieve for the unordered pair count of the first three ordinary labels. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.BG08
open Finset Real Sift Duo55 Charge55 Kernel53 Ideal53 GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps

variable {N : ℕ} {D : Finset ℕ → ℝ}

private theorem constant_lower : 3.562144 ≤ cBuchstab := by
  unfold cBuchstab
  have h := (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.57721564) 11).trans
    (exp_le_exp.mpr BD10.gamma_lower)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  norm_num [sum_range_succ, Nat.factorial]

private theorem log_lower : 0.50254707 ≤ log (2.6529261 - 1) := by
  let x : ℝ := (2.6529261 - 2) / 2.6529261
  have h := Real.sum_range_le_log_div (by norm_num [x] : 0 ≤ x) (by norm_num [x]) 5
  rw [show (1+x)/(1-x) = 2.6529261 - 1 by norm_num [x]] at h
  norm_num [sum_range_succ, x] at h ⊢
  linarith only [h]

/-- At the common pair radius the lower function is on its logarithmic branch. -/
theorem factor_lower (hn : threshold ≤ N) :
    0.674780 ≤ Kernel53.factor false N ordinary (Duo55.radius N) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hs : log (Kernel53.level N ordinary (Duo55.radius N)) / log (Core53.z N ordinary) =
      2.6529261 := by
    rw [BD06.level_eq_radius hn, Duo55.radius, Core53.z, log_rpow hp, log_rpow hp,
      div_eq_iff (mul_pos (by norm_num [ordinary]) (log_pos hN)).ne']
    unfold ordinary
    ring
  have h := mul_le_mul constant_lower log_lower (by norm_num) cBuchstab_pos.le
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false, hs]
  rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num)]
  rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]
  linarith only [h, Positive54.eps_small]

def loss (N : ℕ) (D : Finset ℕ → ℝ) (t : Finset ℕ) :=
  |test false N (modulus t) ordinary (D t) (realAP N) -
    price false N (modulus t) ordinary (D t) (T09.X N)|

/-- Each of the six keys pays one uniform absolute error for the lower test. -/
theorem error (hn : threshold ≤ N) (he : Even N)
    (hu : ∀ t ∈ duo N, (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤
      (N : ℝ)^(0.499899 : ℝ)) :
    (∑ t ∈ duo N, loss N D t) ≤ 18 * totalErr N := by
  have h : (∑ _k ∈ Double55.keys, ((1 : ℝ) + 2) * totalErr N) = 18 * totalErr N := by
    rw [sum_const, show Double55.keys.card = 6 by decide, nsmul_eq_mul]
    norm_num
    ring
  rw [← h]
  refine le_trans (b := ∑ k ∈ Double55.keys,
    ∑ t ∈ (duo N).filter (· ∈ Scheme53.eligible N k), loss N D t) ?_ (sum_le_sum ?_)
  · simp only [sum_filter]
    rw [sum_comm (s := Double55.keys)]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨k, hk, hk'⟩ := BD08.fits hn ht
    have hh := single_le_sum (f := fun j => if t ∈ Scheme53.eligible N j then loss N D t else 0)
      (fun _ _ => by split <;> [exact abs_nonneg _; exact le_rfl])
      (show k ∈ Double55.keys from List.mem_toFinset.mpr hk')
    rwa [ite_eq_left hk] at hh
  · intro k _
    refine BL17.marks_abs_sum (D := D) (k := k) hn (fun _ ht => (mem_filter.mp ht).2)
      (fun t ht => hu t (mem_filter.mp ht).1) false (by norm_num) ?_
    exact fun t _ => (Ux04.beta_small hn he le_rfl (D t)).trans
      (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

/-- The main terms for any admissible choice of radii bound the actual pair count. -/
theorem lower_transfer (hn : threshold ≤ N) (he : Even N)
    (hu : ∀ t ∈ duo N, (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤
      (N : ℝ)^(0.499899 : ℝ)) :
    (∑ t ∈ duo N, price false N (modulus t) ordinary (D t) (T09.X N)) -
      18 * totalErr N ≤ moments N := by
  rw [BD03.moments_eq hn, pairSum]
  refine le_trans (sub_le_sub le_rfl (error hn he hu)) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ => le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (D t)).1
  rw [loss, sub_le_comm]
  rw [abs_sub_comm]
  exact le_abs_self _

/-- The fixed radius lets the entire reciprocal pair mass enter with one factor. -/
theorem density_lower (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N ordinary) * 0.674780 * 0.0947369543 -
      18 * totalErr N ≤ moments N := by
  refine le_trans ?_ (lower_transfer (D := fun _ => Duo55.radius N) hn he
    (fun _ ht => BD06.size hn ht))
  refine sub_le_sub ?_ le_rfl
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hf := mul_le_mul_of_nonneg_left (factor_lower hn) hm
  refine (mul_le_mul hf (BD11.reciprocal_lower hn) (by norm_num)
    (mul_nonneg hm ((by norm_num : (0 : ℝ) ≤ 0.674780).trans (factor_lower hn)))).trans_eq ?_
  rw [reciprocal, mul_sum]
  exact sum_congr rfl fun t _ => by unfold price; ring

theorem base_lower (hn : threshold ≤ N) (he : Even N) :
    12.9023388 * H N ≤ T09.X N * Q11.density (small N ordinary) := by
  have hN : 1 < N := above hn
  have h4 : 4 ≤ N := by
    have h : (4 : ℝ) ≤ N := by
      linarith only [K15.huge hn, log_le_sub_one_of_pos (by positivity : (0 : ℝ) < N)]
    exact_mod_cast h
  have hx := Pair54.mass_lower hn
  rw [Sharp54.mass_eq h4] at hx
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  refine le_trans ?_ (mul_le_mul hx (BE03.density hn he) (by positivity) (BL01.mass_nonneg N))
  refine (mul_le_mul_of_nonneg_right (by norm_num :
    (12.9023388 : ℝ) ≤ 0.99999999 * 12.9023389317) (P13.hpos hN).le).trans_eq ?_
  unfold H
  ring

/-- Distribution error left explicit at the finite threshold. -/
theorem explicit_lower (hn : threshold ≤ N) (he : Even N) :
    0.82480267 * H N - 18 * totalErr N ≤ moments N := by
  linarith only [density_lower hn he, base_lower hn he, P13.hpos (above hn)]

theorem moments_lower_strong (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.82480266 * H N ≤ Duo55.moments N := by
  linarith only [explicit_lower hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem moments_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.7 * H N ≤ Duo55.moments N :=
  le_trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)
    (moments_lower_strong hn he hb)

open Filter in
theorem moments_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.82480266 * H N ≤ Duo55.moments N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact moments_lower_strong hn he hb

end Article169.BG08
