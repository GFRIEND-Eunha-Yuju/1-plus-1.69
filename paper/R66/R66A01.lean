import Bridge65
import Finish64

/-! A full-width ordinary lower sieve. A positive polynomial minorant evaluates
the two nested delay integrals at the actual supported sieve parameter. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.R66A01
open Real Finset Sift GoldbachBelowTwo.Sieve MeasureTheory intervalIntegral Filter
attribute [local irreducible] Mertens52.eps

private def poly (a : ℕ → ℚ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, (a i : ℝ) * x ^ i

private def acc (a : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => a i / ((i : ℚ)+1)

private def extend (d : ℚ) (a : ℕ → ℚ) : ℕ → ℚ
  | 0 => a 0 / d
  | i+1 => (a (i+1) + extend d a i) / d

/-- Truncating division by d-x drops only a nonnegative last monomial. -/
private theorem trunc (d : ℚ) (hd : d ≠ 0) (a : ℕ → ℚ) (n : ℕ)
    (ha : 0 ≤ extend d a n) {x : ℝ} (hx : 0 ≤ x) :
    (d-x) * poly (extend d a) (n+1) x ≤ poly a (n+1) x := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have h : (d-x) * poly (extend d a) (n+1) x +
      (extend d a n : ℝ) * x^(n+1) = poly a (n+1) x := by
    clear ha
    induction n with
    | zero =>
      simp [poly, extend]
      field_simp
      ring
    | succ i ih =>
      unfold poly at ih ⊢
      rw [sum_range_succ, sum_range_succ (f := fun j ↦ (a j : ℝ) * x^j) (n := i+1),
        extend, Rat.cast_div, Rat.cast_add, pow_succ x (i+1)]
      have h := div_mul_cancel₀ ((a (i+1) : ℝ) + extend d a i) hd'
      linarith only [ih, congrArg (fun y : ℝ ↦ y * x^(i+1)) h]
  have hp : 0 ≤ (extend d a n : ℝ) := by exact_mod_cast ha
  exact (le_add_of_nonneg_right (mul_nonneg hp (pow_nonneg hx _))).trans_eq h

private theorem primitive (a : ℕ → ℚ) (n : ℕ) (x : ℝ) :
    HasDerivAt (poly (acc a) (n+1)) (poly a n x) x := by
  have h : poly (acc a) (n+1) =
      fun y : ℝ ↦ ∑ i ∈ range n, (acc a (i+1) : ℝ) * y^(i+1) := by
    funext y
    simp [poly, sum_range_succ', acc]
  rw [h]
  refine HasDerivAt.fun_sum (A := fun i y ↦ (acc a (i+1) : ℝ) * y^(i+1)) ?_
  intro i _
  convert (((hasDerivAt_id' x).pow (i+1)).const_mul (acc a (i+1) : ℝ)) using 1
  simp only [acc, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one,
    Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp

private def coeff (i : ℕ) : ℚ := if i % 2 = 1 then 2 / (i : ℚ) else 0
private def a := extend 1 coeff
private def b := extend 3 (fun i ↦ 2 * acc a i)
private def c := extend 1 b
private def P := poly (acc a) 23
private def Q := poly (acc c) 24

private def v (t : ℝ) := (t-2)/t

private theorem v_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt v (2/t^2) t := by
  convert (((hasDerivAt_id' t).sub_const 2).div (hasDerivAt_id' t) ht.ne') using 1
  · rfl
  · ring

private theorem series (n : ℕ) (x : ℝ) :
    poly coeff (2*n) x = 2 * ∑ i ∈ range n, x^(2*i+1) / (2*(i:ℝ)+1) := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    unfold poly at ih ⊢
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    have h : (2*n+1)%2 = 1 := by omega
    simp [coeff, h]
    ring

private theorem inner_point {t : ℝ} (ht : 2 ≤ t) :
    poly a 22 (v t) * (2/t^2) ≤ log (t-1) / t := by
  have hp : 0 < t := by linarith
  have hx : 0 ≤ v t := div_nonneg (by linarith) hp.le
  have hy : v t < 1 := (div_lt_one hp).mpr (by linarith)
  have h := trunc 1 (by decide) coeff 21 (by decide +kernel) hx
  have hl := Real.sum_range_le_log_div hx hy 11
  rw [show (1+v t)/(1-v t) = t-1 by
    rw [div_eq_iff (sub_pos.mpr hy).ne']; unfold v; field_simp; ring] at hl
  rw [Rat.cast_one, show 21+1 = 2*11 by decide, series] at h
  have hk : (1-v t)*poly a 22 (v t) ≤ log (t-1) := by
    unfold a
    linarith only [h, hl]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hk hp.le)
  unfold v
  field_simp
  ring

private theorem inner_int {u : ℝ} (hu : 2 ≤ u) :
    IntervalIntegrable (fun t : ℝ ↦ log (t-1)/t) volume 2 u := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hu]
  refine ((continuousOn_id.sub continuousOn_const).log ?_).div continuousOn_id ?_
  · intro t ht
    show t-1 ≠ 0
    linarith only [ht.1]
  · intro t ht
    show t ≠ 0
    linarith only [ht.1]

private theorem integrated {d u : ℝ} (hu : d+2 ≤ u) (f : ℕ → ℚ) (n : ℕ) :
    IntervalIntegrable (fun t ↦ poly f n (v (t-d)) * (2/(t-d)^2)) volume (d+2) u ∧
    (∫ t in (d+2)..u, poly f n (v (t-d)) * (2/(t-d)^2)) =
      poly (acc f) (n+1) (v (u-d)) := by
  have hi : IntervalIntegrable (fun t ↦ poly f n (v (t-d)) * (2/(t-d)^2)) volume (d+2) u := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hu]
    have hp (t : ℝ) (ht : t ∈ Set.Icc (d+2) u) : t-d ≠ 0 := by linarith only [ht.1]
    have hv : ContinuousOn (fun t ↦ v (t-d)) (Set.Icc (d+2) u) := by
      exact ((continuousOn_id.sub continuousOn_const).sub continuousOn_const).div
        (continuousOn_id.sub continuousOn_const) hp
    have hc : Continuous (poly f n) := by unfold poly; fun_prop
    exact (hc.comp_continuousOn hv).mul (continuousOn_const.div
      ((continuousOn_id.sub continuousOn_const).pow 2) (fun t ht ↦ pow_ne_zero 2 (hp t ht)))
  refine ⟨hi, ?_⟩
  have hd : ∀ t ∈ Set.uIcc (d+2) u, HasDerivAt (fun x ↦ poly (acc f) (n+1) (v (x-d)))
      (poly f n (v (t-d)) * (2/(t-d)^2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hu] at ht
    have hp : 0 < t-d := by linarith only [ht.1]
    have hv := (v_deriv hp).comp t ((hasDerivAt_id' t).sub_const d)
    have h := (primitive f n ((v ∘ (fun y : ℝ ↦ y-d)) t)).comp t hv
    simpa [Function.comp_def] using h
  rw [integral_eq_sub_of_hasDerivAt hd hi, show d+2-d=2 by ring]
  have h : poly (acc f) (n+1) (v 2) = 0 := by
    simp [poly, v, sum_range_succ', acc]
  rw [h, sub_zero]

private theorem inner {u : ℝ} (hu : 2 ≤ u) :
    P (v u) ≤ ∫ t in (2:ℝ)..u, log (t-1)/t := by
  have h := integrated (d:=0) (u:=u) (by linarith) a 22
  simp only [zero_add, sub_zero] at h
  change poly (acc a) (22+1) (v u) ≤ _
  rw [← h.2]
  exact integral_mono_on hu h.1 (inner_int hu) (fun _ ht ↦ inner_point ht.1)

private theorem outer_point {t : ℝ} (ht : 3 ≤ t) :
    poly c 23 (v (t-1)) * (2/(t-1)^2) ≤ (1/t) *
      ∫ u in (2:ℝ)..(t-1), log (u-1)/u := by
  have hp : 0 < t-1 := by linarith
  have ht' : 0 < t := by linarith
  have hx : 0 ≤ v (t-1) := div_nonneg (by linarith) hp.le
  have hy : v (t-1) < 1 := (div_lt_one hp).mpr (by linarith)
  have h₁ := trunc 1 (by decide) b 22 (by decide +kernel) hx
  have h₂ := trunc 3 (by decide) (fun i ↦ 2 * acc a i) 22 (by decide +kernel) hx
  rw [Rat.cast_one] at h₁
  rw [Rat.cast_ofNat] at h₂
  have h₃ : (3-v (t-1))*((1-v (t-1))*poly c 23 (v (t-1))) ≤ 2*P (v (t-1)) := by
    refine (mul_le_mul_of_nonneg_left h₁ (by linarith)).trans (h₂.trans_eq ?_)
    simp only [poly, P, Rat.cast_mul, Rat.cast_ofNat, mul_sum, mul_assoc]
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (inner (show 2 ≤ t-1 by linarith))
    (by norm_num))
  refine (le_of_eq ?_).trans ((div_le_div_of_nonneg_right h₄
    (show 0 ≤ 2*t by positivity)).trans_eq (by ring))
  unfold v
  field_simp
  ring

private theorem outer {s : ℝ} (hs : 4 ≤ s) :
    Q (v (s-1-1)) ≤ ∫ t in (3:ℝ)..(s-1), (1/t) *
      ∫ u in (2:ℝ)..(t-1), log (u-1)/u := by
  have h := integrated (d:=1) (u:=s-1) (by linarith) c 23
  rw [show (1:ℝ)+2=3 by norm_num] at h
  change poly (acc c) (23+1) (v (s-1-1)) ≤ _
  rw [← h.2]
  refine integral_mono_on (by linarith) h.1 ?_ (fun _ ht ↦ outer_point ht.1)
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by linarith)]
  have hu : 2 ≤ s-2 := by linarith
  have hprim : ContinuousOn (fun w : ℝ ↦ ∫ u in (2 : ℝ)..w, log (u-1)/u)
      (Set.Icc 2 (s-2)) := by
    simpa [Set.uIcc_of_le hu] using
      intervalIntegral.continuousOn_primitive_interval' (inner_int hu) Set.left_mem_uIcc
  refine (continuousOn_const.div continuousOn_id (fun t ht ↦ ?_)).mul
    (hprim.comp (continuousOn_id.sub continuousOn_const) (fun t ht ↦ ?_))
  · show t ≠ 0
    linarith only [ht.1]
  · exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩

private theorem value :
    0.0552632651 ≤ Q (v (5.74383951-1-1)) := by
  have h : (552632651/10^10 : ℚ) ≤
      ∑ i ∈ range 24, acc c i * (174383951/374383951 : ℚ)^i := by decide +kernel
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at h'
  unfold Q poly
  rw [show v (5.74383951-1-1) = 174383951/374383951 by norm_num [v]]
  exact le_trans (by norm_num) h'

/-- The positive nested delay integral retained at the full ordinary level. -/
theorem correction :
    0.0552632651 ≤ ∫ t in (3:ℝ)..(5.74383951-1), (1/t) *
      ∫ u in (2:ℝ)..(t-1), log (u-1)/u :=
  value.trans (outer (by norm_num))

private theorem constant_lower : 3.56214474 ≤ cBuchstab := by
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57721564) 12).trans
    (exp_le_exp.mpr BD10.gamma_lower)
  unfold cBuchstab
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  norm_num [sum_range_succ, Nat.factorial]

private theorem logarithm : 1.556846830 ≤ log (5.74383951-1) := by
  let x : ℝ := 74383951/874383951
  have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 5
  rw [show (1+x)/(1-x) = (5.74383951-1)/2^2 by norm_num [x],
    log_div (by norm_num) (by norm_num), log_pow] at h
  norm_num [sum_range_succ, x] at h
  linarith only [h, log_two_gt_d9]

theorem buchstab_lower : 0.99977889 ≤ buchstabf cBuchstab 5.74383951 := by
  rw [buchstabf_eq_on_4_6 _ (by norm_num) (by norm_num)]
  exact le_trans (by norm_num)
    (mul_le_mul (div_le_div_of_nonneg_right constant_lower (by norm_num : (0:ℝ) ≤ 5.74383951))
      (add_le_add logarithm correction) (by norm_num) (div_nonneg cBuchstab_pos.le (by norm_num)))

variable {N : ℕ}

private def potential (i : ℕ) : ℝ := (i+2 : ℝ) * log (i+2 : ℝ)

/-- A discrete lower tangent for the reciprocal logarithm, with the linear
correction summed by the potential x log x. -/
private theorem kernel_credit (L : ℝ) (i : ℕ) :
    2*L + 1 - (potential (i+1) - potential i) ≤ L^2 * T09.kernel i := by
  let x := (i:ℝ)+2
  let y := log (max 2 (i+1) : ℕ)
  have hx : 0 < x := by unfold x; positivity
  have hp : 0 < (max 2 (i+1) : ℕ) := by omega
  have hy : 0 < y := log_pos (by exact_mod_cast (show 1 < max 2 (i+1) by omega))
  have hl : y ≤ log x := by
    refine log_le_log (by exact_mod_cast hp) ?_
    unfold x
    exact_mod_cast (show max 2 (i+1) ≤ i+2 by omega)
  have h := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [log_div hx.ne' (by positivity)] at h
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ x+1 by positivity)
  rw [mul_sub (x+1) (x/(x+1)), mul_div_cancel₀ _ (by positivity : x+1 ≠ 0)] at ht
  have hd : 1 + y ≤ potential (i+1) - potential i := by
    unfold potential
    rw [Nat.cast_succ, show (i:ℝ)+1+2=x+1 by unfold x; ring]
    change 1+y ≤ (x+1)*log (x+1)-x*log x
    linarith only [ht, hl]
  refine le_trans (show 2*L + 1 - (potential (i+1) - potential i) ≤ 2*L-y by
    linarith only [hd]) ?_
  change 2*L-y ≤ L^2 * y⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hy]
  linarith only [sq_nonneg (L-y)]

/-- The mass used in the actual test has an additional term of order N/log² N. -/
theorem mass (hn : threshold ≤ N) :
    (N:ℝ)/log N + 0.99999999999 * N / (log N)^2 ≤ T09.X N := by
  have hN := above hn
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hb := sum_le_exp_of_nonneg hl.le 3
  rw [exp_log hp] at hb
  norm_num [sum_range_succ, Nat.factorial] at hb
  have hbig : 4*log N + 2 ≤ 0.00000000001 * N := by
    linarith only [hb, K15.huge hn,
      mul_nonneg (sub_nonneg.mpr (K15.huge hn)) hl.le]
  have h := sum_le_sum (s := range (N-2)) fun i _ ↦ kernel_credit (log N) i
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_range_sub, ← mul_sum,
    potential, Nat.cast_sub (show 2 ≤ N by omega), Nat.cast_ofNat, sub_add_cancel,
    potential, Nat.cast_zero, zero_add] at h
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hl), mul_add, mul_div_cancel₀ _ (by positivity),
    show log N ^ 2 * ((N:ℝ)/log N) = N * log N by field_simp]
  unfold T09.X
  linarith only [h, hbig, Real.log_two_gt_d9]

def radius (N : ℕ) := (N:ℝ) ^ (0.499899:ℝ)

private theorem level_eq (hn : threshold ≤ N) :
    Kernel53.level N ordinary (radius N) = radius N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact max_eq_right (rpow_le_rpow_of_exponent_le hN (by norm_num [ordinary]))

private theorem parameter (hn : threshold ≤ N) :
    log (Kernel53.level N ordinary (radius N)) / log (Core53.z N ordinary) = 5.74383951 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp,
    mul_div_mul_right _ _ (log_pos hN).ne']
  norm_num [ordinary]

theorem factor (hn : threshold ≤ N) :
    0.9997788899 ≤ Kernel53.factor false N ordinary (radius N) := by
  have he : 25000 * Mertens52.eps ≤ 1 / 10^10 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995))
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false, parameter hn]
  linarith only [buchstab_lower, he]

open Kernel53 Charge55 Book52

/-- The widened test uses only the existing error sum, including the q=1 term. -/
theorem test_raw (hn : threshold ≤ N) (he : Even N) :
    Kernel53.factor false N ordinary (radius N) * (T09.X N * Q11.density (small N ordinary)) -
      3*totalErr N ≤ sift N ordinary := by
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hm : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 < N from above hn).le
  have hs : (1:ℕ) * Kernel53.level N ordinary (radius N) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rw [Nat.cast_one, one_mul, level_eq hn]
    exact le_rfl
  have h := T04.test_bound hn he ho (d:=1) (by decide) (Nat.coprime_one_left _)
    (fun _ _ ↦ Nat.coprime_one_left _) (D:=radius N) (Ux17.width_le hn hs)
    false (realAP N) (T09.X N)
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact Real.one_le_rpow hm (by norm_num)
  have hj : |T04.err (realAP N) (T09.X N) 1| ≤ totalErr N :=
    single_le_sum (f:=fun q ↦ |T04.err (realAP N) (T09.X N) q|) (fun _ _ ↦ abs_nonneg _) hi
  have hb : |T04.beta false N ordinary (radius N)| ≤ 2 :=
    (Ux04.beta_small hn he le_rfl _).trans
      (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have hk := mul_le_mul hb hj (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hk
  rw [Ideal53.price, Nat.totient_one, Nat.cast_one, div_one] at h
  unfold totalErr Ux17.E at *
  linarith only [(abs_le.mp h).1, (abs_le.mp hk).1, Test53.root hn he ho (radius N)]

theorem test_lower (hn : threshold ≤ N) (he : Even N) :
    0.9997788899 * (T09.X N * Q11.density (small N ordinary)) - 3*totalErr N ≤
      sift N ordinary := by
  have hm := mul_le_mul_of_nonneg_right (factor hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  linarith only [hm, test_raw hn he]

theorem base_lower (hn : threshold ≤ N) (he : Even N) :
    12.9023389317 * (H N + 0.99999999999 * (H N/log N)) ≤
      T09.X N * Q11.density (small N ordinary) := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := mul_le_mul (mass hn) (BE03.density hn he) (by positivity) (BL01.mass_nonneg N)
  have h₁ : ((N:ℝ)/log N + 0.99999999999 * N / (log N)^2) *
      (12.9023389317 * CN N / log N) =
      12.9023389317 * (H N + 0.99999999999 * (H N/log N)) := by unfold H; ring
  rw [h₁] at h
  exact h

/-- Both the principal coefficient and the positive next-order term survive
the error estimate. The bound is pointwise in N before applying BV. -/
theorem root_with_error (hn : threshold ≤ N) (he : Even N) :
    12.899486094 * (H N + H N / log N) - 3 * totalErr N < sift N ordinary := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hp := P13.hpos (above hn)
  have h := base_lower hn he
  linarith only [h, test_lower hn he, hp, div_pos hp hl]

theorem root (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    12.89948609 * (H N + H N / log N) < sift N ordinary := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hp := P13.hpos (above hn)
  linarith only [root_with_error hn he, Band55.small_error hn hb, hp, div_pos hp hl]

theorem ordinary_count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    12.89948609 * (H N + H N / log N) < ((V20.survivors N).card : ℝ) := by
  rw [← J11a.rough_eq hn]
  exact root hn he hb

/-- Keep the common mass in the positive root and all sixteen singleton charges
until subtraction. The net coefficient is 18 * 0.9997788899 - 13.6821527. -/
theorem shared_full (hn : threshold ≤ N) (he : Even N) :
    4.3138673182 * (T09.X N * Q11.density (small N ordinary)) +
      6.5609860237556561118 * H N + 5.3207547 * Third58.refund N -
      364.4528302 * totalErr N ≤ Budget64.S N := by
  rw [Budget64.S, ← BP16.ledger hn]
  linarith only [test_lower hn he, BE15.singles_upper hn he,
    Pool64.net hn he, BP17.explicit000 hn he]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.219964269555 * H N + 55.6589782452 * (H N / log N) +
      5.3207547 * Third58.refund N < Budget64.S N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hp := P13.hpos (above hn)
  linarith only [shared_full hn he, base_lower hn he, Band55.small_error hn hb, hp, div_pos hp hl]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.784801944463 := by
  have hp := P13.hpos (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have h := full hn he hb
  unfold Budget64.S at h
  unfold R
  linarith only [h, hp, hr, div_pos hp hl]

theorem balance (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Budget64.available N + 0.0040477636057 + 3.092165458 / log N < Budget64.balance N := by
  have hp := P13.hpos (above hn)
  have h : 62.219964269555 + 55.6589782452 / log N + 5.3207547 * Third58.refund N / H N <
      Budget64.S N / H N := by
    rw [lt_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    convert full hn he hb using 1
    ring
  have hl : 0 < log N := by linarith only [K15.huge hn]
  rw [show 55.6589782452 / log N = 55.6589782452 * (log N)⁻¹ by ring] at h
  rw [show 3.092165458 / log N = 3.092165458 * (log N)⁻¹ by ring]
  unfold Budget64.available Budget64.balance Budget64.rowFee
  linarith only [h, inv_pos.mpr hl]

open private Article169.R64A10.shared Article169.R64A10.balance from R64A10
open private Article169.BQ12.incl from Route60.Q12

/-- The coefficient of the common mass changes sign in the shared-reserve bound.
Here it is the upper bound on that mass which is needed. -/
theorem gap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      Budget64.S N < 110.3562426 * H N := by
  have hr := sum_le_sum_of_subset_of_nonneg (f := Article169.R64A10.reserve N)
    (Article169.BQ12.incl hn) (fun _ hp _ ↦ Article169.R64A10.reserve_nonneg hp)
  have hm := Article169.R64A10.balance hn
  rw [Pool64.first_cross, Pool60.second] at hm
  rw [Budget64.S, ← BP16.ledger hn, R64A01.price hn, Pool64.first_cross, Pool60.second]
  linarith only [Article169.R64A10.shared hn he, hr, hm, test_lower hn he,
    BE15.singles_upper hn he, Integrated56.product hn he,
    BP08.explicit_lower hn he, BQ11.explicit_one hn he, BQ11.explicit_two hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    BP17.explicit000 hn he, BP17.explicit_all hn he, Band55.small_error hn hb, P13.hpos (above hn)]

/-- Unconditional result for each sufficiently large even integer, with no
external distribution hypothesis and no averaging over targets. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    12.89948609 * (H N + H N / log N) < Book52.sift N ordinary ∧
    12.89948609 * (H N + H N / log N) < ((V20.survivors N).card : ℝ) ∧
    62.219964269555 * H N + 55.6589782452 * (H N / log N) +
      5.3207547 * Third58.refund N < Budget64.S N ∧
    Joint.Pooled N 1.784801944463 ∧
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      Budget64.S N < 110.3562426 * H N ∧
    Budget64.available N + 0.0040477636057 + 3.092165458 / log N < Budget64.balance N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨root hn he hb, ordinary_count hn he hb, full hn he hb, pooled hn he hb,
    gap hn he hb, balance hn he hb⟩


/- The loss in BE05.deficit can also be quantified without changing its grid.
This argument is separate from the full-width estimate above. -/
private theorem F_step {u t : ℝ} (ht : 2 ≤ t) (hu : t ≤ u+1) :
    (u+1-t)*(1-buchstabf cBuchstab u) ≤ t*(buchstabF cBuchstab t-1) := by
  have h : 1 ≤ buchstabF cBuchstab (u+1) := by
    simpa using External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF
      (show 1 ≤ u+1 by linarith) 0
  have hs := (buchstabF_sandwich cBuchstab_pos ht hu).2
  rw [add_sub_cancel_right] at hs
  linarith only [hs, mul_le_mul_of_nonneg_left h (show 0 ≤ u+1 by linarith)]

private theorem f_step {u t : ℝ} (ht : 2 ≤ t) (hu : t ≤ u+1) :
    (u+1-t)*(buchstabF cBuchstab u-1) ≤ t*(1-buchstabf cBuchstab t) := by
  have h : buchstabf cBuchstab (u+1) ≤ 1 := by
    simpa using External.buchstabSeriesPremise_proved.buchstabf_le_one_sub_sum
      (show 2 ≤ u+1 by linarith) 0
  have hs := (buchstabf_sandwich cBuchstab_pos ht hu).1
  rw [add_sub_cancel_right] at hs
  linarith only [hs, mul_le_mul_of_nonneg_left h (show 0 ≤ u+1 by linarith)]

/-- BE05 uses only F(6.6301) ≥ 1. Five positive delay increments give a
strict improvement even at that original point. -/
theorem saved_terminal : 0.00000008 ≤ buchstabF cBuchstab 6.6301 - 1 := by
  have h : 0.176 ≤ 1 - buchstabf cBuchstab 3 := by
    rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num), show (3:ℝ)-1=2 by norm_num]
    linarith only [mul_le_mul BL19.cBuchstab_upper log_two_lt_d9.le
      (log_nonneg (by norm_num)) (by norm_num)]
  linarith only [h,
    F_step (u:=3) (t:=3.726) (by norm_num) (by norm_num),
    f_step (u:=3.726) (t:=4.452) (by norm_num) (by norm_num),
    F_step (u:=4.452) (t:=5.178) (by norm_num) (by norm_num),
    f_step (u:=5.178) (t:=5.904) (by norm_num) (by norm_num),
    F_step (u:=5.904) (t:=6.6301) (by norm_num) (by norm_num)]

open private Article169.BE05.grid Article169.BE05.point Article169.BE05.bound
  Article169.BE05.gap from Route56.E05 in
theorem old_point : 0.999467305 ≤ buchstabf cBuchstab 5.6301 := by
  have h := Article169.BE05.grid 29 (by decide)
  rw [show (Article169.BE05.point 29 : ℝ) = 5.6301 by norm_num [Article169.BE05.point],
    show (Article169.BE05.bound 29 : ℝ) = 0.003532348 by
      norm_num [Article169.BE05.bound, List.getD], Article169.BE05.gap, buchstabDiff] at h
  linarith only [h, saved_terminal,
    (buchstabF_sandwich cBuchstab_pos (by norm_num : (2:ℝ) ≤ 5.6301)
      (by norm_num : (5.6301:ℝ) ≤ 6.6301)).2,
    show buchstabf cBuchstab (6.6301-1) = buchstabf cBuchstab 5.6301 by norm_num]

theorem old_level (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    12.89545288 * H N < Book52.sift N ordinary := by
  have h := Pair54.numeric hn he hb le_rfl (by norm_num [ordinary,shifted] : ordinary ≤ shifted)
    (BE03.density hn he) (Four54.at_parameter hn (s:=5.6301) (v:=0.999466305)
      (by norm_num [ordinary]) (by norm_num) (by norm_num [ordinary])
      (by linarith only [old_point])) (by norm_num) (by norm_num)
  linarith only [h, P13.hpos (above hn)]

/-- The upper function at the end of the new integration interval.
Use the inner polynomial directly, independently of the gap comparison. -/
theorem upper_floor : 1.003445 ≤ buchstabF cBuchstab (5.74383951-1) := by
  have hp : 0.3363247119 ≤ P (v (5.74383951-1-1)) := by
    have h : (3363247119/10^10 : ℚ) ≤
        ∑ i ∈ range 23, acc a i * (174383951/374383951 : ℚ)^i := by decide +kernel
    have h' := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at h'
    unfold P poly
    rw [show v (5.74383951-1-1) = 174383951/374383951 by norm_num [v]]
    exact le_trans (by norm_num) h'
  rw [buchstabF_eq_on_3_5 _ (by norm_num) (by norm_num)]
  refine le_trans ?_ (mul_le_mul (div_le_div_of_nonneg_right constant_lower (by norm_num))
    (add_le_add le_rfl (hp.trans (inner (by norm_num)))) (by norm_num)
    (div_nonneg cBuchstab_pos.le (by norm_num)))
  norm_num

/-- Actual gain of the Buchstab lower factor, independent of all rounding in
the previously certified f(5.6301) bound. -/
theorem widening :
    buchstabf cBuchstab 5.6301 + 0.00006821788 ≤ buchstabf cBuchstab 5.74383951 := by
  have h : buchstabf cBuchstab 5.6301 ≤ 1 := by
    simpa using External.buchstabSeriesPremise_proved.buchstabf_le_one_sub_sum
      (by norm_num : (2:ℝ) ≤ 5.6301) 0
  linarith only [h, upper_floor, (buchstabf_sandwich cBuchstab_pos
    (by norm_num : (2:ℝ) ≤ 5.6301) (by norm_num : (5.6301:ℝ) ≤ 5.74383951)).1]

theorem factor_gain (hn : threshold ≤ N) :
    Kernel53.factor false N ordinary (Root54.scale N) + 0.00006821788 ≤
      Kernel53.factor false N ordinary (radius N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have old : log (Kernel53.level N ordinary (Root54.scale N)) / log (Core53.z N ordinary) =
      5.6301 := by
    rw [Kernel53.level, Core53.z, Root54.scale,
      max_eq_right (rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary])),
      log_rpow hp, log_rpow hp, mul_div_mul_right _ _ (log_pos hN).ne']
    norm_num [ordinary]
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false, old, parameter hn]
  linarith only [widening]

/-- Improvement over the old unrounded price, with precisely the same width
budget on the progression errors. This is an alternative to the scalar root. -/
theorem retained (hn : threshold ≤ N) (he : Even N) :
    Ideal53.price false N 1 ordinary (Root54.scale N) (Abel54.mass N) +
      0.0008801701 * H N - 3 * totalErr N < sift N ordinary := by
  have h₄ : 4 ≤ N := tower_facts.2.1.trans hn
  rw [Ideal53.price, Sharp54.mass_eq h₄, Nat.totient_one, Nat.cast_one, div_one]
  have hg := mul_le_mul_of_nonneg_right (factor_gain hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hp := P13.hpos (above hn)
  linarith only [test_raw hn he, hg, base_lower hn he, hp, div_pos hp hl]

theorem retained_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Ideal53.price false N 1 ordinary (Root54.scale N) (Abel54.mass N) +
      0.00088017 * H N < sift N ordinary := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  linarith only [retained hn he, Band55.small_error hn hb, P13.hpos (above hn)]

#print axioms retained_eventual
#print axioms saved_terminal
#print axioms old_level
#print axioms correction
#print axioms mass
#print axioms root_with_error
#print axioms shared_full
#print axioms main
end Article169.R66A01

