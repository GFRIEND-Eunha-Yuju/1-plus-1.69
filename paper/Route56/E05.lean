import Route54.Four54
import Route55.L19

/-! The scaled difference of the two linear sieve functions is convex above two.
A composite trapezoidal estimate for its self-integral propagates upper bounds
from the first interval to the ordinary sieve parameter. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000
namespace Article169.BE05
open Real Finset Sift GoldbachBelowTwo.Sieve MeasureTheory intervalIntegral

private def gap (t : ℝ) := t * buchstabDiff cBuchstab t

variable {a b t : ℝ}

private theorem integrable (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable gap volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  have hc : ContinuousOn gap (Set.Ioi 0) :=
    continuousOn_id.mul ((buchstabF_continuousOn _).sub (buchstabf_continuousOn _))
  exact hc.mono fun x hx => show 0 < x by linarith only [ha, hx.1]

/-- The two delay equations give the same supporting slope at the interior point. -/
private theorem chord (ha : 2 ≤ a) (hat : a ≤ t) (htb : t ≤ b) :
    (b-a) * gap t ≤ (b-t) * gap a + (t-a) * gap b := by
  have hl : gap t ≤ gap a - (t-a) * buchstabDiff cBuchstab (t-1) := by
    unfold gap buchstabDiff
    linarith only [(buchstabF_sandwich cBuchstab_pos ha hat).2,
      (buchstabf_sandwich cBuchstab_pos ha hat).1]
  have hr : gap t ≤ gap b + (b-t) * buchstabDiff cBuchstab (t-1) := by
    unfold gap buchstabDiff
    linarith only [(buchstabF_sandwich cBuchstab_pos (ha.trans hat) htb).1,
      (buchstabf_sandwich cBuchstab_pos (ha.trans hat) htb).2]
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr htb),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hat)]

private theorem panel (ha : 2 ≤ a) :
    16 * (∫ t in a..a+1/8, gap t) ≤ gap a + gap (a+1/8) := by
  let b := a + 1/8
  have hab : a ≤ b := by unfold b; linarith
  have hi : IntervalIntegrable (fun t : ℝ => b-t) volume a b :=
    intervalIntegrable_const.sub intervalIntegrable_id
  have hj : IntervalIntegrable (fun t : ℝ => t-a) volume a b :=
    intervalIntegrable_id.sub intervalIntegrable_const
  have h := integral_mono_on hab ((integrable ha hab).const_mul (b-a))
    ((hi.mul_const (gap a)).add (hj.mul_const (gap b)))
    (fun _ ht => chord ha ht.1 ht.2)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hi.mul_const _) (hj.mul_const _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegrable_id, intervalIntegral.integral_sub
      intervalIntegrable_id intervalIntegrable_const, integral_id,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at h
  unfold b at h
  linarith only [h]

private theorem panels (ha : 2 ≤ a) (n : ℕ) :
    16 * (∫ t in a..a+(n:ℝ)/8, gap t) ≤ gap (a+(n:ℝ)/8) - gap a +
      2 * ∑ i ∈ range n, gap (a+(i:ℝ)/8) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have han : a ≤ a + (n:ℝ)/8 := le_add_of_nonneg_right (by positivity)
    have hs := ha.trans han
    rw [sum_range_succ, Nat.cast_succ, show a + ((n:ℝ)+1)/8 = a + n/8 + 1/8 by ring,
      ← integral_add_adjacent_intervals (integrable ha han) (integrable hs (by linarith))]
    linarith only [ih, panel hs]

/-- The unknown right endpoint also appears in the trapezoidal sum. -/
private theorem advance (ha : 2 ≤ a) :
    (16*a-1) * gap (a+1) ≤ gap a + 2 * ∑ j ∈ range 7, gap (a+((j:ℝ)+1)/8) := by
  have h := panels ha 8
  rw [sum_range_succ' (n := 7)] at h
  push_cast at h
  have he := buchstabDiff_self_integral cBuchstab (show 2 ≤ a+1 by linarith)
  rw [add_sub_cancel_right] at he
  change a * gap (a+1) = ∫ t in a..a+1, gap t at he
  rw [show (8:ℝ)/8 = 1 by norm_num, ← he, zero_div, add_zero] at h
  linarith only [h]

-- The last point is 5.6301. All upper bounds are recorded in billionths.
private def point (i : ℕ) : ℚ := 20051 / 10000 + (i:ℚ)/8

private def bound (i : ℕ) : ℚ :=
  (([3544874880, 3127224494, 2753458706, 2415309109, 2106723349, 1823143862,
    1561050065, 1317659859, 1085980573, 884294458, 716665753, 577276735, 461569280,
    365909247, 287356131, 223500591, 172447941, 132305097, 100963866, 76587387,
    57727260, 43230845, 32173843, 23810331, 17533563, 12850934, 9373542, 6803375,
    4913791, 3532348] : List ℕ).getD i 0 : ℚ) / 10^9

private def seed (x : ℚ) : ℚ :=
  let u := (x - 2)/x
  (3563/1000) * (1 - 2 * (u + u^3/3))

private theorem seeds : ∀ i ∈ range 8,
    2 ≤ point i ∧ point i ≤ 3 ∧ seed (point i) ≤ bound i := by
  decide +kernel

private theorem steps : ∀ i ∈ range 22,
    bound i + 2 * (∑ j ∈ range 7, bound (i+(j+1))) ≤
      (16 * point i - 1) * bound (i+8) := by
  decide +kernel

/-- On the first interval the gap is exactly c times one minus a logarithm. -/
private theorem initial {x : ℚ} (h₂ : 2 ≤ x) (h₃ : x ≤ 3) :
    gap x ≤ (seed x : ℝ) := by
  have hx : (2:ℝ) ≤ x := by exact_mod_cast h₂
  have hy : (x:ℝ) ≤ 3 := by exact_mod_cast h₃
  have hp : (0:ℝ) < x := by linarith
  let u := ((x:ℝ) - 2)/x
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx) hp.le
  have hu' : u < 1 := (div_lt_one hp).mpr (by linarith)
  have hr : (1+u)/(1-u) = (x:ℝ) - 1 := by
    rw [div_eq_iff (sub_pos.mpr hu').ne']
    unfold u
    field_simp
    ring
  have hl : 2 * (u + u^3/3) ≤ log ((x:ℝ)-1) := by
    have h := Real.sum_range_le_log_div hu hu' 2
    rw [hr] at h
    norm_num [sum_range_succ] at h
    linarith only [h]
  have hn : 0 ≤ 1 - 2 * (u + u^3/3) := by
    linarith only [hl, hy, log_le_sub_one_of_pos (show 0 < (x:ℝ)-1 by linarith)]
  have he : gap x = cBuchstab * (1 - log ((x:ℝ)-1)) := by
    rw [gap, buchstabDiff, buchstabF_on_zero_three _ hp hy,
      buchstabf_eq_on_2_4 _ hx (by linarith)]
    field_simp
  rw [he]
  unfold seed
  push_cast
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hl) cBuchstab_pos.le |>.trans
    (mul_le_mul_of_nonneg_right (BL19.cBuchstab_upper.trans (by norm_num)) hn)

private theorem grid (i : ℕ) (hi : i < 30) : gap (point i) ≤ (bound i : ℝ) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i < 8
    · obtain ⟨hx, hy, hb⟩ := seeds i (mem_range.mpr h)
      exact (initial hx hy).trans (Rat.cast_le.mpr hb)
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 8 := ⟨i-8, by omega⟩
    have hn : 2 ≤ (point n : ℝ) := by
      unfold point
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hadd (k : ℕ) : (point (n+k) : ℝ) = (point n : ℝ) + k/8 := by
      unfold point
      push_cast
      ring
    have ht := (Rat.cast_le (K := ℝ)).mpr (steps n (mem_range.mpr (by omega)))
    push_cast at ht
    have he : (point (n+8) : ℝ) = (point n : ℝ) + 1 := by rw [hadd]; norm_num
    rw [he]
    apply le_of_mul_le_mul_left _ (show 0 < 16 * (point n : ℝ) - 1 by linarith)
    refine (advance hn).trans (le_trans ?_ ht)
    refine add_le_add (ih n (by omega) (by omega)) (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j hj => ?_) (by norm_num))
    have hj' := mem_range.mp hj
    have hjb := ih (n+(j+1)) (by omega) (by omega)
    rw [hadd] at hjb
    push_cast at hjb
    exact hjb

/-- The upper function one unit later is at least one. Its delay equation
bounds the deficit of the lower function by the scaled gap divided by s+1. -/
theorem deficit {s : ℝ} (hs : 2 ≤ s) :
    (s+1) * (1 - buchstabf cBuchstab s) ≤ s * buchstabDiff cBuchstab s := by
  have h₁ : 1 ≤ buchstabF cBuchstab (s+1) := by
    simpa using External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF
      (show 1 ≤ s+1 by linarith) 0
  have h₂ := (buchstabF_sandwich cBuchstab_pos hs (show s ≤ s+1 by linarith)).2
  rw [add_sub_cancel_right] at h₂
  unfold buchstabDiff
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ s+1 by linarith)]

theorem ordinary_bound : 0.999467 ≤ buchstabf cBuchstab 5.6301 := by
  have h := grid 29 (by decide)
  rw [show (point 29 : ℝ) = 5.6301 by norm_num [point],
    show (bound 29 : ℝ) = 0.003532348 by norm_num [bound, List.getD], gap] at h
  linarith only [h, deficit (show (2:ℝ) ≤ 5.6301 by norm_num)]

theorem factor {N : ℕ} (hn : threshold ≤ N) :
    0.999466 ≤ Kernel53.factor false N ordinary (Root54.scale N) :=
  Four54.at_parameter hn (s := 5.6301) (by norm_num [ordinary]) (by norm_num)
    (by norm_num [ordinary]) (by linarith only [ordinary_bound])

/-- The same grid also improves the shifted cutoff, using its point at 4.6301. -/
theorem shifted_bound : 0.992321 ≤ buchstabf cBuchstab 4.6301 := by
  have h := grid 21 (by decide)
  rw [show (point 21 : ℝ) = 4.6301 by norm_num [point],
    show (bound 21 : ℝ) = 0.043230845 by norm_num [bound, List.getD], gap] at h
  linarith only [h, deficit (show (2:ℝ) ≤ 4.6301 by norm_num)]

theorem factor_shifted {N : ℕ} (hn : threshold ≤ N) :
    0.992320 ≤ Kernel53.factor false N shifted (Root54.scale N) :=
  Four54.at_parameter hn (s := 4.6301) (by norm_num [shifted]) (by norm_num)
    (by norm_num [shifted]) (by linarith only [shifted_bound])

end Article169.BE05
