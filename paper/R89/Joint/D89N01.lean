import Close88
import A88N05
import A88N12
import C89N02
import Balance89
import R71A08
import R66A01
import A78N17
import Pooled79

/-! R89. A longer lower polynomial for the ordinary root, the corrected
full progression estimate and a common main term for the root and marks.
All estimates below use the original pointwise threshold. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.D89N01
open Real Finset Sift
open C89N03 (M T)
variable {N : ℕ}

section Delay
open GoldbachBelowTwo.Sieve MeasureTheory intervalIntegral
open private Article169.R66A01.poly Article169.R66A01.acc Article169.R66A01.coeff
  Article169.R66A01.a Article169.R66A01.b Article169.R66A01.c Article169.R66A01.v
  Article169.R66A01.trunc Article169.R66A01.series Article169.R66A01.inner_int
  Article169.R66A01.integrated from R66A01
open private Article169.A78N17.parameter Article169.A78N17.logarithm from A78N17
open private Article169.R70A08.c_lower from R70A08
attribute [local irreducible] Mertens52.eps

/- Extend the two polynomials of R66A01 from 23/24 to 47/48 terms.
The omitted term has the right sign at each of the three divisions. -/
private def P := Article169.R66A01.poly (Article169.R66A01.acc Article169.R66A01.a) 47
private def Q := Article169.R66A01.poly (Article169.R66A01.acc Article169.R66A01.c) 48

private theorem inner_point {t : ℝ} (ht : 2 ≤ t) :
    Article169.R66A01.poly Article169.R66A01.a 46 (Article169.R66A01.v t) * (2/t^2) ≤ log (t-1) / t := by
  have hp : 0 < t := by linarith
  have hx : 0 ≤ Article169.R66A01.v t := div_nonneg (by linarith) hp.le
  have hy : Article169.R66A01.v t < 1 := (div_lt_one hp).mpr (by linarith)
  have h := Article169.R66A01.trunc 1 (by decide) Article169.R66A01.coeff 45 (by decide +kernel) hx
  have hl := Real.sum_range_le_log_div hx hy 23
  rw [show (1+Article169.R66A01.v t)/(1-Article169.R66A01.v t) = t-1 by
    rw [div_eq_iff (sub_pos.mpr hy).ne']; unfold Article169.R66A01.v; field_simp; ring] at hl
  rw [Rat.cast_one, show 45+1 = 2*23 by decide, Article169.R66A01.series] at h
  have hk : (1-Article169.R66A01.v t)*Article169.R66A01.poly Article169.R66A01.a 46 (Article169.R66A01.v t) ≤ log (t-1) := by
    unfold Article169.R66A01.a
    linarith only [h, hl]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hk hp.le)
  unfold Article169.R66A01.v
  field_simp
  ring

private theorem inner {u : ℝ} (hu : 2 ≤ u) :
    P (Article169.R66A01.v u) ≤ ∫ t in (2:ℝ)..u, log (t-1)/t := by
  have h := Article169.R66A01.integrated (d:=0) (u:=u) (by linarith) Article169.R66A01.a 46
  simp only [zero_add, sub_zero] at h
  change Article169.R66A01.poly (Article169.R66A01.acc Article169.R66A01.a) (46+1) (Article169.R66A01.v u) ≤ _
  rw [← h.2]
  exact integral_mono_on hu h.1 (Article169.R66A01.inner_int hu) (fun _ ht ↦ inner_point ht.1)

private theorem outer_point {t : ℝ} (ht : 3 ≤ t) :
    Article169.R66A01.poly Article169.R66A01.c 47 (Article169.R66A01.v (t-1)) * (2/(t-1)^2) ≤ (1/t) *
      ∫ u in (2:ℝ)..(t-1), log (u-1)/u := by
  have hp : 0 < t-1 := by linarith
  have ht' : 0 < t := by linarith
  have hx : 0 ≤ Article169.R66A01.v (t-1) := div_nonneg (by linarith) hp.le
  have hy : Article169.R66A01.v (t-1) < 1 := (div_lt_one hp).mpr (by linarith)
  have h₁ := Article169.R66A01.trunc 1 (by decide) Article169.R66A01.b 46 (by decide +kernel) hx
  have h₂ := Article169.R66A01.trunc 3 (by decide) (fun i ↦ 2 * Article169.R66A01.acc Article169.R66A01.a i) 46 (by decide +kernel) hx
  rw [Rat.cast_one] at h₁
  rw [Rat.cast_ofNat] at h₂
  have h₃ : (3-Article169.R66A01.v (t-1))*((1-Article169.R66A01.v (t-1))*Article169.R66A01.poly Article169.R66A01.c 47 (Article169.R66A01.v (t-1))) ≤ 2*P (Article169.R66A01.v (t-1)) := by
    refine (mul_le_mul_of_nonneg_left h₁ (by linarith)).trans (h₂.trans_eq ?_)
    simp only [Article169.R66A01.poly, P, Rat.cast_mul, Rat.cast_ofNat, mul_sum, mul_assoc]
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (inner (show 2 ≤ t-1 by linarith))
    (by norm_num))
  refine (le_of_eq ?_).trans ((div_le_div_of_nonneg_right h₄
    (show 0 ≤ 2*t by positivity)).trans_eq (by ring))
  unfold Article169.R66A01.v
  field_simp
  ring

private theorem outer {s : ℝ} (hs : 4 ≤ s) :
    Q (Article169.R66A01.v (s-1-1)) ≤ ∫ t in (3:ℝ)..(s-1), (1/t) *
      ∫ u in (2:ℝ)..(t-1), log (u-1)/u := by
  have h := Article169.R66A01.integrated (d:=1) (u:=s-1) (by linarith) Article169.R66A01.c 47
  rw [show (1:ℝ)+2=3 by norm_num] at h
  change Article169.R66A01.poly (Article169.R66A01.acc Article169.R66A01.c) (47+1) (Article169.R66A01.v (s-1-1)) ≤ _
  rw [← h.2]
  refine integral_mono_on (by linarith) h.1 ?_ (fun _ ht ↦ outer_point ht.1)
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by linarith)]
  have hu : 2 ≤ s-2 := by linarith
  have hprim : ContinuousOn (fun w : ℝ ↦ ∫ u in (2 : ℝ)..w, log (u-1)/u)
      (Set.Icc 2 (s-2)) := by
    simpa [Set.uIcc_of_le hu] using
      intervalIntegral.continuousOn_primitive_interval' (Article169.R66A01.inner_int hu) Set.left_mem_uIcc
  refine (continuousOn_const.div continuousOn_id (fun t ht ↦ ?_)).mul
    (hprim.comp (continuousOn_id.sub continuousOn_const) (fun t ht ↦ ?_))
  · show t ≠ 0
    linarith only [ht.1]
  · exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩

private theorem correction :
    0.055264086530446909 ≤ ∫ t in (3:ℝ)..(5.74385099998851-1), (1/t) *
      ∫ u in (2:ℝ)..(t-1), log (u-1)/u := by
  have h : (55264086530446909/10^18 : ℚ) ≤
      ∑ i ∈ range 48, Article169.R66A01.acc Article169.R66A01.c i *
        (174385099998851/374385099998851 : ℚ)^i := by decide +kernel
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at h'
  refine le_trans ?_ (outer (by norm_num))
  unfold Q Article169.R66A01.poly
  rw [show Article169.R66A01.v (5.74385099998851-1-1) =
    174385099998851/374385099998851 by norm_num [Article169.R66A01.v]]
  exact le_trans (by norm_num) h'

theorem buchstab_lower : 0.9997789301557062 ≤ buchstabf cBuchstab 5.74385099998851 := by
  rw [buchstabf_eq_on_4_6 _ (by norm_num) (by norm_num)]
  exact le_trans (by norm_num)
    (mul_le_mul (div_le_div_of_nonneg_right Article169.R70A08.c_lower
      (by norm_num : (0:ℝ) ≤ 5.74385099998851))
      (add_le_add Article169.A78N17.logarithm correction) (by norm_num)
      (div_nonneg cBuchstab_pos.le (by norm_num)))

theorem factor_lower (hn : threshold ≤ N) :
    0.999778930155706 ≤ Kernel53.factor false N ordinary (A78N17.radius N) := by
  have he : 25000 * Mertens52.eps ≤ 1 / 10^16 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 9995))
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false, Article169.A78N17.parameter hn]
  linarith only [buchstab_lower, he]
end Delay

namespace Density
open Moment
open private Article169.BL11.box Article169.BL11.w Article169.BL11.box_mem
  Article169.BL11.window_sum Article169.BL11.mom Article169.BL11.b
  Article169.BL11.taylor_aux Article169.BL11.shift Article169.BL11.compare_factor
  Article169.BL11.zeta_bound from Route55.L11
variable {T : ℝ}

/- Sharpen the moment argument of BL11 at the available height.
For the shifted product in BE03 use 42/T and 157 Taylor terms,
with a uniform 10^(-60) allowance for each normalized moment. -/
private theorem moment_algebra {S B : ℝ} (hT : 10^61 ≤ T) {j : ℕ}
    (h : |S - T| ≤ 5)
    (hh : |(S * T^j - B) - (j:ℝ)/(j+1)*T^(j+1)| ≤ 5 * T^j) :
    |B / T^(j+1) - 1/((j:ℝ)+1)| ≤ 1/10^60 := by
  have ht : 0 < T := by linarith
  have E : B / T^(j+1) - 1/((j:ℝ)+1) =
      ((S-T)*T^j - ((S*T^j-B)-(j:ℝ)/(j+1)*T^(j+1)))/T^(j+1) := by
    rw [pow_succ]; field_simp; ring
  rw [E,abs_div,abs_of_pos (by positivity :0<T^(j+1)),div_le_iff₀ (by positivity)]
  have h₁ : |(S-T)*T^j| ≤ 5*T^j := by
    rw [abs_mul,abs_of_pos (by positivity : 0<T^j)]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  refine (abs_sub _ _).trans ((add_le_add h₁ hh).trans ?_)
  rw [pow_succ T]
  linarith only [mul_le_mul_of_nonneg_left hT (pow_nonneg ht.le j),pow_nonneg ht.le j]

private theorem moment_error (hT : 10^61 ≤ T) (j : ℕ) :
    |Article169.BL11.mom T j - 1/((j:ℝ)+1)| ≤ 1/10^60 := by
  have ht : 0 < T := by linarith
  have h := abs_le.mpr (show -5 ≤ (∑ p ∈ Article169.BL11.box T, Article169.BL11.w p) - T ∧
      (∑ p ∈ Article169.BL11.box T, Article169.BL11.w p) - T ≤ 5 by
    constructor <;> linarith only [(Article169.BL11.window_sum ht.le).1,(Article169.BL11.window_sum ht.le).2])
  have eq : Article169.BL11.mom T j = (∑ p ∈ Article169.BL11.box T, Article169.BL11.w p * (log p)^j) / T^(j+1) := by
    rw [Article169.BL11.mom,sum_div]
    refine sum_congr rfl fun p _ => ?_
    rw [Article169.BL11.w, div_pow, pow_succ (log p)]
    ring
  rw [eq]
  refine moment_algebra hT h ?_
  by_cases hj : j = 0
  · subst j; simp
  have hj' : 1 ≤ j := by omega
  have hh := M61.weighted_integral_error (E:=5) ht.le hj' (f:=fun u =>
      ∑ p ∈ Article169.BL11.box T, if log p ≤ u then Article169.BL11.w p else 0) (by
        intro u hu
        have e : (Article169.BL11.box T).filter (fun p : ℕ => log p ≤ u) = Article169.BL11.box u := by
          ext p
          by_cases hp : p.Prime
          · rw [mem_filter,Article169.BL11.box_mem hp,Article169.BL11.box_mem hp]
            exact and_iff_right_of_imp fun h => h.trans hu.2
          simp [Article169.BL11.box,Nat.mem_primesLE,hp]
        rw [← sum_filter,e]
        exact Article169.BL11.window_sum hu.1)
    (M60.layer_integrable (Article169.BL11.box T) Article169.BL11.w (fun p => log p) T j)
  rw [M60.layer_integral _ _ _ ht hj' (by
    intro p hp
    have pr := Nat.prime_of_mem_primesLE hp
    exact ⟨log_nonneg (by exact_mod_cast pr.one_le),(Article169.BL11.box_mem pr).mp hp⟩)] at hh
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at hh
  exact hh

/-- The Euler product uses shift 6/U, where U = T/7. -/
private def scale (T : ℝ) := T / (7)

private def coeff (j : ℕ) : ℚ := -((-42 : ℚ)^(j+1) / ((j+1).factorial : ℚ))

private theorem rescale (j : ℕ) :
    (coeff j : ℝ) = Article169.BL11.b j * (7 : ℝ)^(j+1) := by
  unfold coeff Article169.BL11.b
  push_cast
  rw [show (-42 : ℝ) = -6 * (7) by norm_num, mul_pow]
  ring

/-- The signed approximation and the absolute moment errors are evaluated together. -/
private theorem certificate :
    (∑ j ∈ range 157, (coeff j * (1 / ((j : ℚ) + 1)) + |coeff j| * (1 / 10^60))) ≤
      431488528318490116654 / 10^20 := by
  decide +kernel

private theorem mean_bound (hT : 10^61 ≤ T) :
    ∑ j ∈ range 157, (coeff j : ℝ) * Article169.BL11.mom T j ≤ 4.31488528318490116654 := by
  have h := (Rat.cast_le (K := ℝ)).mpr certificate
  push_cast at h
  refine le_trans (sum_le_sum fun j _ => ?_) (h.trans (by norm_num : (431488528318490116654 / 10^20 : ℝ) ≤ 4.31488528318490116654))
  have he := mul_le_mul_of_nonneg_left (moment_error hT j) (abs_nonneg (coeff j : ℝ))
  rw [← abs_mul] at he
  linarith only [(le_abs_self _).trans he]

private theorem box_bound (hT : 10^61 ≤ T) :
    ∑ p ∈ Article169.BL11.box T, Article169.BL11.shift (scale T) p ≤ 4.31488528318490116654 := by
  have ht : 0 < T := by linarith only [hT]
  refine le_trans ?_ (mean_bound hT)
  simp only [Article169.BL11.mom, mul_sum]
  rw [sum_comm (s := range 157)]
  refine sum_le_sum fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
  have hu : 0 ≤ log p / scale T :=
    div_nonneg (log_nonneg hp1) (by unfold scale; positivity)
  have hx := Article169.BL11.taylor_aux 157 (by decide) hu
  rw [← mul_div_assoc] at hx
  simp only [Article169.BL11.shift, ← mul_div_assoc, ← sum_div]
  refine div_le_div_of_nonneg_right (hx.trans_eq ?_) (sub_nonneg.mpr hp1)
  refine sum_congr rfl fun j _ => ?_
  rw [rescale, mul_assoc, ← mul_pow]
  congr 2
  unfold scale
  ring

private theorem exponential : exp 4.31488528318490116655 ≤ 74.805041555588315382 := by
  rw [show (4.31488528318490116655 : ℝ) = (8 : ℕ) * (4.31488528318490116655 / 8 : ℝ) by norm_num,
    exp_nat_mul]
  refine (pow_le_pow_left₀ (exp_pos _).le
    (Real.exp_bound' (by norm_num) (by norm_num) (n := 24) (by norm_num)) _).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

private theorem prime_set (he : Even N) (p : ℕ) (hp : p ∈ insert 2 (whole N)) :
    p.Prime := by
  rcases mem_insert.mp hp with rfl | h
  · exact Nat.prime_two
  exact (spec he p h).1

/-- Outside the prime box only divisors of the target survive. Their
contribution to the logarithm of the product is at most 18/U. -/
private theorem all_cost (hn : threshold ≤ N) (he : Even N)
    (hT : 10^61 ≤ T) (et : T = ordinary * log N) :
    ∑ p ∈ insert 2 (whole N), Article169.BL11.shift (scale T) p ≤ 4.31488528318490116655 := by
  have ht : 0 < scale T := by unfold scale; linarith only [hT]
  have hl : 0 < log N := by linarith only [K15.huge hn]
  let s := insert 2 (whole N)
  let out := s.filter (fun p : ℕ => ¬ log p ≤ T)
  have sub : out ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hp
    rcases mem_insert.mp hm with rfl | h
    · exact False.elim (hp' (by push_cast; linarith only [hT,log_two_lt_d9]))
    rcases mem_union.mp h with hv | hv
    · exact False.elim (hp' (by rw [et]; exact ((div_lt_iff₀ hl).mp (mem_filter.mp hv).2.1).le))
    exact (mem_filter.mp hv).1
  have htail := Moment.tail hn _ sub (by
    intro p hp
    have h := lt_of_not_ge (mem_filter.mp hp).2
    rw [et] at h
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (sub hp)).pos
    exact (Moment.large hn).trans ((lt_log_iff_exp_lt hp0).mp h).le)
  rw [← sum_filter_add_sum_filter_not s (fun p : ℕ => log p ≤ T)]
  refine (add_le_add (le_trans ?_ (box_bound hT))
    (le_trans ?_ (mul_le_mul_of_nonneg_left htail
      (show 0 ≤ 18 / scale T by positivity)))).trans ?_
  · refine sum_le_sum_of_subset_of_nonneg (fun p hp =>
      (Article169.BL11.box_mem (prime_set he p (mem_filter.mp hp).1)).mpr (mem_filter.mp hp).2) ?_
    intro p hp _
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    have hlog := log_nonneg h1
    exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))) (sub_nonneg.mpr h1)
  · rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (sub hp)).two_le
    have h1 : (0:ℝ) < p-1 := by linarith
    have l := log_nonneg (show (1:ℝ) ≤ p by linarith)
    unfold Article169.BL11.shift
    refine (div_le_div_of_nonneg_right
      (show 1-exp (-(6*(log p/scale T))) ≤ 6*(log p/scale T)
        by linarith only [add_one_le_exp (-(6*(log p/scale T)))]) h1.le).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h2 l]
  · rw [mul_one, ← le_sub_iff_add_le', div_le_iff₀ ht]
    unfold scale
    linarith only [hT]

/-- The product includes all odd prime divisors of the target. -/
theorem product_lower (hn : threshold ≤ N) (he : Even N) :
    12.902338932367021202 / log N ≤ ∏ p ∈ whole N, (1-1/(p:ℝ)) := by
  let T := ordinary * log N
  have hT : 10^61 ≤ T := by unfold T ordinary; linarith only [K15.huge hn]
  have ht : 0 < scale T := by unfold scale; linarith only [hT]
  have hl : 0 < log N := by linarith only [K15.huge hn]
  let s := insert 2 (whole N)
  have pos (p : ℕ) (hp : p ∈ s) : 0 < 1 - 1 / (p:ℝ) := by
    rw [one_div]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (prime_set he p hp).one_lt))
  have comp (p : ℕ) (hp : p ∈ s) := Article169.BL11.compare_factor ht (prime_set he p hp)
  have hb : (∏ p ∈ s, (1-1/(p:ℝ))⁻¹) ≤ 74.805041555588315382 * (1+1/(6/scale T)) := by
    refine (prod_le_prod₀ (fun p hp => (inv_pos.mpr (pos p hp)).le) comp).trans ?_
    rw [prod_mul_distrib, ← exp_sum]
    exact mul_le_mul ((exp_le_exp.mpr (all_cost hn he hT rfl)).trans exponential)
      (Article169.BL11.zeta_bound (by positivity : 0 < 6/scale T) s (prime_set he))
      (prod_nonneg fun p hp => nonneg_of_mul_nonneg_right
        ((inv_pos.mpr (pos p hp)).le.trans (comp p hp)) (exp_pos _)) (by norm_num)
  rw [prod_inv_distrib, inv_le_iff_one_le_mul₀ (prod_pos pos)] at hb
  have htwo : 2 ∉ whole N := fun h => (lt_irrefl 2) (spec he 2 h).2
  have ha : 12.902338932367021202 * (74.805041555588315382 * (1+1/(6/scale T))) ≤ 2*log N := by
    rw [one_div, inv_div]
    unfold scale T ordinary
    linarith only [K15.huge hn]
  have hp : 0 ≤ ∏ p ∈ whole N, (1-1/(p:ℝ)) :=
    prod_nonneg fun p h => (pos p (mem_insert_of_mem h)).le
  unfold s at hb
  rw [prod_insert htwo, Nat.cast_ofNat] at hb
  rw [div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right ha hp,hb]

/-- Ordinary density with the full singular series at the explicit threshold. -/
theorem density (hn : threshold ≤ N) (he : Even N) :
    12.902338932367021202 * CN N / log N ≤ Q11.density (small N ordinary) := by
  have h := spec he
  have hl : 0 < log N := by linarith only [K15.huge hn]
  rw [corrected, U02.density_factorization _ (fun p hp => (h p hp).2), CN]
  rw [show 12.902338932367021202 * (C2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p:ℝ)-1)/((p:ℝ)-2)) / log N = C2 * (12.902338932367021202 / log N) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) by ring]
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul (finite_ge_c2 _ h) (product_lower hn he) (by positivity)
      (by linarith only [P13.c2, finite_ge_c2 _ h])
  · refine prod_nonneg fun p hv => ?_
    have h3 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hv).2
    exact div_nonneg (by linarith) (by linarith)

theorem base_tight (hn : threshold ≤ N) (he : Even N) :
    12.902338932367021202 * (H N + 0.999999999999 * (H N/log N)) ≤
      T09.X N * Q11.density (small N ordinary) := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := mul_le_mul (R71A08.mass_tight hn) (density hn he) (by positivity) (BL01.mass_nonneg N)
  have h₁ : ((N:ℝ)/log N + 0.999999999999 * N / (log N)^2) *
      (12.902338932367021202 * CN N / log N) =
      12.902338932367021202 * (H N + 0.999999999999 * (H N/log N)) := by
    unfold H
    ring
  rw [h₁] at h
  exact h


#print axioms base_tight
end Density

section Root
open Kernel53 Ideal53 Ux17
open A78N17 (radius)
open private Article169.Pooled79.root_tail from Pooled79

/-- As in A85N12.root, with the full account of A88N12. The conductor
response is charged against the actual product, before rounding. -/
theorem root (hn : threshold ≤ N) (he : Even N) :
    0.999778930155677 * BE11.base N - 2e-61 * H N ≤
      ((V20.survivors N).card : ℝ) := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hj : |T04.err (realAP N) (T09.X N) 1| ≤ Bias79.error N (modulus a.B) a.Y := by
    have h0 := single_le_sum (f := fun q ↦ |Bias79.rest N (modulus a.B) a.Y q|)
      (fun _ _ ↦ abs_nonneg _) hi
    have hz : Bias79.rest N (modulus a.B) a.Y 1 = Ux17.E N 1 := by
      rcases a.spec with h|⟨h,_⟩
      · simp [Bias79.rest,Bias79.bias,h]
      exact Bias79.zero_base h (d:=1) (fun _ _ ↦ Nat.coprime_one_left _)
    rw [hz] at h0
    exact h0
  have hb : |T04.beta false N ordinary (radius N)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  have hk := mul_le_mul hb hj (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hk
  have h₁ := A85N12.estimate a hn he (by norm_num [ordinary]) le_rfl (d:=1)
    (fun _ _ ↦ Nat.coprime_one_left _) false (radius N)
  rw [Nat.totient_one,Nat.cast_one,div_one,mul_one] at h₁
  have h := (abs_le.mp h₁).1
  rw [Ux17.center,T04.center,price,Nat.totient_one,Nat.cast_one,div_one] at h
  have hm := mul_le_mul_of_nonneg_right (factor_lower hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have ht : |A85N12.change a ordinary false (radius N) 1| ≤
      Bias79.error N (modulus a.B) a.Y - A85N12.hard a :=
    Article169.Pooled79.root_tail a.B a.Y hn
  have hh : 0 ≤ A85N12.hard a := by
    unfold A85N12.hard Bias79.hard
    exact sum_nonneg fun _ _ => abs_nonneg _
  rw [← J11a.rough_eq hn, ← Book52.sift]
  unfold BE11.base
  linarith only [h,hm,ht,hh,ha,(abs_le.mp hk).1,P13.hpos (above hn),
    Test53.root hn he (by norm_num [ordinary] : 0 < ordinary) (radius N)]
end Root

theorem survivors_delayed (hn : threshold ≤ N) (he : Even N) :
    12.8994866143078401 * H N + 12.89948661429494 * (H N / log N) <
      ((V20.survivors N).card : ℝ) := by
  have h := root hn he
  unfold BE11.base at h
  have hp := P13.hpos (above hn)
  linarith only [h, Density.base_tight hn he, hp, div_nonneg hp.le (log_natCast_nonneg N)]

theorem survivors_lower_strong (hn : threshold ≤ N) (he : Even N) :
    12.8994866143078401 * H N ≤ ((V20.survivors N).card : ℝ) := by
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N))))
    (survivors_delayed hn he).le

/-- Keep the actual grid coefficient free, so any further improvement
of the marked upper sieve can be used on the same product. -/
theorem joint_product (hn : threshold ≤ N) (he : Even N) :
    (2 * 0.999778930155677 - ∑ q ∈ C89N02.marks N, C89N02.term N q) *
        BE11.base N - (4e-61 + 5.04e-13) * H N ≤
      2 * ((V20.survivors N).card : ℝ) - M N := by
  have hu : M N ≤ (∑ q ∈ C89N02.marks N, C89N02.term N q) *
      BE11.base N + 5.04e-13 * H N := C89N02.transfer hn he
  linarith only [hu,root hn he]

theorem joint_grid (hn : threshold ≤ N) (he : Even N) :
    0.466719774914834 * BE11.base N - (4e-61 + 5.04e-13) * H N ≤
      2 * ((V20.survivors N).card : ℝ) - M N := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  linarith only [joint_product hn he, mul_le_mul_of_nonneg_right (C89N02.grid hn) hbase]

/-- Joint lower bound on the actual Chen weighted sum. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    6.0217767223887317 * H N + 6.02177672238321 * (H N / log N) <
      2 * ((V20.survivors N).card : ℝ) - M N := by
  have h := joint_grid hn he
  unfold BE11.base at h
  have hp := P13.hpos (above hn)
  linarith only [h, Density.base_tight hn he, hp, div_nonneg hp.le (log_natCast_nonneg N)]

theorem joint_lower (hn : threshold ≤ N) (he : Even N) :
    6.0217767223887317 * H N < 2 * ((V20.survivors N).card : ℝ) - M N :=
  lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)))) (joint hn he)

#print axioms factor_lower
#print axioms root
#print axioms survivors_lower_strong
#print axioms joint_product
#print axioms joint
#print axioms joint_lower

/-- The ordered triple and excluded orientations remain independent of
the improved ordinary sieve. -/
theorem chen_count (hn : threshold ≤ N) (he : Even N) :
    0.63558672744804556 * H N < (D12 N:ℝ) := by
  linarith only [joint_lower hn he, C89N03.chen_sharp hn, Chen89.triples hn he,
    P13.hpos (above hn)]

theorem balance (hn : threshold ≤ N) (he : Even N) {a b c : ℝ}
    (hb : 0 ≤ b) (ha : 0.41175 ≤ a) (ha' : a ≤ 0.5)
    (hcut : (1+b) * a ≤ b * (1 - 47647/1399996000))
    (hc : log ((1-a)/a) ≤ c) :
    (0.63558672744804556 - 8.001617522*c - 1/10^37) * H N < (D b N:ℝ) := by
  have h := chen_count hn he
  rw [P01.split b,Nat.cast_add] at h
  have hp := P13.hpos (above hn)
  linarith only [h,hp,Chen89.discarded hn he hb ha ha' hcut,mul_le_mul_of_nonneg_right hc hp.le]

private theorem logarithm :
    log ((1-0.4801524717642737387)/0.4801524717642737387) ≤ 0.079431850677358344 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.4801524717642737387) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D 0.923701436732 N:ℝ) := by
  have h := balance hn he (b:=0.923701436732) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) logarithm
  linarith only [h,P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.923701436732 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d, ← Nero.h]
  exact count hn he

theorem one_plus (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.923701436732 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms chen_count
#print axioms balance
#print axioms count
#print axioms explicit_count
#print axioms one_plus

end Article169.D89N01
