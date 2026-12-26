import Route55.L11
import Route55.Positive55

/-! A lower bound for the ordinary Euler product using a shift of 21/T.
The moment estimates stay at height T. Rescaling the Taylor variable
retains their uniform error and avoids moving the prime cutoff. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical

namespace Article169.BE03
open Real Finset Sift Moment

open private Article169.BL11.box Article169.BL11.box_mem Article169.BL11.mom
  Article169.BL11.moment_error Article169.BL11.b Article169.BL11.taylor_aux
  Article169.BL11.shift Article169.BL11.compare_factor Article169.BL11.zeta_bound from Route55.L11

variable {T : ℝ} {N : ℕ}

/-- The Euler product uses shift 6/U, where U = 2T/7. -/
private def scale (T : ℝ) := T / (7/2)

private def coeff (j : ℕ) : ℚ := -((-21 : ℚ)^(j+1) / ((j+1).factorial : ℚ))

private theorem rescale (j : ℕ) :
    (coeff j : ℝ) = Article169.BL11.b j * (7/2 : ℝ)^(j+1) := by
  unfold coeff Article169.BL11.b
  push_cast
  rw [show (-21 : ℝ) = -6 * (7/2) by norm_num, mul_pow]
  ring

/-- The signed approximation and the absolute moment errors are evaluated together. -/
private theorem certificate :
    (∑ j ∈ range 75, (coeff j * (1 / ((j : ℚ) + 1)) + |coeff j| * (1 / 10^20))) ≤
      3621738102673 / 10^12 := by
  decide +kernel

private theorem mean_bound (hT : 10^30 ≤ T) :
    ∑ j ∈ range 75, (coeff j : ℝ) * Article169.BL11.mom T j ≤ 3.621738102673 := by
  have h := (Rat.cast_le (K := ℝ)).mpr certificate
  push_cast at h
  refine le_trans (sum_le_sum fun j _ => ?_) (h.trans (by norm_num : (3621738102673 / 10^12 : ℝ) ≤ 3.621738102673))
  have he := mul_le_mul_of_nonneg_left (Article169.BL11.moment_error hT j) (abs_nonneg (coeff j : ℝ))
  rw [← abs_mul] at he
  linarith only [(le_abs_self _).trans he]

private theorem box_bound (hT : 10^30 ≤ T) :
    ∑ p ∈ Article169.BL11.box T, Article169.BL11.shift (scale T) p ≤ 3.621738102673 := by
  have ht : 0 < T := by linarith only [hT]
  refine le_trans ?_ (mean_bound hT)
  simp only [Article169.BL11.mom, mul_sum]
  rw [sum_comm (s := range 75)]
  refine sum_le_sum fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
  have hu : 0 ≤ log p / scale T :=
    div_nonneg (log_nonneg hp1) (by unfold scale; positivity)
  have hx := Article169.BL11.taylor_aux 75 (by decide) hu
  rw [← mul_div_assoc] at hx
  simp only [Article169.BL11.shift, ← mul_div_assoc, ← sum_div]
  refine div_le_div_of_nonneg_right (hx.trans_eq ?_) (sub_nonneg.mpr hp1)
  refine sum_congr rfl fun j _ => ?_
  rw [rescale, mul_assoc, ← mul_pow]
  congr 2
  unfold scale
  ring

private theorem exponential : exp 3.621738102674 ≤ 37.40252077965 := by
  rw [show (3.621738102674 : ℝ) = (4 : ℕ) * (3.621738102674 / 4 : ℝ) by norm_num,
    exp_nat_mul]
  refine (pow_le_pow_left₀ (exp_pos _).le
    (Real.exp_bound' (by norm_num) (by norm_num) (n := 18) (by norm_num)) _).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

private theorem prime_set (he : Even N) (p : ℕ) (hp : p ∈ insert 2 (whole N)) :
    p.Prime := by
  rcases mem_insert.mp hp with rfl | h
  · exact Nat.prime_two
  exact (spec he p h).1

/-- Outside the prime box only divisors of the target survive. Their
contribution to the logarithm of the product is at most 18/U. -/
private theorem all_cost (hn : threshold ≤ N) (he : Even N)
    (hT : 10^30 ≤ T) (et : T = ordinary * log N) :
    ∑ p ∈ insert 2 (whole N), Article169.BL11.shift (scale T) p ≤ 3.621738102674 := by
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
    12.9023389317 / log N ≤ ∏ p ∈ whole N, (1-1/(p:ℝ)) := by
  let T := ordinary * log N
  have hT : 10^30 ≤ T := by unfold T ordinary; linarith only [K15.huge hn]
  have ht : 0 < scale T := by unfold scale; linarith only [hT]
  have hl : 0 < log N := by linarith only [K15.huge hn]
  let s := insert 2 (whole N)
  have pos (p : ℕ) (hp : p ∈ s) : 0 < 1 - 1 / (p:ℝ) := by
    rw [one_div]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (prime_set he p hp).one_lt))
  have comp (p : ℕ) (hp : p ∈ s) := Article169.BL11.compare_factor ht (prime_set he p hp)
  have hb : (∏ p ∈ s, (1-1/(p:ℝ))⁻¹) ≤ 37.40252077965 * (1+1/(6/scale T)) := by
    refine (prod_le_prod₀ (fun p hp => (inv_pos.mpr (pos p hp)).le) comp).trans ?_
    rw [prod_mul_distrib, ← exp_sum]
    exact mul_le_mul ((exp_le_exp.mpr (all_cost hn he hT rfl)).trans exponential)
      (Article169.BL11.zeta_bound (by positivity : 0 < 6/scale T) s (prime_set he))
      (prod_nonneg fun p hp => nonneg_of_mul_nonneg_right
        ((inv_pos.mpr (pos p hp)).le.trans (comp p hp)) (exp_pos _)) (by norm_num)
  rw [prod_inv_distrib, inv_le_iff_one_le_mul₀ (prod_pos pos)] at hb
  have htwo : 2 ∉ whole N := fun h => (lt_irrefl 2) (spec he 2 h).2
  have ha : 12.9023389317 * (37.40252077965 * (1+1/(6/scale T))) ≤ 2*log N := by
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
    12.9023389317 * CN N / log N ≤ Q11.density (small N ordinary) := by
  have h := spec he
  have hl : 0 < log N := by linarith only [K15.huge hn]
  rw [corrected, U02.density_factorization _ (fun p hp => (h p hp).2), CN]
  rw [show 12.9023389317 * (C2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p:ℝ)-1)/((p:ℝ)-2)) / log N = C2 * (12.9023389317 / log N) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) by ring]
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul (finite_ge_c2 _ h) (product_lower hn he) (by positivity)
      (by linarith only [P13.c2, finite_ge_c2 _ h])
  · refine prod_nonneg fun p hv => ?_
    have h3 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hv).2
    exact div_nonneg (by linarith) (by linarith)

/-- The improved density increases the lower bound for the surviving prime count. -/
theorem ordinary_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (0.99999999 * 12.9023389317 * 0.993224 - 3/10^139) * H N ≤
      ((V20.survivors N).card : ℝ) := by
  have h := Pair54.numeric hn he hb le_rfl (by norm_num [ordinary,shifted] : ordinary ≤ shifted)
    (density hn he)
    (Four54.at_parameter hn (v:=0.993224) (s:=5.6301) (by norm_num [ordinary]) (by norm_num)
      (by norm_num [ordinary]) (by linarith only [Ux07.ordinary_bound])) (by norm_num) (by norm_num)
  rw [Book52.sift,J11a.rough_eq hn] at h
  exact h

/-- The same signed ledger with only the ordinary lower density changed. -/
theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    35.075618744 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (BD04.ledger hn fun _ hp => Positive55.point hp)
  linarith only [ordinary_lower hn he hb,
    BD15.singles_of_density hn he (by norm_num) (BD10.density hn he), Double55.bound hn he,
    Band55.small_error hn hb, P13.hpos (above hn)]

end Article169.BE03
