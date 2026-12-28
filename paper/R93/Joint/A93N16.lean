import D89N01

/-! R93. A shift of 66/T with a 251-term signed certificate.
The moment error and primes outside the box are controlled at the original threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
open scoped Classical
namespace Article169.A93N16
open Real Finset Sift Moment
variable {N : ℕ}
open private Article169.D89N01.Density.moment_error Article169.D89N01.Density.prime_set
  from D89N01
open private Article169.BL11.box Article169.BL11.box_mem
  Article169.BL11.mom Article169.BL11.b
  Article169.BL11.taylor_aux Article169.BL11.shift Article169.BL11.compare_factor
  Article169.BL11.zeta_bound from Route55.L11
variable {T : ℝ}

/-- The Euler product uses shift 6/U, where U = T/11. -/
private def scale (T : ℝ) := T / 11

private def coeff (j : ℕ) : ℚ := -((-66 : ℚ)^(j+1) / ((j+1).factorial : ℚ))

private theorem rescale (j : ℕ) :
    (coeff j : ℝ) = Article169.BL11.b j * (11 : ℝ)^(j+1) := by
  unfold coeff Article169.BL11.b
  push_cast
  rw [show (-66 : ℝ) = -6 * 11 by norm_num, mul_pow]
  ring

/-- The signed approximation and the absolute moment errors are evaluated together. -/
private theorem certificate :
    (∑ j ∈ range 251, (coeff j * (1 / ((j : ℚ) + 1)) + |coeff j| * (1 / 10^60))) ≤
      476687040692795840548093302642861 / 10^32 := by
  decide +kernel

private theorem mean_bound (hT : 10^61 ≤ T) :
    ∑ j ∈ range 251, (coeff j : ℝ) * Article169.BL11.mom T j ≤
      4.76687040692795840548093302642861 := by
  have h := (Rat.cast_le (K := ℝ)).mpr certificate
  push_cast at h
  refine le_trans (sum_le_sum fun j _ ↦ ?_) (h.trans ?_)
  swap
  · norm_num
  have he := mul_le_mul_of_nonneg_left (Article169.D89N01.Density.moment_error hT j)
    (abs_nonneg (coeff j : ℝ))
  rw [← abs_mul] at he
  linarith only [(le_abs_self _).trans he]

private theorem box_bound (hT : 10^61 ≤ T) :
    ∑ p ∈ Article169.BL11.box T, Article169.BL11.shift (scale T) p ≤
      4.76687040692795840548093302642861 := by
  have ht : 0 < T := by linarith only [hT]
  refine le_trans ?_ (mean_bound hT)
  simp only [Article169.BL11.mom, mul_sum]
  rw [sum_comm (s := range 251)]
  refine sum_le_sum fun p hp ↦ ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
  have hu : 0 ≤ log p / scale T :=
    div_nonneg (log_nonneg hp1) (by unfold scale; positivity)
  have hx := Article169.BL11.taylor_aux 251 (by decide) hu
  rw [← mul_div_assoc] at hx
  simp only [Article169.BL11.shift, ← mul_div_assoc, ← sum_div]
  refine div_le_div_of_nonneg_right (hx.trans_eq ?_) (sub_nonneg.mpr hp1)
  refine sum_congr rfl fun j _ => ?_
  rw [rescale, mul_assoc, ← mul_pow]
  congr 2
  unfold scale
  ring

private theorem exponential :
    exp 4.76687040692795840548093302642862 ≤
      117.550779587353067025609270805120 := by
  rw [show (4.76687040692795840548093302642862 : ℝ) =
      (8 : ℕ) * (4.76687040692795840548093302642862 / 8 : ℝ) by norm_num,
    exp_nat_mul]
  refine (pow_le_pow_left₀ (exp_pos _).le
    (Real.exp_bound' (by norm_num) (by norm_num) (n := 32) (by norm_num)) _).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

/-- Outside the prime box only divisors of the target survive. Their
contribution to the logarithm of the product is at most 18/U. -/
private theorem all_cost (hn : threshold ≤ N) (he : Even N)
    (hT : 10^61 ≤ T) (et : T = ordinary * log N) :
    ∑ p ∈ insert 2 (whole N), Article169.BL11.shift (scale T) p ≤
      4.76687040692795840548093302642862 := by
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
  · refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦
      (Article169.BL11.box_mem (Article169.D89N01.Density.prime_set he p (mem_filter.mp hp).1)).mpr
        (mem_filter.mp hp).2) ?_
    intro p hp _
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    have hlog := log_nonneg h1
    exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))) (sub_nonneg.mpr h1)
  · rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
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
    12.902338932367021202558811075889 / log N ≤ ∏ p ∈ whole N, (1-1/(p:ℝ)) := by
  let T := ordinary * log N
  have hT : 10^61 ≤ T := by unfold T ordinary; linarith only [K15.huge hn]
  have ht : 0 < scale T := by unfold scale; linarith only [hT]
  have hl : 0 < log N := by linarith only [K15.huge hn]
  let s := insert 2 (whole N)
  have pos (p : ℕ) (hp : p ∈ s) : 0 < 1 - 1 / (p:ℝ) := by
    rw [one_div]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by
      exact_mod_cast (Article169.D89N01.Density.prime_set he p hp).one_lt))
  have comp (p : ℕ) (hp : p ∈ s) :=
    Article169.BL11.compare_factor ht (Article169.D89N01.Density.prime_set he p hp)
  have hb : (∏ p ∈ s, (1-1/(p:ℝ))⁻¹) ≤
      117.550779587353067025609270805120 * (1+1/(6/scale T)) := by
    refine (prod_le_prod₀ (fun p hp ↦ (inv_pos.mpr (pos p hp)).le) comp).trans ?_
    rw [prod_mul_distrib, ← exp_sum]
    exact mul_le_mul ((exp_le_exp.mpr (all_cost hn he hT rfl)).trans exponential)
      (Article169.BL11.zeta_bound (by positivity : 0 < 6/scale T) s
        (Article169.D89N01.Density.prime_set he))
      (prod_nonneg fun p hp ↦ nonneg_of_mul_nonneg_right
        ((inv_pos.mpr (pos p hp)).le.trans (comp p hp)) (exp_pos _)) (by norm_num)
  rw [prod_inv_distrib, inv_le_iff_one_le_mul₀ (prod_pos pos)] at hb
  have htwo : 2 ∉ whole N := fun h ↦ (lt_irrefl 2) (spec he 2 h).2
  have ha : 12.902338932367021202558811075889 *
      (117.550779587353067025609270805120 * (1+1/(6/scale T))) ≤ 2*log N := by
    rw [one_div, inv_div]
    unfold scale T ordinary
    linarith only [K15.huge hn]
  have hp : 0 ≤ ∏ p ∈ whole N, (1-1/(p:ℝ)) :=
    prod_nonneg fun p h ↦ (pos p (mem_insert_of_mem h)).le
  unfold s at hb
  rw [prod_insert htwo, Nat.cast_ofNat] at hb
  rw [div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right ha hp,hb]

/-- Ordinary density with the full singular series at the explicit threshold. -/
theorem density (hn : threshold ≤ N) (he : Even N) :
    12.902338932367021202558811075889 * CN N / log N ≤ Q11.density (small N ordinary) := by
  have h := spec he
  have hl : 0 < log N := by linarith only [K15.huge hn]
  rw [corrected, U02.density_factorization _ (fun p hp ↦ (h p hp).2), CN]
  rw [show 12.902338932367021202558811075889 * (C2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p:ℝ)-1)/((p:ℝ)-2)) / log N = C2 * (12.902338932367021202558811075889 / log N) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) by ring]
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul (finite_ge_c2 _ h) (product_lower hn he) (by positivity)
      (by linarith only [P13.c2, finite_ge_c2 _ h])
  · refine prod_nonneg fun p hv => ?_
    have h3 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hv).2
    exact div_nonneg (by linarith) (by linarith)


/-- Partial antiderivative with an explicit negative derivative error. -/
def primitive (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range m, (j.factorial : ℝ) * x / (log x)^(j+1)

private theorem d_primitive (m : ℕ) (x : ℝ) (hx : 1 < x) :
    HasDerivAt (primitive m) (1 / log x - (m.factorial : ℝ) / log x ^ (m+1)) x := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  induction m with
  | zero =>
    rw [show primitive 0 = fun _ ↦ (0:ℝ) by funext y; simp [primitive]]
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, sub_self]
    exact hasDerivAt_const x 0
  | succ m ih =>
    have hd := ((hasDerivAt_id' x).const_mul (m.factorial : ℝ)).div
      ((Real.hasDerivAt_log hx0.ne').pow (m+1)) (by
        change (log x)^(m+1) ≠ 0
        positivity)
    convert ih.add hd using 1
    · funext y
      simp [primitive, sum_range_succ]
    · simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.add_sub_cancel, Pi.pow_apply]
      field_simp
      ring

private theorem one_step (m i : ℕ) :
    primitive m (((i+1 : ℕ) : ℝ) + 2) - primitive m ((i : ℝ)+2) ≤ T09.kernel i := by
  let a := (i : ℝ) + 2
  have ha : 1 < a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hder := d_primitive m
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope (primitive m)
    (fun t ↦ 1 / log t - (m.factorial : ℝ) / log t ^ (m+1))
    (show a < a + 1 by linarith)
    (fun x hx ↦ (hder x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hder x (ha.trans hx.1))
  rw [show a+1-a=1 by ring, div_one] at eq
  rw [Nat.cast_succ, show (i:ℝ)+1+2 = a+1 by unfold a; ring]
  change primitive m (a+1) - primitive m a ≤ (log ↑(max 2 (i+1)))⁻¹
  rw [← eq]
  have hl := log_pos (ha.trans hc.1)
  refine (sub_le_self _ (by positivity)).trans ?_
  have ht : (1:ℝ) < ↑(max 2 (i+1)) := by exact_mod_cast (show 1 < max 2 (i+1) by omega)
  rw [← one_div (log ↑(max 2 (i+1)))]
  refine one_div_le_one_div_of_le (log_pos ht) ?_
  apply log_le_log (by linarith : (0 : ℝ) < ↑(max 2 (i+1)))
  refine le_trans ?_ hc.1.le
  unfold a
  exact_mod_cast (show max 2 (i+1) ≤ i+2 by omega)

/-- The endpoint at 2 is the only loss for every finite truncation. -/
theorem mass_all (hn : threshold ≤ N) (m : ℕ) :
    primitive m N - primitive m 2 ≤ T09.X N := by
  have h := sum_le_sum (s := range (N-2)) fun i _ ↦ one_step m i
  rw [sum_range_sub (fun i : ℕ ↦ primitive m ((i:ℝ)+2)), Nat.cast_sub (above hn),
      Nat.cast_ofNat, sub_add_cancel, Nat.cast_zero, zero_add] at h
  exact h

private theorem endpoint : primitive 7 2 ≤ 10^6 := by
  have hl : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  refine le_trans (b := ∑ j ∈ range 7, (j.factorial:ℝ) * 2 / ((1:ℝ)/2)^(j+1)) ?_ ?_
  · unfold primitive
    refine sum_le_sum fun j _ ↦ ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by norm_num) hl _)
  · norm_num [sum_range_succ, Nat.factorial]

private theorem extra (hn : threshold ≤ N) :
    (10:ℝ)^6 < ((6:ℕ).factorial:ℝ) * N / log N ^ (6+1) := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have h := sum_le_exp_of_nonneg hl.le 9
  rw [exp_log hp] at h
  have hb : (log N)^8 / ((8:ℕ).factorial:ℝ) ≤ N :=
    (single_le_sum (f := fun j : ℕ ↦ (log N)^j / (j.factorial:ℝ))
      (fun j _ ↦ by positivity) (show 8 ∈ range 9 by decide)).trans h
  rw [lt_div_iff₀ (by positivity)]
  norm_num [Nat.factorial] at hb ⊢
  linarith only [hb, mul_le_mul_of_nonneg_right (K15.huge hn) (pow_nonneg hl.le 7),
    pow_pos hl 7]

/-- Retain the first six terms, paying the full endpoint with the seventh. -/
theorem mass_six (hn : threshold ≤ N) :
    (N:ℝ)/log N + N / log N^2 + 2*N / log N^3 + 6*N / log N^4 +
      24*N / log N^5 + 120*N / log N^6 < T09.X N := by
  have h := mass_all hn 7
  rw [show primitive 7 N = primitive 6 N + ((6:ℕ).factorial:ℝ) * N / log N ^ (6+1)
      by unfold primitive; rw [sum_range_succ]] at h
  have hs : primitive 6 N < T09.X N := by linarith only [h,endpoint,extra hn]
  norm_num [primitive, sum_range_succ, Nat.factorial] at hs
  exact hs

/-- Bound for any truncation order, including the lower endpoint correction. -/
theorem base_all (hn : threshold ≤ N) (he : Even N) (m : ℕ) :
    (primitive m N - primitive m 2) * (12.902338932367021202558811075889 * CN N / log N)
      ≤ BE11.base N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  exact mul_le_mul (mass_all hn m) (density hn he) (by positivity) (BL01.mass_nonneg N)

/-- Six terms with no endpoint deduction, at the original pointwise threshold. -/
theorem base_six (hn : threshold ≤ N) (he : Even N) :
    12.902338932367021202558811075889 *
      (H N + H N / log N + 2 * (H N / log N^2) + 6 * (H N / log N^3) +
        24 * (H N / log N^4) + 120 * (H N / log N^5)) < BE11.base N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd : 0 < 12.902338932367021202558811075889 * CN N / log N := by positivity
  have h := (mul_lt_mul_of_pos_right (mass_six hn) hd).trans_le
    (mul_le_mul_of_nonneg_left (density hn he) (BL01.mass_nonneg N))
  unfold BE11.base
  refine lt_of_eq_of_lt ?_ h
  unfold H
  ring

/-- The first two terms, with unit coefficient on the logarithmic correction. -/
theorem base_two (hn : threshold ≤ N) (he : Even N) :
    12.902338932367021202558811075889 * (H N + H N / log N) < BE11.base N := by
  have hp := P13.hpos (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hn' (j : ℕ) : 0 ≤ H N / log N ^ j := by positivity
  linarith only [base_six hn he, hn' 2, hn' 3, hn' 4, hn' 5]

/-- Direct replacement for D89N01.Density.base_tight. -/
theorem base_tight (hn : threshold ≤ N) (he : Even N) :
    12.902338932367021202558811075889 * (H N + 0.999999999999 * (H N / log N)) ≤
      T09.X N * Q11.density (small N ordinary) := by
  have h := base_two hn he
  unfold BE11.base at h
  linarith only [h, div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- Explicit gain relative to the R89 lower bound. -/
theorem base_gain (hn : threshold ≤ N) (he : Even N) :
    12.902338932367021202 * (H N + 0.999999999999 * (H N / log N)) +
      5.58811075889e-19 * H N + 1.2902339491178e-11 * (H N / log N) < BE11.base N := by
  linarith only [base_two hn he, div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms density
#print axioms mass_all
#print axioms base_all
#print axioms base_six
#print axioms base_two
#print axioms base_tight
#print axioms base_gain
end Article169.A93N16
