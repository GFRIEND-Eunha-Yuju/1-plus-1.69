import Article169

/-! Laplace bounds and finite prime products for the two-residue Selberg mass. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.L15
open Finset Real Y05 Y15 Selberg

variable {N r D z : ℕ} {b u : ℝ}

/-- Exponential majorization retains the exact local factors at every prime. -/
theorem laplace (he : Even N) (r D : ℕ) (hu : 0 ≤ u) :
    G N r D ≤ exp (u * log D) *
      ∏ p ∈ primes r, (1 + a N p / (1 - a N p) * exp (-u * log p)) := by
  rw [prod_one_add, mul_sum]
  have hs : family r D ⊆ (primes r).powerset := filter_subset _ _
  have hp (p : ℕ) (h : p ∈ primes r) := a_mem_Ioo he (mem_filter.mp h).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · refine sum_le_sum fun t ht => ?_
    have hm : 0 < Sift.modulus t := prod_pos fun p h => (all_prime ht h).pos
    have hl := log_le_log (by exact_mod_cast hm : (0 : ℝ) < Sift.modulus t)
      (Nat.cast_le.mpr (mem_family.mp ht).2)
    have hb : 1 ≤ exp (u * log D + -u * log (Sift.modulus t)) := by
      apply one_le_exp_iff.mpr
      linarith only [mul_le_mul_of_nonneg_left hl hu]
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← K13.log_modulus (hs ht),
      mul_left_comm, ← exp_add]
    exact le_mul_of_one_le_right (g_pos (a_bounds he r D t ht)).le hb
  · intro t ht _
    refine mul_nonneg (exp_pos _).le (prod_nonneg fun p h => ?_)
    have ha := hp p (mem_powerset.mp ht h)
    exact mul_nonneg (div_nonneg ha.1.le (sub_nonneg.mpr ha.2.le)) (exp_pos _).le

/-- Taking the zero parameter gives the full product with no level restriction. -/
theorem full (he : Even N) (r D : ℕ) : G N r D ≤ K13.A N r := by
  rw [← K13.full_mass he r]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ ht _ =>
    M53.g_nonneg (fun _ hp => (mem_filter.mp hp).2) he ht

/-- At the product of all sieving primes the upper bound is attained. -/
theorem saturated (N r : ℕ) (he : Even N) :
    G N r (Sift.modulus (primes r)) = K13.A N r := by
  have hf : family r (Sift.modulus (primes r)) = (primes r).powerset := by
    refine Subset.antisymm (filter_subset _ _) ?_
    intro s hs
    have h := mem_powerset.mp hs
    exact mem_family.mpr ⟨h, Nat.le_of_dvd (prod_pos fun _ hp => (mem_filter.mp hp).2.pos)
      (prod_dvd_prod_of_subset s _ (fun p => p) h)⟩
  rw [G, hf, K13.full_mass he r]

/-- At unrestricted levels even the exponent 0.1099 rules out the coefficient 0.01. -/
theorem unrestricted_obstruction (hn : threshold ≤ N) (he : Even N) :
    ∃ r D : ℕ, 1 ≤ D ∧ (r : ℝ) ≤ (N : ℝ) ^ (0.11 : ℝ) ∧
      0.015 * (log N)^2 < CN N * G N r D := by
  let r := Cut.z N 0.1099
  have hb : (0.01 : ℝ) ≤ 0.1099 := by norm_num
  have hr : 3 ≤ r := R51.three_le_z hn hb
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0.1099 * log N ≤ log r ∧ log r ≤ 0.1099 * log N + 1 := R51.log_z hn hb
  refine ⟨r, Sift.modulus (primes r), Moment.mp (fun _ hp => (mem_filter.mp hp).2), ?_, ?_⟩
  · apply (log_le_log_iff (by exact_mod_cast (show 0 < r by omega))
      (rpow_pos_of_pos hNr _)).mp
    rw [log_rpow hNr]
    linarith only [hlog.2, Sector.at_tower hn]
  rw [saturated N r he]
  have hu := R52.density_bound_div hn hr hb hlog.1 M68.initial
  have hd : 0 ≤ Q11.density (M68.odd r) := Q11.density_nonneg _ fun _ hp =>
    (mem_filter.mp (mem_of_mem_erase hp)).2
  have hsq := pow_le_pow_left₀ (mul_nonneg hd hl.le) hu 2
  rw [mul_pow] at hsq
  by_contra! h
  have h' := (M68.product_lower hN he hr).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  linarith only [h', hsq]

/-- The exact logarithmic saving before the exponential majorization. -/
def damping (N r : ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ primes r, a N p * (1 - exp (-u * log p))

theorem laplace_normalized (he : Even N) (r D : ℕ) (hu : 0 ≤ u) :
    G N r D ≤ K13.A N r * exp (u * log D - damping N r u) := by
  refine (laplace he r D hu).trans ?_
  rw [sub_eq_add_neg, exp_add, mul_left_comm (K13.A N r), K13.A, damping,
    ← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (exp_pos _).le
  · intro p hp
    have h := a_mem_Ioo he (mem_filter.mp hp).2
    exact add_nonneg zero_le_one
      (mul_nonneg (div_nonneg h.1.le (sub_nonneg.mpr h.2.le)) (exp_pos _).le)
  · intro p hp
    have h := sub_pos.mpr (a_mem_Ioo he (mem_filter.mp hp).2).2
    rw [le_inv_mul_iff₀ h]
    refine le_trans ?_ (add_one_le_exp _)
    apply le_of_eq
    field_simp
    ring

/-- Include large divisors of N in the cancellation even at a small row cutoff. -/
def front (N r : ℕ) := ((primes r).erase 2) ∪ X02.divisors N

theorem front_spec (N r : ℕ) : ∀ p ∈ front N r, p.Prime ∧ 2 < p := by
  intro p hp
  rcases mem_union.mp hp with h | h
  · have hpr := (mem_filter.mp (mem_of_mem_erase h)).2
    exact ⟨hpr, hpr.two_le.lt_of_ne (ne_of_mem_erase h).symm⟩
  exact ⟨X02.divisor_prime h, (mem_filter.mp h).2⟩

/-- The finite cancellation of M57 with an arbitrary strict prime prefix. -/
theorem front_cancel (he : Even N) (r : ℕ) :
    CN N * K13.A N r ≤ 2 * (∏ p ∈ front N r, X02.factor p)^2 := by
  have hs := front_spec N r
  have h2 : 2 ∉ front N r := fun h => (hs 2 h).2.false
  have hsub : primes r ⊆ insert 2 (front N r) := by
    intro p hp
    by_cases h : p = 2
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨h,hp⟩))
  have hpr : ∀ p ∈ insert 2 (front N r), p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    exact (hs p h).1
  have ha : K13.A N r ≤ ∏ p ∈ insert 2 (front N r), (1 - a N p)⁻¹ := by
    refine prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_
    · exact fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (a_mem_Ioo he (mem_filter.mp hp).2).2.le)
    intro p hp _
    have h := a_mem_Ioo he (hpr p hp)
    exact (one_le_inv₀ (sub_pos.mpr h.2)).mpr (sub_le_self _ h.1.le)
  rw [prod_insert h2, show (1 - a N 2)⁻¹ = 2 by norm_num [a, even_iff_two_dvd.mp he]] at ha
  have hc : 0 ≤ CN N := le_trans (by norm_num) (Sector.cn N).le
  refine (mul_le_mul_of_nonneg_left ha hc).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (Z09.cancel N _ hs (fun _ h => mem_union_right _ h)) (by norm_num)

private theorem front_moment (hn : threshold ≤ N) (r : ℕ) :
    (∑ p ∈ front N r, log p / (p+1)) ≤ log r + 2 * √(log N) + 6 := by
  let P := (primes r).erase 2
  have hfirst : (∑ p ∈ P, log p / (p + 1)) ≤ log r + log 4 := by
    rcases r.eq_zero_or_pos with h | h
    · subst r
      simp [P, primes, log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]
    exact Moment.first h P (fun p hp => Nat.mem_primesLE.mpr
      ⟨(mem_range.mp (mem_filter.mp (mem_of_mem_erase hp)).1).le,
        (mem_filter.mp (mem_of_mem_erase hp)).2⟩)
  have hL : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hz : 1 ≤ √(log N) := le_sqrt_of_sq_le (by simpa using hL)
  have hz0 := zero_lt_one.trans_le hz
  have hdiv := K03.divisor_moment (lt_of_lt_of_le (by decide : 0 < 2) (above hn)) hz
  rw [show log N / √(log N) = √(log N) from
    (div_eq_iff hz0.ne').mpr (mul_self_sqrt (zero_le_one.trans hL)).symm] at hdiv
  have hcross : 0 ≤ ∑ p ∈ P ∩ X02.divisors N, log p / (p + 1) :=
    sum_nonneg fun p hp => div_nonneg
      (log_nonneg (by exact_mod_cast (X02.divisor_prime (mem_inter.mp hp).2).one_le))
      (by positivity)
  change (∑ p ∈ P ∪ X02.divisors N, log p / (p + 1)) ≤ _
  refine (le_add_of_nonneg_right hcross).trans ?_
  rw [sum_union_inter]
  linarith only [hfirst, hdiv, log_le_sub_one_of_pos hz0,
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- Retain the product of the finite correction and odd-square amplification constants. -/
theorem front_factor (hn : threshold ≤ N) (r : ℕ) :
    0.988797 * (∏ p ∈ front N r, X02.factor p) ≤ log r + 0.0000001 * log N := by
  have hp := front_spec N r
  have hf := X02.factor_prod_nonneg (s := front N r) fun p h => (hp p h).1
  have h := mul_le_mul_of_nonneg_right (Moment.correction_lower _ hp) hf
  rw [mul_assoc, ← prod_mul_distrib] at h
  have eq : (∏ p ∈ front N r, (1 - 1/(p:ℝ)) * X02.factor p) = 1 := by
    refine prod_eq_one fun p hh => ?_
    have h₁ : 1 < (p:ℝ) := by exact_mod_cast (hp p hh).1.one_lt
    rw [X02.factor, one_div, mul_inv_cancel₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h₁)).ne']
  rw [eq, mul_one] at h
  have hl := Sector.at_tower hn
  have hz : 10^8 ≤ √(log N) := le_sqrt_of_sq_le (le_trans (by norm_num) hl)
  have hs := mul_le_mul_of_nonneg_right hz (sqrt_nonneg (log N))
  rw [mul_self_sqrt (by linarith only [hl] : 0 ≤ log N)] at hs
  have hr : 0 ≤ log r := by
    rcases r.eq_zero_or_pos with e | e
    · simp [e]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ r from e))
  have hm := Dilate.amplified (front N r) (fun p ht => (hp p ht).1)
    (fun ht => (hp 2 ht).2.false) _ (by linarith only [hz, hr]) (front_moment hn r)
  linarith only [h, hm, hs, hl]

theorem mass_laplace (hn : threshold ≤ N) (he : Even N) (r D : ℕ) (hu : 0 ≤ u) :
    CN N * G N r D ≤ 2 * ((log r + 0.0000001 * log N) / 0.988797)^2 *
      exp (u * log D - damping N r u) := by
  have hcn : 0 ≤ CN N := le_trans (by norm_num) (Sector.cn N).le
  refine (mul_le_mul_of_nonneg_left (laplace_normalized he r D hu) hcn).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((front_cancel he r).trans ?_) (exp_pos _).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (X02.factor_prod_nonneg fun p hp => (front_spec N r p hp).1)
    ((le_div_iff₀' (by norm_num)).mpr (front_factor hn r)) 2) (by norm_num)

theorem mass_power (hn : threshold ≤ N) (he : Even N) (D : ℕ)
    (hb : 0 ≤ b) (hr : (r : ℝ) ≤ (N : ℝ)^b) :
    CN N * G N r D ≤ 2 * ((b + 0.0000001) / 0.988797)^2 * (log N)^2 := by
  have h := mass_laplace hn he r D (le_refl (0:ℝ))
  simp only [damping, neg_zero, zero_mul, exp_zero, sub_self, mul_zero, sum_const_zero,
    mul_one] at h
  have hl : 0 ≤ log N := by linarith only [Sector.at_tower hn]
  have hpos : 0 ≤ log r ∧ log r ≤ b * log N := by
    rcases r.eq_zero_or_pos with e | e
    · simp [e, mul_nonneg hb hl]
    have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
    rw [← log_rpow hN]
    exact ⟨log_nonneg (by exact_mod_cast (show 1 ≤ r from e)),
      log_le_log (by exact_mod_cast e) hr⟩
  refine h.trans ?_
  rw [mul_assoc, ← mul_pow, div_mul_eq_mul_div, add_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (add_nonneg hpos.1 (by positivity)) (by norm_num))
    (div_le_div_of_nonneg_right (add_le_add hpos.2 le_rfl) (by norm_num)) 2) (by norm_num)

theorem mass_147 (hn : threshold ≤ N) (he : Even N) (D : ℕ)
    (hr : (r:ℝ) ≤ (N:ℝ) ^ (0.147:ℝ)) :
    CN N * G N r D ≤ 0.044203 * (log N)^2 :=
  (mass_power hn he D (by norm_num) hr).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem mass_110 (hn : threshold ≤ N) (he : Even N) (D : ℕ)
    (hr : (r:ℝ) ≤ (N:ℝ) ^ (0.11:ℝ)) :
    CN N * G N r D ≤ 0.024752 * (log N)^2 :=
  (mass_power hn he D (by norm_num) hr).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem mass_06991 (hn : threshold ≤ N) (he : Even N) (D : ℕ)
    (hr : (r:ℝ) ≤ (N:ℝ) ^ (0.06991:ℝ)) :
    CN N * G N r D ≤ 0.01 * (log N)^2 :=
  (mass_power hn he D (by norm_num) hr).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

/-! A nonzero Laplace parameter on the support of the Layer moments. -/
open M50

/-- Eight equal steps give a polynomial lower bound for the local saving. -/
private def poly (x : ℝ) := 1 - (1 - 5/8*x + (5/8*x)^2/2)^8

private theorem quadratic {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ 1 - y + y^2/2 := by
  have hl : 1 + y + y^2/2 ≤ exp y := by
    simpa [sum_range_succ, Nat.factorial] using sum_le_exp_of_nonneg hy 3
  have hp : 0 ≤ 1 - y + y^2/2 := by linarith only [sq_nonneg (y-1)]
  have h : exp (-y) ≤ 1 - y + y^2/2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos y)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hp)
    linarith only [show 0 ≤ y^4 by positivity]
  exact h

private theorem poly_le {x : ℝ} (hx : 0 ≤ x) : poly x ≤ 1 - exp (-5*x) := by
  let y := 5/8*x
  have hy : 0 ≤ y := by unfold y; positivity
  have h := quadratic hy
  have he : -5*x = (↑(8 : ℕ) : ℝ) * -y := by unfold y; push_cast; ring
  rw [poly, he, exp_nat_mul]
  exact sub_le_sub_left (pow_le_pow_left₀ (exp_pos _).le h 8) _

/-- Integrate the polynomial by the verified prime moments, keeping both
signs of their errors. -/
private theorem poly_sum (hn : threshold ≤ N) :
    4.3514 ≤ ∑ p ∈ (Level.cap N).primesLE, (2 / (p:ℝ)) * poly (t N p) := by
  have he : (∑ p ∈ (Level.cap N).primesLE, (2 / (p:ℝ)) * poly (t N p)) =
      5 * W N 1 - 25/2 * W N 2
      + 2625/128 * W N 3 - 100625/4096 * W N 4
      + 371875/16384 * W N 5 - 546875/32768 * W N 6
      + 20859375/2097152 * W N 7 - 651171875/134217728 * W N 8
      + 521484375/268435456 * W N 9 - 341796875/536870912 * W N 10
      + 5810546875/34359738368 * W N 11 - 39306640625/1099511627776 * W N 12
      + 25634765625/4398046511104 * W N 13 - 6103515625/8796093022208 * W N 14
      + 30517578125/562949953421312 * W N 15 - 152587890625/72057594037927936 * W N 16 := by
    simp only [W, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold poly
    ring
  rw [he]
  have h1 := (abs_le.mp (Layer.prime_moments hn 0)).1
  have h2 := (abs_le.mp (Layer.prime_moments hn 1)).2
  have h3 := (abs_le.mp (Layer.prime_moments hn 2)).1
  have h4 := (abs_le.mp (Layer.prime_moments hn 3)).2
  have h5 := (abs_le.mp (Layer.prime_moments hn 4)).1
  have h6 := (abs_le.mp (Layer.prime_moments hn 5)).2
  have h7 := (abs_le.mp (Layer.prime_moments hn 6)).1
  have h8 := (abs_le.mp (Layer.prime_moments hn 7)).2
  have h9 := (abs_le.mp (Layer.prime_moments hn 8)).1
  have h10 := (abs_le.mp (Layer.prime_moments hn 9)).2
  have h11 := (abs_le.mp (Layer.prime_moments hn 10)).1
  have h12 := (abs_le.mp (Layer.prime_moments hn 11)).2
  have h13 := (abs_le.mp (Layer.prime_moments hn 12)).1
  have h14 := (abs_le.mp (Layer.prime_moments hn 13)).2
  have h15 := (abs_le.mp (Layer.prime_moments hn 14)).1
  have h16 := (abs_le.mp (Layer.prime_moments hn 15)).2
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]

/-- Deduct at most five times the scaled divisor moment for coincident classes. -/
theorem damping_lower (hn : threshold ≤ N) :
    4.3509 ≤ damping N (Level.cap N + 1) (5 / T N) := by
  have hs : primes (Level.cap N + 1) = (Level.cap N).primesLE := by
    ext p
    simp only [primes, mem_filter, mem_range, Nat.lt_succ_iff, Nat.mem_primesLE]
  have h := sub_le_sub (poly_sum hn) (mul_le_mul_of_nonneg_left
    (M63.divisor_bound hn) (by norm_num : (0:ℝ) ≤ 5))
  rw [show (4.3514:ℝ) - 5 * 0.0001 = 4.3509 by norm_num] at h
  refine h.trans ?_
  rw [damping, hs, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  have ht := (M62.t_bounds hn hp).1
  have eq : -(5 / T N) * log p = -5 * t N p := by
    rw [t, ite_eq_left (Nat.le_of_mem_primesLE hp)]
    ring
  rw [eq]
  have hb := mul_le_mul_of_nonneg_left (poly_le ht) (by positivity : (0:ℝ) ≤ 2 / p)
  by_cases hd : p ∣ N
  · have hh := div_le_div_of_nonneg_right (show 1 - exp (-5 * t N p) ≤ 5 * t N p by
      linarith only [add_one_le_exp (-5 * t N p)]) (Nat.cast_nonneg (α := ℝ) p)
    rw [a, ite_eq_left hd, ite_eq_left hd]
    simp only [div_eq_mul_inv] at hb hh ⊢
    linarith only [hb, hh]
  · rw [a, ite_eq_right hd, ite_eq_right hd, mul_zero, sub_zero]
    exact hb

/-- At a bounded level we may use the same tilted product for every row. -/
theorem mass_layer (hn : threshold ≤ N) (he : Even N) (r : ℕ) (hd : D ≤ Level.cap N) :
    CN N * G N r D ≤ 0.127008 * (log N)^2 * exp (5 / T N * log D - 4.3509) := by
  let z := Level.cap N + 1
  have hs : family r D ⊆ family z D := by
    intro s h
    refine mem_family.mpr ⟨fun p hp => mem_filter.mpr ⟨mem_range.mpr ?_, all_prime h hp⟩,
      (mem_family.mp h).2⟩
    exact Nat.lt_succ_of_le (M55.prime_le_cap hd h hp)
  have hg : G N r D ≤ G N z D := sum_le_sum_of_subset_of_nonneg hs
    fun t ht _ => (g_pos (a_bounds he z D t ht)).le
  have hsub : primes z ⊆ S N := by
    intro p hp
    obtain ⟨hl,hpr⟩ := mem_filter.mp hp
    exact M57.cap_subset_S N (Nat.mem_primesLE.mpr
      ⟨Nat.le_of_lt_succ (mem_range.mp hl), hpr⟩)
  have ha : K13.A N z ≤ M50.A N (S N) := by
    rw [← K13.full_mass he z, ← M53.full_mass (M57.S_spec N) he]
    exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hsub)
      fun _ ht _ => M53.g_nonneg (M57.S_spec N) he ht
  have hc : 0 ≤ CN N := le_trans (by norm_num) (Sector.cn N).le
  have ht : 0 < T N := by linarith only [M62.T_gt hn]
  refine (mul_le_mul_of_nonneg_left (hg.trans
    (laplace_normalized he z D (by positivity : 0 ≤ 5 / T N))) hc).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left ha hc).trans
    (M57.A_bound_sharp he (M56.factor_bound hn)))
    (exp_le_exp.mpr (sub_le_sub_left (damping_lower hn) _)) (exp_pos _).le (by positivity)

/-- A scalar test for a proposed level exponent and mass coefficient. -/
theorem mass_level (hn : threshold ≤ N) (he : Even N) (r : ℕ)
    (hb : 0 ≤ b) (hb' : b ≤ 0.249) (hd : (D:ℝ) ≤ (N:ℝ)^b)
    {C : ℝ} (hc : 0.127008 ≤ C * exp (4.3509 - 5*b/0.249)) :
    CN N * G N r D ≤ C * (log N)^2 := by
  have hN : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from above hn)
  have hu : D ≤ Level.cap N := Nat.le_floor (hd.trans
    (rpow_le_rpow_of_exponent_le hN.le (by linarith only [hb'])))
  have hL : log D ≤ b * log N := by
    rcases D.eq_zero_or_pos with h | h
    · simp [h, mul_nonneg hb (log_pos hN).le]
    rw [← log_rpow (zero_lt_one.trans hN)]
    exact log_le_log (by exact_mod_cast h) hd
  have ht : 0 < T N := by linarith only [M62.T_gt hn]
  have hx : 5 / T N * log D ≤ 5 * b / 0.249 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht, T, show (0.249 : ℝ) = 249 / 1000 by norm_num]
    linarith only [hL]
  have hx' := exp_le_exp.mpr (show 5 / T N * log D - 4.3509 ≤ -(4.3509 - 5*b/0.249)
    by linarith only [hx])
  rw [exp_neg] at hx'
  refine (mass_layer hn he r hu).trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℝ) ≤ 0.127008)).trans
    ((mul_inv_le_iff₀ (exp_pos _)).mpr hc)

/-- The coefficient 0.01 holds for all rows through level N^0.09. -/
theorem mass_level_090 (hn : threshold ≤ N) (he : Even N) (r : ℕ)
    (hd : (D:ℝ) ≤ (N:ℝ) ^ (0.09:ℝ)) :
    CN N * G N r D ≤ 0.01 * (log N)^2 := by
  apply mass_level hn he r (by norm_num) (by norm_num) hd
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.543) 11).trans
    (exp_le_exp.mpr (by norm_num : (2.543:ℝ) ≤ 4.3509 - 5*0.09/0.249))
  exact le_trans (by norm_num [sum_range_succ,Nat.factorial])
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.01))

theorem mass_level_110 (hn : threshold ≤ N) (he : Even N) (r : ℕ)
    (hd : (D:ℝ) ≤ (N:ℝ) ^ (0.11:ℝ)) :
    CN N * G N r D ≤ 0.01492 * (log N)^2 := by
  apply mass_level hn he r (by norm_num) (by norm_num) hd
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.142) 11).trans
    (exp_le_exp.mpr (by norm_num : (2.142:ℝ) ≤ 4.3509 - 5*0.11/0.249))
  exact le_trans (by norm_num [sum_range_succ,Nat.factorial])
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.01492))

theorem row_mono (he : Even N) (D : ℕ) (hr : r ≤ z) : G N r D ≤ G N z D := by
  have hs : family r D ⊆ family z D := by
    intro s h
    refine mem_family.mpr ⟨fun p hp => ?_, (mem_family.mp h).2⟩
    obtain ⟨hl,hpr⟩ := mem_filter.mp (allowed h hp)
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hl).trans_le hr), hpr⟩
  exact sum_le_sum_of_subset_of_nonneg hs fun t ht _ => (g_pos (a_bounds he z D t ht)).le

/-- The failure at exponent 0.11 persists for a prime cutoff and the finite
level floor(N^0.49), without taking the full powerset. -/
theorem finite_obstruction (hn : threshold ≤ N) (he : Even N) :
    ∃ r : ℕ, r.Prime ∧ (r : ℝ) ≤ (N : ℝ) ^ (0.11 : ℝ) ∧
      0.0129 * (log N)^2 < CN N * G N r (M68.limit N) := by
  let z := Cut.z N 0.1099
  have hb : (0.01:ℝ) ≤ 0.1099 := by norm_num
  have hz : 3 ≤ z := R51.three_le_z hn hb
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hlog : 0.1099 * log N ≤ log z ∧ log z ≤ 0.1099 * log N + 1 := R51.log_z hn hb
  obtain ⟨r,hpr,hr,hu⟩ := Nat.exists_prime_lt_and_le_two_mul z (by omega)
  refine ⟨r,hpr,?_,?_⟩
  · have hp : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
    have hNr : (0:ℝ) < N := by exact_mod_cast hN
    refine (show (r:ℝ) ≤ 2 * z by exact_mod_cast hu).trans ?_
    apply (log_le_log_iff (by positivity) (rpow_pos_of_pos hNr _)).mp
    rw [log_mul (by norm_num) hp.ne', log_rpow hNr]
    linarith only [ht, hlog.2, log_two_lt_d9]
  have hg : K13.A N z * 0.856 ≤ G N z (M68.limit N) :=
    F13.retained hn he (d := 0.269) (r := 0.045) hb (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have ha : 0 < K13.A N z := M53.A_pos (fun _ hp => (mem_filter.mp hp).2) he
  have hd := Q11.density_nonneg ((primes z).erase 2)
    (fun _ hp => (mem_filter.mp (mem_of_mem_erase hp)).2)
  have h := R53.scalar (by norm_num : (0:ℝ) < 0.1099) hl ha hc
    (by norm_num : (0:ℝ) < 0.856) hd (R52.density_bound_div hn hz hb hlog.1 M68.initial)
    (M68.product_lower hN he hz) hg
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (row_mono he (M68.limit N) hr.le) hc.le)
  norm_num at h
  linarith only [h, sq_pos_of_pos hl]

/-- A quadratic lower estimate for the Laplace saving at small parameters. -/
theorem tilt_lower (he : Even N) (hz : 2 ≤ z) (hu : 0 ≤ u) :
    u * K13.L N z - u^2/2 * ((log z)^2 + 20*log z) ≤ damping N z u := by
  have hsq : (∑ p ∈ primes z, (log p)^2 * a N p) ≤ (log z)^2 + 20*log z := by
    have sub : primes z ⊆ z.primesLE := fun _ hp =>
      Nat.mem_primesLE.mpr ⟨(mem_range.mp (mem_filter.mp hp).1).le, (mem_filter.mp hp).2⟩
    refine le_trans ?_ (F13.prime_second hz)
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · refine sum_le_sum fun p _ => ?_
      have ha : a N p ≤ 2/(p:ℝ) := by
        unfold a
        exact div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg p)
      exact (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans_eq (by ring)
    · intro p hp _
      have hl := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
      positivity
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hsq
      (by positivity : (0:ℝ) ≤ u^2/2)) _) ?_
  rw [K13.L,damping,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  have hpr := (mem_filter.mp hp).2
  have h := mul_nonneg hu (log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hpr.one_le))
  have ha := (a_mem_Ioo he hpr).1
  rw [neg_mul]
  linarith only [mul_le_mul_of_nonneg_left (quadratic h) ha.le]

theorem mean_lower (hn : threshold ≤ N) (hz : 3 ≤ z) :
    2*log z - 12 - 5*√(log N) ≤ K13.L N z := by
  have hm : (0:ℝ) < ((z-1:ℕ):ℝ) := by exact_mod_cast (show 0<z-1 by omega)
  have ht := log_le_log (show (0:ℝ)<z by exact_mod_cast (show 0 < z by omega))
    (show (z:ℝ) ≤ 2 * ((z-1:ℕ):ℝ) by exact_mod_cast (show z≤2*(z-1) by omega))
  rw [log_mul (by norm_num) hm.ne'] at ht
  have hf := (M59.F_bounds_five (show 0 ≤ log ((z-1:ℕ):ℝ) from
    log_nonneg (by exact_mod_cast (show 1≤z-1 by omega)))).1
  rw [M50.F, exp_log hm, Nat.floor_natCast,
    ← show primes z = (z-1).primesLE from Nat.primesBelow_eq_primesLE_sub_one z] at hf
  have h0 : N ≠ 0 := (lt_of_lt_of_le (by decide : 0<2) (above hn)).ne'
  have hd := M63.sqrt_bound hn (s := (primes z).filter fun p => p ∣ N)
    (fun p hp => Nat.mem_primeFactors.mpr
      ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2,h0⟩)
  have eq : K13.L N z = 2 * (∑ p ∈ primes z, log p / (p:ℝ)) -
      ∑ p ∈ primes z with p ∣ N, log p / (p:ℝ) := by
    rw [K13.L,mul_sum,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p ∣ N <;> simp [a,h] <;> ring
  rw [eq]
  linarith only [ht,hf,hd,log_two_lt_d9]

/-- At the project level, tilting by twice the reciprocal logarithm improves
the full product bound for every row through exponent 0.147. -/
theorem mass_147_cap (hn : threshold ≤ N) (he : Even N) (hd : D ≤ Level.cap N)
    (hr : (r:ℝ) ≤ (N:ℝ)^(0.147:ℝ)) :
    CN N * G N r D ≤ 0.0422 * (log N)^2 := by
  let z := Cut.z N 0.147
  have hrz : r ≤ z := Nat.cast_le.mp (hr.trans (Nat.le_ceil _))
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have hb : (0.01:ℝ) ≤ 0.147 := by norm_num
  have hz : 3 ≤ z := R51.three_le_z hn hb
  have hzlog : 0.147*log N ≤ log z ∧ log z ≤ 0.147*log N+1 := R51.log_z hn hb
  have hx : 10^8 ≤ √(log N) := le_sqrt_of_sq_le (le_trans (by norm_num) ht)
  have hs := mul_le_mul_of_nonneg_right hx (sqrt_nonneg (log N))
  rw [mul_self_sqrt hl.le] at hs
  have hD : log D ≤ 0.249 * log N := by
    rcases D.eq_zero_or_pos with e | e
    · simp [e]
      positivity
    have hk := log_le_log (by exact_mod_cast e : (0:ℝ)<D)
      ((Nat.cast_le.mpr hd).trans (Level.cap_le N))
    have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
    rw [log_rpow hN] at hk
    linarith only [hk]
  let v := 2/log N
  have hv : 0 ≤ v := by unfold v; positivity
  have hvL : v*log N = 2 := div_mul_cancel₀ _ hl.ne'
  have hmu : 0.29399*log N ≤ K13.L N z := by
    linarith only [mean_lower hn hz, hzlog.1, ht, hs]
  have hsq := pow_le_pow_left₀ (show 0 ≤ log z + 10 by linarith only [hzlog.1,hl])
    (show log z+10 ≤ 0.14701*log N by linarith only [hzlog.2,ht]) 2
  have ht' : v^2/2*((log z)^2+20*log z) ≤ 0.0433 := by
    have h : (log z)^2+20*log z ≤ (0.14701*log N)^2 := by linarith only [hsq]
    have h2 : (v * log N)^2 = 2^2 := by rw [hvL]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg v),h2]
  have hx' : v*log D - damping N z v ≤ -0.0466 := by
    linarith only [tilt_lower he (show 2 ≤ z by omega) hv,ht',
      mul_le_mul_of_nonneg_left hD hv,mul_le_mul_of_nonneg_left hmu hv,hvL]
  have hex : exp (v*log D - damping N z v) ≤ (1.04768:ℝ)⁻¹ := by
    refine (exp_le_exp.mpr hx').trans ?_
    rw [exp_neg]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr
      (le_trans (by norm_num [sum_range_succ,Nat.factorial])
        (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0466) 3))
  have hp : 0 ≤ (log z + 0.0000001*log N) / 0.988797 :=
    div_nonneg (by linarith only [hzlog.1,hl]) (by norm_num)
  have hu : (log z + 0.0000001*log N)/0.988797 ≤ (0.147001 / 0.988797) * log N := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [ht,hzlog.2]) (by norm_num)
  have hc : 0 ≤ CN N := le_trans (by norm_num) (Sector.cn N).le
  refine (mul_le_mul_of_nonneg_left (row_mono he D hrz) hc).trans
    ((mass_laplace hn he z D hv).trans ?_)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 2)
    (by norm_num : (0:ℝ)≤2)) hex (exp_pos _).le (by positivity)).trans ?_
  rw [mul_pow, ← mul_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end Article169.L15
