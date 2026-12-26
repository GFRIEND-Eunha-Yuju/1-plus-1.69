import Article169

/-! A fourth moment bound for the Selberg mass at level N^0.14725.
Only the prime support is rescaled. The local densities and singular series
are evaluated at the original even integer throughout. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open scoped Classical

namespace Article169.L04
open Finset Real M50 Y05 Y15

variable {N D r p : ℕ}

def scale (N : ℕ) := 0.14725 * log N
def support (N : ℕ) := (⌊exp (scale N)⌋₊).primesLE
def oddBox (N : ℕ) := (support N).erase 2 ∪ X02.divisors N

private theorem scales (hn : threshold ≤ N) :
    0 < scale N ∧ scale N ≤ T N ∧ 0 < T N := by
  unfold scale T
  constructor
  · linarith only [Sector.at_tower hn]
  constructor <;> linarith only [Sector.at_tower hn]

private theorem support_sub (hn : threshold ≤ N) :
    support N ⊆ (Level.cap N).primesLE := by
  rw [support, M62.primesLE_eq_filter hn (scales hn).2.1]
  exact filter_subset _ _

private theorem prime (N : ℕ) : ∀ p ∈ support N, p.Prime :=
  fun _ hp => Nat.prime_of_mem_primesLE hp

private theorem t_eq (hn : threshold ≤ N) (hp : p ∈ support N) :
    t N p = log p / T N :=
  ite_eq_left (Nat.le_of_mem_primesLE (support_sub hn hp))

private theorem divisor_bound (hn : threshold ≤ N) :
    (∑ p ∈ support N with p ∣ N, t N p / p) ≤ 0.0001 := by
  refine le_trans ?_ (M63.divisor_bound hn)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (support_sub hn))
    fun p _ _ => div_nonneg (M66.t_bounds hn p).1 (Nat.cast_nonneg _)

/-- The local mean includes the loss of one class at primes dividing N. -/
theorem mean_lower (hn : threshold ≤ N) : 1.1826 ≤ mu N (support N) := by
  have ht := (scales hn).2.2
  have eq : mu N (support N) = 2 * F (scale N) / T N -
      ∑ p ∈ support N with p ∣ N, t N p / p := by
    change mu N (support N) = 2 * (∑ p ∈ support N, log p / (p:ℝ)) / T N - _
    rw [mu, mul_sum, sum_div, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [t_eq hn hp]
    by_cases hd : p ∣ N <;> simp [a, hd] <;> ring
  have h : 1.1827 ≤ 2 * F (scale N) / T N := by
    rw [le_div_iff₀ ht]
    have hl := (M59.F_bounds (scales hn).1.le).1
    unfold scale at hl ⊢
    unfold T
    linarith only [hl, Sector.at_tower hn]
  rw [eq]
  linarith only [h, divisor_bound hn]

private def primeMoment (N j : ℕ) :=
  ∑ p ∈ support N, 2 / (p : ℝ) * t N p ^ j

/-- The short logarithmic endpoint is exactly 589/996 of the original scale. -/
private theorem moment_bound (hn : threshold ≤ N) (j : ℕ) (hj : 1 ≤ j) :
    |primeMoment N (j+1) - 2 / ((j : ℝ)+1) * (589/996)^(j+1)| ≤
      0.0001 * (589/996)^(j+1) := by
  let w := fun p : ℕ => log p / (p : ℝ)
  let x := fun p : ℕ => log p
  let f := fun u : ℝ => ∑ p ∈ support N, if x p ≤ u then w p else 0
  obtain ⟨hz, hu, ht⟩ := scales hn
  have hx : ∀ p ∈ support N, 0 ≤ x p ∧ x p ≤ scale N := by
    intro p hp
    rw [support, M62.primesLE_eq_filter hn hu] at hp
    exact ⟨(M62.log_bounds hn (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have hf (u : ℝ) (h : u ≤ scale N) : F u = f u := by
    have he : (⌊exp u⌋₊).primesLE = (support N).filter (fun p : ℕ => log p ≤ u) := by
      rw [M62.primesLE_eq_filter hn (h.trans hu), support, M62.primesLE_eq_filter hn hu]
      ext p
      simp only [mem_filter]
      exact ⟨fun hp => ⟨⟨hp.1, hp.2.trans h⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
    rw [F, he, sum_filter]
  have hb : ∀ u ∈ Set.Icc 0 (scale N), u - 10 ≤ f u ∧ f u ≤ u + 10 := by
    intro u h
    rw [← hf u h.2]
    exact M59.F_bounds h.1
  have hi := M60.layer_integrable (support N) w x (scale N) j
  have he := M61.weighted_integral_bound hz hj hb hi
  rw [M60.layer_integral _ _ _ hz hj hx] at he
  let B := ∑ p ∈ support N, w p * (x p)^j
  have hsum : (∑ p ∈ support N, w p * (scale N ^ j - (x p)^j)) =
      scale N ^ j * F (scale N) - B := by
    change _ = scale N ^ j * (∑ p ∈ support N, w p) - ∑ p ∈ support N, w p * (x p)^j
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [hsum] at he
  have hbig : (10 : ℝ)^30 < scale N := by unfold scale; linarith only [K15.huge hn]
  have mass := PMom.scalar j hbig (M59.F_bounds hz.le) he
  have eq : primeMoment N (j+1) * (T N)^(j+1) = 2 * B := by
    unfold primeMoment B
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [t_eq hn hp, mul_assoc, ← mul_pow, div_mul_cancel₀ _ ht.ne', pow_succ]
    dsimp only [w, x]
    ring
  have hr : (589 / 996 : ℝ) * T N = scale N := by unfold T scale; ring
  have hpos := pow_pos ht (j+1)
  apply le_of_mul_le_mul_right _ hpos
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul, eq,
    mul_assoc, mul_assoc, ← mul_pow, hr]
  exact mass

private theorem moment2 (hn : threshold ≤ N) : primeMoment N 2 ≤ 0.3498 := by
  have h := (abs_le.mp (moment_bound hn 1 le_rfl)).2
  norm_num at h
  linarith only [h]

theorem variance_upper (hn : threshold ≤ N) : V N (support N) ≤ 0.3498 := by
  refine le_trans ?_ (moment2 hn)
  refine sum_le_sum fun p _ => ?_
  have ha : 0 ≤ a N p := div_nonneg (by split <;> norm_num) (Nat.cast_nonneg _)
  have hu : a N p ≤ 2 / (p : ℝ) :=
    div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg p)
  unfold v
  rw [mul_comm (2 / (p : ℝ))]
  exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) ha) (sub_le_self _ ha)).trans
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _))

theorem cubic_lower (hn : threshold ≤ N) (he : Even N) : 0.1365 ≤ M50.C N (support N) := by
  have h := (abs_le.mp (moment_bound hn 2 (by decide))).1
  norm_num at h
  have hs : (∑ p ∈ support N, t N p / (p : ℝ)^2) ≤ 0.0001 := by
    refine le_trans ?_ (M64.sum_t_div_sq_le hn)
    exact sum_le_sum_of_subset_of_nonneg (support_sub hn)
      fun p _ _ => div_nonneg (M66.t_bounds hn p).1 (sq_nonneg _)
  have hc : primeMoment N 3 - M50.C N (support N) ≤
      (∑ p ∈ support N with p ∣ N, t N p / p) +
      12 * ∑ p ∈ support N, t N p / (p : ℝ)^2 := by
    rw [primeMoment, M50.C, ← sum_sub_distrib, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_div_assoc]
    exact M66.pointwise_loss hn he (prime N p hp)
  linarith only [h, divisor_bound hn, hs, hc]

theorem fourth_upper (hn : threshold ≤ N) : K N (support N) ≤ 0.0612 := by
  have h := (abs_le.mp (moment_bound hn 3 (by decide))).2
  norm_num at h
  have hm : primeMoment N 4 ≤ 0.0612 := by linarith only [h]
  refine le_trans ?_ hm
  refine sum_le_sum fun p _ => ?_
  have hu : a N p ≤ 2 / (p : ℝ) :=
    div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg p)
  rw [k, mul_comm]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

private theorem exp_scale (hn : threshold ≤ N) :
    exp (scale N) = (N : ℝ) ^ (0.14725 : ℝ) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  rw [rpow_def_of_pos hN, scale, mul_comm]

private theorem family_sub (hn : threshold ≤ N)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (0.14725 : ℝ)) (r : ℕ) :
    family r D ⊆ (support N).powerset := by
  intro u h
  refine mem_powerset.mpr fun p hp => Nat.mem_primesLE.mpr ⟨?_, all_prime h hp⟩
  have hs := downward r D u h {p} (singleton_subset_iff.mpr hp)
  have hD : p ≤ D := by simpa [Sift.modulus] using (mem_family.mp hs).2
  exact hD.trans (Nat.le_floor (hu.trans_eq (exp_scale hn).symm))

private theorem deviation (hn : threshold ≤ N)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (0.14725 : ℝ)) {u : Finset ℕ} (h : u ∈ family r D) :
    y N (support N) u ≤ -0.5912 := by
  have ht := (scales hn).2.2
  have hm : 0 < Sift.modulus u := prod_pos fun p hp => (all_prime h hp).pos
  have hnz : ∀ p ∈ u, (p : ℝ) ≠ 0 := fun p hp => by exact_mod_cast (all_prime h hp).ne_zero
  have hl : log (Sift.modulus u) ≤ scale N := by
    rw [log_le_iff_le_exp (by exact_mod_cast hm), exp_scale hn]
    exact (Nat.cast_le.mpr (mem_family.mp h).2).trans hu
  have hsum : (∑ p ∈ u, t N p) ≤ 0.5914 := by
    calc
      _ = ∑ p ∈ u, log p / T N :=
        sum_congr rfl fun p hp => t_eq hn (mem_powerset.mp (family_sub hn hu r h) hp)
      _ = log (Sift.modulus u) / T N := by
        rw [← sum_div, ← log_prod hnz, Sift.modulus, Nat.cast_prod]
      _ ≤ 0.5914 := by
        rw [div_le_iff₀ ht, T]
        unfold scale at hl
        linarith only [hl, Sector.at_tower hn]
  unfold y
  linarith only [hsum, mean_lower hn]

private def majorant (x : ℝ) := (0.30 - 0.93*x + 0.43*x^2)^2

private theorem majorant_ge {x : ℝ} (hx : x ≤ -0.5912) : 1 ≤ majorant x := by
  apply one_le_pow₀
  nlinarith only [hx, sq_nonneg (x + 0.5912)]

private theorem expansion (N : ℕ) (s : Finset ℕ) :
    (∑ u ∈ s.powerset, g (a N) u * majorant (y N s u)) =
      0.09 * M N s 0 - 0.558 * M N s 1 + 1.1229 * M N s 2 -
        0.7998 * M N s 3 + 0.1849 * M N s 4 := by
  have identity (w x : ℝ) : w * majorant x =
      0.09 * (w * x^0) - 0.558 * (w * x^1) + 1.1229 * (w * x^2) -
        0.7998 * (w * x^3) + 0.1849 * (w * x^4) := by unfold majorant; ring
  simp only [identity, sum_add_distrib, sum_sub_distrib, ← mul_sum, M]

/-- The square majorizes the support condition and is nonnegative elsewhere. -/
theorem truncated (hn : threshold ≤ N) (he : Even N)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (0.14725 : ℝ)) (r : ℕ) :
    Selberg.G N r D ≤ 0.453 * M50.A N (support N) := by
  have hs := prime N
  have hA := (M53.A_pos hs he).le
  obtain ⟨h1, h2, h3, h4⟩ := Centered.moments he hs
  have key : Selberg.G N r D ≤
      ∑ u ∈ (support N).powerset, g (a N) u * majorant (y N (support N) u) := by
    refine le_trans (sum_le_sum (g := fun u => g (a N) u * majorant (y N (support N) u))
      (fun u h => ?_)) ?_
    · exact le_mul_of_one_le_right (M53.g_nonneg hs he (family_sub hn hu r h))
        (majorant_ge (deviation hn hu h))
    · exact sum_le_sum_of_subset_of_nonneg (family_sub hn hu r)
        fun u h _ => mul_nonneg (M53.g_nonneg hs he h) (sq_nonneg _)
  rw [expansion, M53.M_zero hs he, h1, h2, h3] at key
  have hv : 0 ≤ V N (support N) := by
    refine sum_nonneg fun p hp => ?_
    have ha := a_mem_Ioo he (hs p hp)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) ha.1.le) (sub_nonneg.mpr ha.2.le)
  have hv2 := pow_le_pow_left₀ hv (variance_upper hn) 2
  linarith only [key, hA, h4, mul_le_mul_of_nonneg_left (variance_upper hn) hA,
    mul_le_mul_of_nonneg_left (cubic_lower hn he) hA,
    mul_le_mul_of_nonneg_left (fourth_upper hn) hA, mul_le_mul_of_nonneg_left hv2 hA]

private theorem odd_spec (N : ℕ) : ∀ p ∈ oddBox N, p.Prime ∧ 2 < p := by
  intro p hp
  rcases mem_union.mp hp with h | h
  · obtain ⟨hne, hm⟩ := mem_erase.mp h
    have hpr := prime N p hm
    exact ⟨hpr, hpr.two_le.lt_of_ne hne.symm⟩
  · exact ⟨X02.divisor_prime h, (mem_filter.mp h).2⟩

/-- The odd prime factors of N are needed for cancellation even above the cutoff. -/
private theorem box_moment (hn : threshold ≤ N) :
    ∑ p ∈ oddBox N, log p / (p + 1) ≤ scale N + 5 * √(log N) + 10 := by
  have hcut : (∑ p ∈ support N, log p / (p : ℝ)) ≤ scale N + 10 :=
    (M59.F_bounds (scales hn).1.le).2
  have hdiv := M63.sqrt_bound hn (show X02.divisors N ⊆ N.primeFactors from filter_subset _ _)
  have hsub : oddBox N ⊆ support N ∪ X02.divisors N :=
    union_subset_union (erase_subset _ _) (Subset.refl _)
  have hf (p : ℕ) (hp : p ∈ support N ∪ X02.divisors N) : 0 ≤ log p := by
    have hpr : p.Prime := (mem_union.mp hp).elim (prime N p) X02.divisor_prime
    exact log_nonneg (by exact_mod_cast hpr.one_le)
  calc
    _ ≤ ∑ p ∈ oddBox N, log p / (p : ℝ) := by
      refine sum_le_sum fun p hp => div_le_div_of_nonneg_left (hf p (hsub hp)) ?_ ?_
      · exact_mod_cast (odd_spec N p hp).1.pos
      · exact le_add_of_nonneg_right zero_le_one
    _ ≤ ∑ p ∈ support N ∪ X02.divisors N, log p / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => div_nonneg (hf p hp) (Nat.cast_nonneg _)
    _ ≤ _ := by
      have hcross : 0 ≤ ∑ p ∈ support N ∩ X02.divisors N, log p / (p : ℝ) :=
        sum_nonneg fun p hp => div_nonneg (hf p (mem_union_left _ (mem_inter.mp hp).1))
          (Nat.cast_nonneg _)
      refine (le_add_of_nonneg_right hcross).trans ?_
      rw [sum_union_inter]
      linarith only [hcut, hdiv]

/-- Pair each odd prime in the tail with its even successor. The telescoping
product over both sets gives a lower bound for the square of the correction. -/
private theorem paired_tail (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 101 < p) :
    0.995 ≤ ∏ p ∈ s, Moment.c p := by
  have disj : Disjoint s (s.image (· + 1)) := by
    refine disjoint_left.mpr fun p hp hm => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hm
    obtain ⟨p', hp'⟩ := hs _ hp
    obtain ⟨q', hq'⟩ := hs _ hq
    obtain ⟨i, hi⟩ := p'.odd_of_ne_two (by omega)
    obtain ⟨j, hj⟩ := q'.odd_of_ne_two (by omega)
    omega
  have ht := P11.telescoping (s ∪ s.image (· + 1)) (by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact (hs p h).2
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h
    exact (hs q hq).2.trans (Nat.lt_succ_self _))
  have inj : Set.InjOn (fun p : ℕ => p + 1) (s : Set ℕ) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  have shift (p : ℕ) : cFactor (p+1) = Moment.c p := by simp [cFactor, Moment.c]
  rw [prod_union disj, prod_image inj] at ht
  simp only [shift] at ht
  have hn (p : ℕ) (hp : p ∈ s) : 0 ≤ cFactor p := by
    have h : (101 : ℝ) < p := by exact_mod_cast (hs p hp).2
    exact sub_nonneg.mpr (div_le_self zero_le_one (one_le_pow₀ (by linarith)))
  have hle : (∏ p ∈ s, cFactor p) ≤ ∏ p ∈ s, Moment.c p := by
    refine prod_le_prod₀ hn fun p hp => sub_le_sub_left ?_ _
    have h : (101 : ℝ) < p := by exact_mod_cast (hs p hp).2
    exact div_le_div_of_nonneg_left zero_le_one (by nlinarith)
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have hpos := (prod_nonneg hn).trans hle
  have hsq := ht.trans (mul_le_mul_of_nonneg_right hle hpos)
  nlinarith only [hpos, hsq]

private theorem correction (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    0.80789 ≤ Moment.mass s * ∏ p ∈ s, (1 - 1/(p:ℝ)) := by
  have eq : Moment.mass s * ∏ p ∈ s, (1 - 1/(p:ℝ)) = ∏ p ∈ s, Moment.c p := by
    rw [Moment.mass, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by unfold Moment.c; ring
  rw [eq, ← prod_filter_mul_prod_filter_not s (fun p => p ≤ 101)]
  have hf := Moment.front_bound (s.filter fun p => p ≤ 101) (fun p h =>
    ⟨(hs p (mem_filter.mp h).1).1, (hs p (mem_filter.mp h).1).2, (mem_filter.mp h).2⟩)
  have ht := paired_tail (s.filter fun p => ¬p ≤ 101) (fun p h =>
    ⟨(hs p (mem_filter.mp h).1).1, lt_of_not_ge (mem_filter.mp h).2⟩)
  exact le_trans (by norm_num) (mul_le_mul hf.le ht (by norm_num) (by linarith only [hf]))

theorem factor_bound (hn : threshold ≤ N) :
    ∏ p ∈ oddBox N, X02.factor p ≤ 0.1482 * log N := by
  have hp := odd_spec N
  have hl := Sector.at_tower hn
  have ht : 1000 ≤ scale N + 5 * √(log N) + 10 := by
    unfold scale
    linarith only [hl, sqrt_nonneg (log N)]
  have hm := Dilate.amplified (oddBox N) (fun p h => (hp p h).1)
    (fun h => (hp 2 h).2.false) _ ht (box_moment hn)
  have hf := X02.factor_prod_nonneg (s := oddBox N) fun p h => (hp p h).1
  have h := mul_le_mul_of_nonneg_right (correction _ hp) hf
  rw [mul_assoc, ← prod_mul_distrib] at h
  have eq : (∏ p ∈ oddBox N, (1 - 1/(p : ℝ)) * X02.factor p) = 1 := by
    refine prod_eq_one fun p hh => ?_
    have h₁ : 1 < (p : ℝ) := by exact_mod_cast (hp p hh).1.one_lt
    rw [X02.factor, one_div, mul_inv_cancel₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h₁)).ne']
  rw [eq, mul_one] at h
  have hz : 10^8 ≤ √(log N) := le_sqrt_of_sq_le (le_trans (by norm_num) hl)
  have hs := mul_le_mul_of_nonneg_right hz (sqrt_nonneg (log N))
  rw [mul_self_sqrt (by linarith only [hl] : 0 ≤ log N)] at hs
  unfold scale at hm
  linarith only [h, hm, hs, hl]

/-- Enlarge the Euler product only after taking the truncated moment. -/
theorem normalized_product (hn : threshold ≤ N) (he : Even N) :
    CN N * M50.A N (support N) ≤ 2 * (0.1482 * log N)^2 := by
  have ho := odd_spec N
  have hs : support N ⊆ insert 2 (oddBox N) := by
    intro p hp
    by_cases h : p = 2
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨h, hp⟩))
  have hprime : ∀ p ∈ insert 2 (oddBox N), p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hm
    · exact Nat.prime_two
    · exact (ho p hm).1
  have ha : M50.A N (support N) ≤ M50.A N (insert 2 (oddBox N)) := by
    apply prod_le_prod_of_subset_of_one_le₀ hs
    · exact fun p hp => (inv_pos.mpr (sub_pos.mpr (a_mem_Ioo he (prime N p hp)).2)).le
    intro p hp _
    have hh := a_mem_Ioo he (hprime p hp)
    exact (one_le_inv₀ (sub_pos.mpr hh.2)).mpr (sub_le_self _ hh.1.le)
  have h2 : (1 - a N 2)⁻¹ = 2 := by norm_num [a, even_iff_two_dvd.mp he]
  rw [M53.A_insert (show 2 ∉ oddBox N from fun h => (ho 2 h).2.false), h2] at ha
  refine (mul_le_mul_of_nonneg_left ha (by linarith only [Sector.cn N] : 0 ≤ CN N)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Z09.cancel N _ ho (fun _ h => mem_union_right _ h)).trans ?_
  exact pow_le_pow_left₀ (X02.factor_prod_nonneg fun p h => (ho p h).1) (factor_bound hn) 2

/-- Uniform in the row and including the zero level. -/
theorem mass (hn : threshold ≤ N) (he : Even N)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (0.14725 : ℝ)) (r : ℕ) :
    CN N * Selberg.G N r D ≤ 0.0199 * (log N)^2 := by
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  linarith only [mul_le_mul_of_nonneg_left (truncated hn he hu r) hcn,
    normalized_product hn he, sq_nonneg (log N)]

/-- The relaxed mass bound at the same cutoff. -/
theorem mass_le (hn : threshold ≤ N) (he : Even N)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (0.14725 : ℝ)) (r : ℕ) :
    CN N * Selberg.G N r D ≤ 0.025 * (log N)^2 :=
  (mass hn he hu r).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

/-- Price per unit of row length, in units of H(N) / N. -/
theorem price_floor (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (0.14725 : ℝ)) (r q : ℕ) :
    (10000 / 199 : ℝ) * H N * ((G18.topS N r q (Thin.highStart N) - q : ℕ) : ℝ) ≤
      (N : ℝ) * G18.main N r q D := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  let len : ℝ := ((G18.topS N r q (Thin.highStart N) - q : ℕ) : ℝ)
  have hlen : 0 ≤ len := Nat.cast_nonneg _
  rw [G18.main, ← mul_div_assoc, le_div_iff₀ (Selberg.G_pos he hd r)]
  have h := mul_le_mul_of_nonneg_right (mass hn he hu r)
    (show 0 ≤ 10000 / 199 * (N : ℝ) * len / (log N)^2 by positivity)
  unfold H
  change 10000 / 199 * (CN N * N / (log N)^2) * len * Selberg.G N r D ≤ (N : ℝ) * len
  convert h using 1
  · ring
  · field_simp
    ring

/-- The same price floor holds for the weighted sum with a separate level per row. -/
theorem sum_price_floor (hn : threshold ≤ N) (he : Even N) (d : ℕ → ℕ → ℕ)
    (hd : ∀ r ∈ Thin.latePrimes N, ∀ q ∈ G18.rows N r (Thin.highStart N),
      1 ≤ d r q ∧ (d r q : ℝ) ≤ (N : ℝ) ^ (0.14725 : ℝ)) :
    (10000 / 199 : ℝ) * H N *
      (∑ r ∈ Thin.latePrimes N, ∑ q ∈ G18.rows N r (Thin.highStart N),
        Band.value N r * ((G18.topS N r q (Thin.highStart N) - q : ℕ) : ℝ)) ≤
    (N : ℝ) * ∑ r ∈ Thin.latePrimes N, ∑ q ∈ G18.rows N r (Thin.highStart N),
      Band.value N r * G18.main N r q (d r q) := by
  simp only [mul_sum]
  refine sum_le_sum fun r hr => sum_le_sum fun q hq => ?_
  have hv : 0 ≤ Band.value N r := by
    unfold Band.value
    linarith only [(V20.debit_bounds (Tables.level N r)).2]
  obtain ⟨hl, hu⟩ := hd r hr q hq
  rw [mul_left_comm, mul_left_comm (N : ℝ)]
  exact mul_le_mul_of_nonneg_left (price_floor hn he hl hu r q) hv

end Article169.L04
