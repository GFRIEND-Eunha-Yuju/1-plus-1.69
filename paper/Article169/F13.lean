import Article169.Thin

/-! A one-sided second moment estimate for the Selberg cutoff. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Classical
namespace Article169.F13
open Finset Real M50 Y05 Y15

variable {N z D : ℕ}

/-- Variance of the logarithm of the squarefree modulus. -/
def Var (N z : ℕ) : ℝ :=
  ∑ p ∈ primes z, (log p)^2 * a N p * (1 - a N p)

private theorem layer_eq {u : ℝ} (hu : u ≤ log z) (hz : 2 ≤ z) :
    F u = ∑ p ∈ z.primesLE, if log p ≤ u then log p / (p : ℝ) else 0 := by
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have h : (⌊exp u⌋₊).primesLE = z.primesLE.filter (fun p : ℕ => log p ≤ u) := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hpr⟩
      have hp := (Nat.le_floor_iff (exp_pos u).le).mp hle
      have hle' : (p : ℝ) ≤ z := hp.trans ((exp_le_exp.mpr hu).trans_eq (exp_log hz0))
      exact ⟨⟨Nat.cast_le.mp hle', hpr⟩, (log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mpr hp⟩
    · rintro ⟨⟨_, hpr⟩, hl⟩
      exact ⟨Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp hl), hpr⟩
  rw [F, h, sum_filter]

/-- Partial summation with the constant kernel gives leading coefficient one. -/
theorem prime_second (hz : 2 ≤ z) :
    2 * (∑ p ∈ z.primesLE, log p / (p : ℝ) * log p) ≤ (log z)^2 + 20 * log z := by
  have hl : 0 < log z := log_pos (by exact_mod_cast (show 1 < z from hz))
  let w : ℕ → ℝ := fun p => log p / (p : ℝ)
  let x : ℕ → ℝ := fun p => log p
  let f : ℝ → ℝ := fun u => ∑ p ∈ z.primesLE, if x p ≤ u then w p else 0
  have hx (p : ℕ) (hp : p ∈ z.primesLE) : 0 ≤ x p ∧ x p ≤ log z := by
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact ⟨log_nonneg (by exact_mod_cast hpr.one_le),
      log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hle)⟩
  have hb : ∀ u ∈ Set.Icc (0 : ℝ) (log z), u - 5 ≤ f u ∧ f u ≤ u + 5 := by
    intro u hu
    rw [← show F u = f u from layer_eq hu.2 hz]
    exact M59.F_bounds_five hu.1
  have hm := M61.weighted_integral_error hl.le (le_refl 1) hb
    (M60.layer_integrable z.primesLE w x (log z) 1)
  rw [M60.layer_integral _ _ _ hl (le_refl 1) hx] at hm
  have hend := (M59.F_bounds_five hl.le).2
  rw [F, exp_log (by exact_mod_cast (show 0 < z by omega)), Nat.floor_natCast] at hend
  simp only [w, x, pow_one, Nat.cast_one, mul_sub, sum_sub_distrib, ← sum_mul] at hm
  linarith only [(abs_le.mp hm).1, mul_le_mul_of_nonneg_right hend hl.le]

/-- The variance bound is uniform in N and has no level restriction. -/
theorem variance_le (N : ℕ) (hz : 2 ≤ z) :
    Var N z ≤ (log z)^2 + 20 * log z := by
  have sub : primes z ⊆ z.primesLE := fun _ hp =>
    Nat.mem_primesLE.mpr ⟨(mem_range.mp (mem_filter.mp hp).1).le, (mem_filter.mp hp).2⟩
  refine le_trans ?_ (prime_second hz)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · refine sum_le_sum fun p _ => ?_
    have ha : a N p ≤ 2 / (p : ℝ) :=
      div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg p)
    have h : a N p * (1 - a N p) ≤ 2 / (p : ℝ) := by
      linarith only [ha, sq_nonneg (a N p)]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)
  · intro p hp _
    have h := log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    positivity

theorem variance_bound (N : ℕ) (hz : 3 ≤ z) :
    (∑ p ∈ primes z, (log p)^2 * a N p * (1 - a N p)) ≤ (log z)^2 + 50 * log z := by
  refine (variance_le N (by omega : 2 ≤ z)).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num) (log_nonneg (by exact_mod_cast
    (show 1 ≤ z by omega)))


open Sift Selberg

private theorem prime (z : ℕ) : ∀ p ∈ primes z, p.Prime := fun _ h => (mem_filter.mp h).2

/-- Change from the normalized coordinates to the logarithm of the modulus. -/
theorem shifted_moment (hn : threshold ≤ N) (he : Even N) (hz : z ≤ Level.cap N) (r : ℝ) :
    (∑ u ∈ (primes z).powerset, g (a N) u * (log (modulus u) - K13.L N z + r)^2) =
      K13.A N z * (Var N z + r^2) := by
  have ht : 0 < T N := by linarith only [M62.T_gt hn]
  have h (p : ℕ) (hp : p ∈ primes z) : T N * t N p = log p := by
    rw [t, ite_eq_left ((mem_range.mp (mem_filter.mp hp).1).le.trans hz),
      mul_div_cancel₀ _ ht.ne']
  have hm : T N * mu N (primes z) = K13.L N z := by
    rw [mu, K13.L, mul_sum]
    exact sum_congr rfl fun p hp => by rw [← mul_assoc, h p hp]
  have hv : T N ^ 2 * V N (primes z) = Var N z := by
    rw [V, Var, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [v, ← mul_assoc, ← mul_assoc, ← mul_pow, h p hp]
  have e (u : Finset ℕ) (hu : u ∈ (primes z).powerset) :
      g (a N) u * (log (modulus u) - K13.L N z + r)^2 =
        T N ^ 2 * (g (a N) u * y N (primes z) u ^ 2) +
        2 * T N * r * (g (a N) u * y N (primes z) u ^ 1) + r^2 * g (a N) u := by
    have hy : T N * y N (primes z) u = log (modulus u) - K13.L N z := by
      rw [y, mul_sub, hm, K13.log_modulus hu, mul_sum]
      exact congrArg (· - K13.L N z) (sum_congr rfl fun p hp => h p (mem_powerset.mp hu hp))
    rw [← hy]
    ring
  obtain ⟨h₁, h₂, _⟩ := Centered.moments he (prime z)
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← M, ← M, h₁, h₂, K13.full_mass he, ← hv]
  change _ = M50.A N (primes z) * _
  unfold K13.A M50.A
  ring

/-- Cantelli's shifted square bounds the omitted mass for every nonnegative shift. -/
theorem cantelli (hn : threshold ≤ N) (he : Even N) (hz : z ≤ Level.cap N)
    (hd : 1 ≤ D) {d r : ℝ} (hd0 : 0 < d) (hr : 0 ≤ r)
    (hgap : K13.L N z + d ≤ log D) :
    (K13.A N z - G N z D) * (d+r)^2 ≤ K13.A N z * (Var N z + r^2) := by
  rw [← shifted_moment hn he hz, ← K13.full_mass he z, G, family, sum_filter,
    ← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun u hu => ?_
  have hg := M53.g_nonneg (prime z) he hu
  split
  · rw [sub_self, zero_mul]
    exact mul_nonneg hg (sq_nonneg _)
  · rename_i h
    have hl := log_le_log (by exact_mod_cast hd : (0 : ℝ) < D)
      (Nat.cast_le.mpr (le_of_not_ge h))
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hl, hgap]) _) hg


/-- A retained fraction q follows from the shifted-square test on the log N scale. -/
theorem retained (hn : threshold ≤ N) (he : Even N) {b d r q : ℝ}
    (hb : 0.01 ≤ b) (hb' : b ≤ 0.2) (hd : 0 < d) (hr : 0 ≤ r)
    (hgap : 2*b + d ≤ 0.488999)
    (hcost : (b + 0.000001)^2 + r^2 ≤ (1-q)*(d+r)^2) :
    K13.A N (Cut.z N b) * q ≤ G N (Cut.z N b) (M68.limit N) := by
  let z := Cut.z N b
  have hz : 3 ≤ z := R51.three_le_z hn hb
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have hN : 0 < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hu : log z ≤ b * log N + 1 := (R51.log_z hn hb).2
  have hcap : z ≤ Level.cap N := by
    apply Nat.le_floor
    apply (log_le_log_iff (zero_lt_one.trans_le hz1) (rpow_pos_of_pos hN _)).mp
    rw [log_rpow hN]
    linarith only [hu, ht, mul_le_mul_of_nonneg_right hb' hl.le]
  obtain ⟨hD, hD', _⟩ := M68.limit_bounds hn
  have hdist : K13.L N z + d * log N ≤ log (M68.limit N) := by
    linarith only [M68.first N (show 2 ≤ z by omega), hu, ht, hD',
      mul_le_mul_of_nonneg_right hgap hl.le]
  have hv : Var N z ≤ (b + 0.000001)^2 * (log N)^2 := by
    rw [← mul_pow]
    have h := pow_le_pow_left₀ (add_nonneg (log_nonneg hz1) (by norm_num : (0:ℝ) ≤ 10))
      (show log z + 10 ≤ (b + 0.000001) * log N by linarith only [ht, hu]) 2
    linarith only [h, variance_le N (show 2 ≤ z by omega)]
  have htest := cantelli hn he hcap (show 1 ≤ M68.limit N by omega)
    (mul_pos hd hl) (mul_nonneg hr hl.le) hdist
  have ha : 0 ≤ K13.A N z := (M53.A_pos (prime z) he).le
  have hc : Var N z + (r * log N)^2 ≤ (1-q) * (d * log N + r * log N)^2 := by
    rw [← add_mul, mul_pow, mul_pow]
    linarith only [hv, mul_le_mul_of_nonneg_right hcost (sq_nonneg (log N))]
  have h := htest.trans (mul_le_mul_of_nonneg_left hc ha)
  rw [← mul_assoc] at h
  have hp : 0 < (d * log N + r * log N)^2 := by positivity
  change K13.A N z * q ≤ G N z (M68.limit N)
  linarith only [le_of_mul_le_mul_right h hp]

/-- Convert a Cantelli certificate into a bound for the pooled sieve. -/
theorem upper (hn : threshold ≤ N) (he : Even N) {b d r q B : ℝ}
    (hb : 0.01 ≤ b) (hb' : b ≤ 0.2) (hd : 0 < d) (hr : 0 ≤ r) (hq : 0 < q)
    (hgap : 2*b + d ≤ 0.488999)
    (hcost : (b + 0.000001)^2 + r^2 ≤ (1-q)*(d+r)^2)
    (hc : 0.82^2 / (0.845*q*b^2) ≤ B) :
    ((K05.base N (Cut.z N b)).card : ℝ) ≤ (B + 2/10^100) * H N := by
  let z := Cut.z N b
  have hz : 3 ≤ z := R51.three_le_z hn hb
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have ha : 0 < K13.A N z := M53.A_pos (prime z) he
  have hD : 1 ≤ M68.limit N := le_trans (by decide) (M68.limit_bounds hn).1
  have hg := retained hn he hb hb' hd hr hgap hcost
  have h₀ := Q11.density_nonneg ((primes z).erase 2)
    (fun p h => prime z p (mem_of_mem_erase h))
  have h₁ := R52.density_bound_div hn hz hb (R51.log_z hn hb).1 M68.initial
  have h₂ := M68.product_lower hN he hz
  have h₃ := R53.scalar (by linarith only [hb] : 0 < b) hl ha hcn hq h₀ h₁ h₂ hg
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hcn.le) (G_pos he hD z).le)
  exact R54.base_upper hn he hD (R51.z_le hn hb hb') h₄ (M68.endpoint hn he z)

theorem survivors (hn : threshold ≤ N) (he : Even N) :
    ((V20.survivors N).card : ℝ) ≤ (113.1 + 2/10^100) * H N := by
  rw [R55.survivors_eq hn]
  apply upper hn he (b := ordinary) (d := 0.3149) (r := 0.02406) (q := 0.929)
  all_goals norm_num [ordinary]

theorem dead (hn : threshold ≤ N) (he : Even N) :
    ((Cut.dead N).card : ℝ) ≤ (59 + 2/10^100) * H N := by
  refine (Nat.cast_le.mpr (card_le_card (R56.dead_subset_base hn))).trans ?_
  apply upper hn he (b := 0.16) (d := 0.16899) (r := 0.1515) (q := 0.527)
  all_goals norm_num

end Article169.F13
