import Article169.Separated
import Article169.G14
import Article169.G18

/-! The unmarked rank-three term on ordered prime pairs. Removing one last
endpoint per pair allows the same two-form interval estimate on every row. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Classical
namespace Article169.I13
open Separated Finset Real Thin G14 Quadratic Y15

variable {N r q s D : ℕ}

private theorem first_prime (hr : r ∈ outer N) : r.Prime :=
  (mem_filter.mp (mem_filter.mp hr).1).2

private theorem second_prime (hq : q ∈ middle N r) : q.Prime :=
  (mem_filter.mp (mem_filter.mp hq).1).2

/-- A prime strictly below the first factor divides neither factor of the slope. -/
theorem slope (hr : r ∈ outer N) (hq : q ∈ middle N r) :
    ∀ p ∈ primes r, ¬ p ∣ r*q := by
  intro p hp hd
  obtain ⟨hl, hpr⟩ := mem_filter.mp hp
  have hlt := mem_range.mp hl
  rcases hpr.dvd_mul.mp hd with h | h
  · exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hpr (first_prime hr)).mp h)
  · exact (hlt.trans (mem_filter.mp hq).2.1).ne
      ((Nat.prime_dvd_prime_iff_eq hpr (second_prime hq)).mp h)

/-- Only the final quotient can leave a shifted prime smaller than r*q. -/
theorem interior (hr : r ∈ outer N) (hq : q ∈ middle N r)
    (hs : s ∈ (F18.shifted N r q).erase (N/(r*q))) (v : Plan r) :
    s ∈ Ioc q (G18.topS N r q (highStart N)) ∧ test N (r*q) s v.family v.weight = 1 := by
  obtain ⟨hne, hm⟩ := mem_erase.mp hs
  obtain ⟨hsp, hqs, hlt, hp⟩ := mem_filter.mp hm
  have ha := Nat.mul_pos (first_prime hr).pos (second_prime hq).pos
  have hle : s < N/(r*q) := lt_of_le_of_ne
    ((Nat.le_div_iff_mul_le ha).mpr ((mul_comm s _).le.trans hlt.le)) hne
  have hl := (Nat.le_div_iff_mul_le ha).mp (Nat.succ_le_of_lt hle)
  rw [Nat.succ_mul, mul_comm s] at hl
  have hrq : r ≤ r*q := Nat.le_mul_of_pos_right _ (second_prime hq).pos
  have hb : highStart N ≤ r*q := (mem_filter.mp hr).2.1.trans hrq
  refine ⟨mem_Ioc.mpr ⟨hqs, (Nat.le_div_iff_mul_le ha).mpr ?_⟩, ?_⟩
  · rw [mul_comm]; omega
  rw [test, sum_eq_single_of_mem ∅ v.empty]
  · simp [hit, v.unit]
  intro t ht hne'
  obtain ⟨p, h⟩ := nonempty_iff_ne_empty.mpr hne'
  obtain ⟨hlp, hpp⟩ := mem_filter.mp (v.allowed t ht h)
  have hpr := mem_range.mp hlp
  apply ite_eq_right
  intro hx
  rcases hx p h with hd | he
  · exact (hpr.trans ((mem_filter.mp hq).2.1.trans hqs)).ne
      ((Nat.prime_dvd_prime_iff_eq hpp (mem_filter.mp hsp).2).mp hd)
  · have heq := (Nat.prime_dvd_prime_iff_eq hpp hp).mp ((Q10.dvd_sub_iff_modEq hlt.le).mpr he)
    omega

/-- One endpoint and the squared norm cover the whole row error. -/
theorem row_selberg (he : Even N) (hd : 1 ≤ D) (hr : r ∈ outer N) (hq : q ∈ middle N r) :
    ((F18.shifted N r q).card : ℝ) ≤ G18.main N r q D + Selberg.norm N D r ^ 2 + 1 := by
  let U := F18.shifted N r q
  let E := U.erase (N/(r*q))
  let v := Selberg.plan he hd r
  let f (s : ℕ) := test N (r*q) s v.family v.weight ^ 2
  have hc : U.card ≤ E.card + 1 := by
    unfold E
    rw [card_erase_eq_ite]
    split <;> omega
  have hsum : (E.card : ℝ) = ∑ s ∈ E, f s := by
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun s hs => by
      unfold f
      rw [(interior hr hq hs v).2, one_pow])]
    simp
  have hi : E ⊆ Ioc q (G18.topS N r q (highStart N)) := fun _ hs => (interior hr hq hs v).1
  refine (show (U.card : ℝ) ≤ E.card + (1 : ℝ) by exact_mod_cast hc).trans ?_
  rw [hsum]
  refine add_le_add (le_trans (sum_le_sum_of_subset_of_nonneg hi
    (fun _ _ _ => sq_nonneg _)) ?_) le_rfl
  exact sub_le_iff_le_add'.mp (le_of_abs_le
    (G18.test_Ioc_error (r*q) he hd r q _ (slope hr hq)))

/-- The ordered pair is determined by its product, whose cube is at most N squared. -/
theorem row_count (hN : 0 < N) :
    (((outer N).sigma (middle N)).card : ℝ) ≤ (N : ℝ) ^ (2/3 : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hc : ((outer N).sigma (middle N)).card ≤
      (Icc 1 ⌊(N : ℝ) ^ (2/3 : ℝ)⌋₊).card := by
    apply card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ => x.1 * x.2)
    · rintro ⟨r,q⟩ hx
      obtain ⟨hr,hq⟩ := mem_sigma.mp hx
      have hpr := first_prime hr
      have hpq := second_prime hq
      obtain ⟨_,hrq,hu⟩ := mem_filter.mp hq
      refine mem_Icc.mpr ⟨Nat.mul_pos hpr.pos hpq.pos, Nat.le_floor ?_⟩
      have h₁ : (0 : ℝ) < r := by exact_mod_cast hpr.pos
      have h₂ : (0 : ℝ) < q := by exact_mod_cast hpq.pos
      have h₃ := log_le_log h₁ (show (r : ℝ) ≤ q by exact_mod_cast hrq.le)
      have h₄ := log_le_log (by positivity : 0 < (r : ℝ)*q*q)
        (show (r : ℝ)*q*q ≤ N by exact_mod_cast hu.le)
      rw [log_mul (by positivity) h₂.ne', log_mul h₁.ne' h₂.ne'] at h₄
      rw [Nat.cast_mul, ← log_le_log_iff (by positivity) (rpow_pos_of_pos hn _),
        log_mul h₁.ne' h₂.ne', log_rpow hn]
      linarith only [h₃,h₄]
    · rintro ⟨r,q⟩ hx ⟨a,b⟩ hy e
      change r*q = a*b at e
      obtain ⟨hr,hq⟩ := mem_sigma.mp hx
      obtain ⟨ha,hb⟩ := mem_sigma.mp hy
      have hpr := first_prime hr
      have hpa := first_prime ha
      have hd : r ∣ a*b := e ▸ dvd_mul_right r q
      rcases hpr.dvd_mul.mp hd with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hpr hpa).mp h
        obtain rfl := Nat.eq_of_mul_eq_mul_left hpr.pos e
        rfl
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hpr (second_prime hb)).mp h
        rw [mul_comm a] at e
        have heq := Nat.eq_of_mul_eq_mul_left hpr.pos e
        have h₁ := (mem_filter.mp hq).2.1
        have h₂ := (mem_filter.mp hb).2.1
        exact False.elim ((h₂.trans h₁).ne heq.symm)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))


/-- The product count permits a level within a logarithmic factor of N^(1/6). -/
def cutoff (N : ℕ) : ℝ := (N : ℝ) ^ (1/6 : ℝ) / (1 + log N)^3

private def envelope (N : ℕ) := cutoff N * (1 + log N)

theorem power_le_cutoff (hn : threshold ≤ N) :
    (N : ℝ) ^ (0.16666 : ℝ) ≤ cutoff N := by
  have hl := K15.huge hn
  have hp : 0 < log N := by linarith only [hl]
  have hN : 0 < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hs : 10^8 ≤ √(1 + log N) := le_sqrt_of_sq_le (by linarith only [hl])
  have h := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (1 + log N))
  rw [mul_self_sqrt (by positivity)] at h
  have he := log_le_sub_one_of_pos (sqrt_pos.mpr (show 0 < 1 + log N by positivity))
  rw [log_sqrt (by positivity)] at he
  unfold cutoff
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow hN, log_div (by positivity) (by positivity), log_rpow hN, log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h, he, hp]

theorem cutoff_pos (hn : threshold ≤ N) : 1 ≤ cutoff N := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  exact (one_le_rpow hN (by norm_num : (0 : ℝ) ≤ 0.16666)).trans (power_le_cutoff hn)

private theorem norm_le (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hu : (D : ℝ) ≤ cutoff N) (r : ℕ) : Selberg.norm N D r ≤ envelope N := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have hp : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hl : cutoff N ≤ N :=
    (div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (log_nonneg hN)))).trans
      ((rpow_le_rpow_of_exponent_le hN (by norm_num : (1/6 : ℝ) ≤ 1)).trans_eq (rpow_one _))
  refine le_trans ?_ (mul_le_mul hu (add_le_add le_rfl
    (log_le_log (zero_lt_one.trans_le hp) (hu.trans hl)))
    (add_nonneg zero_le_one (log_nonneg hp)) (zero_le_one.trans (cutoff_pos hn)))
  refine le_trans ?_ (Y09.aggregate (D := D) (T := family r D)
    (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
  exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (Selberg.weight_le he hs)

private theorem absorb (hn : threshold ≤ N) :
    (N : ℝ)^(2/3 : ℝ) * (36 * envelope N ^ 2) ≤ H N / 10^100 := by
  have hl := K15.huge hn
  have hp : 0 < log N := by linarith only [hl]
  have hN : 0 < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have he : (N : ℝ)^(2/3 : ℝ) * ((N : ℝ)^(1/6 : ℝ))^2 = N := by
    rw [sq, ← rpow_add hN, ← rpow_add hN, show (2/3 : ℝ) + (1/6 + 1/6) = 1 by norm_num,
      rpow_one]
  have hh : (36 : ℝ) * 10^100 ≤ 65/100 * (1 + log N)^2 := by
    nlinarith only [hl, sq_nonneg (log N)]
  have hc : 36 * 10^100 * (log N)^2 ≤ (65:ℝ)/100 * (1 + log N)^4 := by
    refine (mul_le_mul hh (pow_le_pow_left₀ hp.le (le_add_of_nonneg_left zero_le_one) 2)
      (sq_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [H, div_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Sector.cn N).le hN.le)
  have hk := mul_le_mul_of_nonneg_right hc hN.le
  unfold envelope cutoff
  field_simp
  linarith only [hk, congrArg (fun x : ℝ => 36 * 10^100 * (log N)^2 * x) he]


/-- Independent levels for the ordered pairs, including the last quotient error. -/
theorem term_le_selberg (he : Even N) (d : ℕ → ℕ → ℕ)
    (hd : ∀ r ∈ outer N, ∀ q ∈ middle N r, 1 ≤ d r q) :
    term N 3 0 ≤ ∑ r ∈ outer N, ∑ q ∈ middle N r,
      18 * (G18.main N r q (d r q) + Selberg.norm N (d r q) r ^ 2 + 1) := by
  refine (G14.term_le N).trans (sum_le_sum fun r hr => sum_le_sum fun q hq => ?_)
  exact mul_le_mul_of_nonneg_left (row_selberg he (hd r hr q hq) hr hq) (by norm_num)

/-- The endpoint and all quadratic errors share a single allowance. -/
theorem term_le_main (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hu : (D : ℝ) ≤ cutoff N) :
    term N 3 0 ≤ (∑ r ∈ outer N, ∑ q ∈ middle N r, 18 * G18.main N r q D) +
      H N / 10^100 := by
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy : 1 ≤ envelope N := one_le_mul_of_one_le_of_one_le (cutoff_pos hn)
    (le_add_of_nonneg_right (log_nonneg h1))
  have hc : (∑ _x ∈ (outer N).sigma (middle N), 36 * envelope N ^ 2) ≤ H N / 10^100 := by
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (row_count hN) (by positivity)).trans (absorb hn)
  rw [sum_sigma] at hc
  refine (term_le_selberg he (fun _ _ => D) (fun _ _ _ _ => hd)).trans ?_
  refine le_trans ?_ (add_le_add le_rfl hc)
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  have h := pow_le_pow_left₀ (by unfold Selberg.norm; positivity) (norm_le hn he hd hu r) 2
  linarith only [h, one_le_pow₀ hy (n := 2)]

/-- Explicit uniform level at the two-thirds row count. -/
theorem fixed_level (hn : threshold ≤ N) (he : Even N) :
    term N 3 0 ≤ (∑ r ∈ outer N, ∑ q ∈ middle N r,
      18 * G18.main N r q ⌊(N : ℝ)^(1/6 : ℝ) / (1 + log N)^3⌋₊) + H N / 10^100 :=
  term_le_main hn he (Nat.floor_pos.mpr (cutoff_pos hn))
    (Nat.floor_le (zero_le_one.trans (cutoff_pos hn)))

/-- A pure power alternative for estimates parameterized by an exponent. -/
theorem power_level (hn : threshold ≤ N) (he : Even N) :
    term N 3 0 ≤ (∑ r ∈ outer N, ∑ q ∈ middle N r,
      18 * G18.main N r q ⌊(N : ℝ)^(0.16666 : ℝ)⌋₊) + H N / 10^100 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  exact term_le_main hn he (Nat.floor_pos.mpr (one_le_rpow hN (by norm_num)))
    ((Nat.floor_le (by positivity)).trans (power_le_cutoff hn))

end Article169.I13
