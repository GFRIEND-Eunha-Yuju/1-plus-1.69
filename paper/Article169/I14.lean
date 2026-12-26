import Article169.Separated
import Article169.G15
import Article169.G18

/-! Two-form Selberg bounds for the rank-four term with one low factor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
namespace Article169.I14
open Separated Finset Thin Real Quadratic Y15

variable {N r q s t D : ℕ}

/-- Reserve the last integer in the row for a possibly small shifted prime. -/
def top (N r q s : ℕ) := N / (r*q*s) - 1

def main (N r q s D : ℕ) :=
  ((top N r q s - s : ℕ) : ℝ) / Selberg.G N r D

private theorem data (hr : r ∈ G15.first N) (hq : q ∈ G15.second N r)
    (hs : s ∈ G15.third N r q) :
    r.Prime ∧ q.Prime ∧ s.Prime ∧ r < q ∧ q < s ∧ highStart N ≤ s ∧ r*q*s*s ≤ N := by
  obtain ⟨pr, _, hrl⟩ := F18.mem_late.mp (mem_filter.mp hr).1
  obtain ⟨mq, hqh, _⟩ := mem_filter.mp hq
  obtain ⟨ms, hqs, hle⟩ := mem_filter.mp hs
  refine ⟨pr, (mem_filter.mp mq).2, (mem_filter.mp ms).2, hrl.trans_le hqh, hqs,
    hqh.trans hqs.le, ?_⟩
  have h := (Nat.le_div_iff_mul_le pr.pos).mp hle
  rwa [mul_comm _ r, ← mul_assoc, ← mul_assoc] at h

theorem slope (hr : r ∈ G15.first N) (hq : q ∈ G15.second N r)
    (hs : s ∈ G15.third N r q) : ∀ a ∈ primes r, ¬ a ∣ r*q*s := by
  obtain ⟨pr,pq,ps,hrq,hqs,_⟩ := data hr hq hs
  intro a ha hd
  obtain ⟨hl,pa⟩ := mem_filter.mp ha
  have har := mem_range.mp hl
  rcases pa.dvd_mul.mp hd with h | h
  · rcases pa.dvd_mul.mp h with h | h
    · exact har.ne ((Nat.prime_dvd_prime_iff_eq pa pr).mp h)
    · exact (har.trans hrq).ne ((Nat.prime_dvd_prime_iff_eq pa pq).mp h)
  · exact ((har.trans hrq).trans hqs).ne ((Nat.prime_dvd_prime_iff_eq pa ps).mp h)

/-- Both forms avoid primes below r on the shortened interval. -/
theorem test_one (hr : r ∈ G15.first N) (hq : q ∈ G15.second N r)
    (hs : s ∈ G15.third N r q) (ht : t ∈ G15.shifted N r q s)
    (hu : t < N / (r*q*s)) (v : Plan r) :
    test N (r*q*s) t v.family v.weight = 1 := by
  obtain ⟨pr,pq,ps,hrq,hqs,_⟩ := data hr hq hs
  obtain ⟨mt,hst,_,hp⟩ := mem_filter.mp ht
  have hm := Nat.mul_pos (Nat.mul_pos pr.pos pq.pos) ps.pos
  have he := (Nat.le_div_iff_mul_le hm).mp (show t+1 ≤ N / (r*q*s) from hu)
  rw [mul_comm, Nat.mul_succ] at he
  have hl : r ≤ N-r*q*s*t := (Nat.le_mul_of_pos_right r pq.pos).trans
    ((Nat.le_mul_of_pos_right _ ps.pos).trans (by omega))
  rw [test, sum_eq_single_of_mem ∅ v.empty]
  · simp [hit, v.unit]
  intro u hmem hne
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨ha',pa⟩ := mem_filter.mp (v.allowed u hmem ha)
  have har := mem_range.mp ha'
  apply ite_eq_right
  intro hit'
  rcases hit' a ha with hd | hd
  · exact (((har.trans hrq).trans hqs).trans hst).ne
      ((Nat.prime_dvd_prime_iff_eq pa (mem_filter.mp mt).2).mp hd)
  · exact (har.trans_le hl).ne ((Nat.prime_dvd_prime_iff_eq pa hp).mp hd.dvd')

/-- A row of slope r*q*s costs one endpoint and one squared norm. -/
theorem row_selberg (he : Even N) (hd : 1 ≤ D) (hr : r ∈ G15.first N)
    (hq : q ∈ G15.second N r) (hs : s ∈ G15.third N r q) :
    ((G15.shifted N r q s).card : ℝ) ≤
      main N r q s D + (Selberg.norm N D r ^ 2 + 1) := by
  let u := (G15.shifted N r q s).filter fun t => t < N / (r*q*s)
  let v := Selberg.plan he hd r
  obtain ⟨pr,pq,ps,_⟩ := data hr hq hs
  have sub : G15.shifted N r q s ⊆ u ∪ {N / (r*q*s)} := by
    intro t ht
    by_cases h : t < N / (r*q*s)
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,h⟩)
    apply mem_union_right
    rw [mem_singleton]
    refine le_antisymm ((Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos pr.pos pq.pos) ps.pos)).mpr ?_)
      (not_lt.mp h)
    rw [mul_comm]
    exact (Nat.lt_of_sub_pos (mem_filter.mp ht).2.2.2.pos).le
  have hc : (G15.shifted N r q s).card ≤ u.card + 1 :=
    (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_singleton]))
  have hu : (u.card : ℝ) ≤ ∑ t ∈ Ioc s (top N r q s),
      test N (r*q*s) t v.family v.weight ^ 2 := by
    calc
      _ = ∑ t ∈ u, test N (r*q*s) t v.family v.weight ^ 2 := by
        symm
        rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun t ht => by
          rw [test_one hr hq hs (mem_filter.mp ht).1 (mem_filter.mp ht).2, one_pow])]
        simp
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro t ht
        obtain ⟨ht', hlt⟩ := mem_filter.mp ht
        exact mem_Ioc.mpr ⟨(mem_filter.mp ht').2.1, by unfold top; omega⟩
  rw [← add_assoc]
  refine le_trans (by exact_mod_cast hc :
    ((G15.shifted N r q s).card : ℝ) ≤ (u.card : ℝ) + 1) (add_le_add ?_ le_rfl)
  exact hu.trans (sub_le_iff_le_add'.mp (le_of_abs_le
    (G18.test_Ioc_error (r*q*s) he hd r s _ (slope hr hq hs))))

/-- The last two primes are both at least N^0.2945. -/
theorem product_le (hn : threshold ≤ N) (hr : r ∈ G15.first N)
    (hq : q ∈ G15.second N r) (hs : s ∈ G15.third N r q) :
    ((r*q*s : ℕ) : ℝ) ≤ (N : ℝ)^(0.7055 : ℝ) := by
  obtain ⟨_,_,_,_,_,hl,hu⟩ := data hr hq hs
  have hN : 0 < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have h : (N : ℝ)^(0.2945 : ℝ) ≤ s := Nat.ceil_le.mp hl
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hN (0.2945 : ℝ))
  rw [← rpow_add hN, show (0.7055 : ℝ) + 0.2945 = 1 by norm_num, rpow_one]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (by exact_mod_cast hu)

/-- Budget for the slope times the square of the level. -/
def budget (N : ℕ) := (N : ℝ)^(0.999999999999 : ℝ)

private theorem one_le_N (hn : threshold ≤ N) : (1 : ℝ) ≤ N := by
  exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)

private theorem absorb (hn : threshold ≤ N) :
    36 * budget N * (1 + log N)^2 * (1 + log N)^3 ≤ H N / 10^150 := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hN := zero_lt_one.trans_le (one_le_N hn)
  have h := log_le_sub_one_of_pos (show 0 < (1 + log N) / 10^16 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at h
  refine le_trans ?_ (Sector.tiny_bound hn)
  unfold budget Sector.tiny
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow hN, log_pow, log_pow,
    log_div hN.ne' (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hl, h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 36)]

private theorem error_le (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hm : 0 < r*q*s) (hu : ((r*q*s : ℕ) : ℝ) * (D : ℝ)^2 ≤ budget N) :
    Band.value N r * (Selberg.norm N D r ^ 2 + 1) ≤
      36 * budget N * (1 + log N)^2 * ((r:ℝ)⁻¹ * ((q:ℝ)⁻¹ * (s:ℝ)⁻¹)) := by
  have h1 := one_le_N hn
  have hL := log_nonneg h1
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hm' : (1:ℝ) ≤ ((r*q*s : ℕ) : ℝ) := by exact_mod_cast hm
  have hdN : (D : ℝ) ≤ N := by
    calc
      _ ≤ (D : ℝ)^2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hD
      _ ≤ budget N := (le_mul_of_one_le_left (sq_nonneg _) hm').trans hu
      _ ≤ _ := (rpow_le_rpow_of_exponent_le h1
        (by norm_num : (0.999999999999:ℝ) ≤ 1)).trans_eq (rpow_one _)
  have hnorm : Selberg.norm N D r ≤ (D:ℝ) * (1 + log N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hD) hdN)) (Nat.cast_nonneg D))
    refine le_trans ?_ (Y09.aggregate (D := D) (T := family r D)
      (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
    exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (Selberg.weight_le he hs)
  have hb : Band.value N r ≤ 18 := sub_le_self _ (V20.debit_bounds _).1
  calc
    _ ≤ 18 * (Selberg.norm N D r ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ 36 * ((D:ℝ) * (1 + log N))^2 := by
      have e := one_le_mul_of_one_le_of_one_le hD (le_add_of_nonneg_right hL)
      linarith only [one_le_pow₀ e (n := 2),
        pow_le_pow_left₀ (by unfold Selberg.norm; positivity) hnorm 2]
    _ ≤ 36 * budget N * (1 + log N)^2 / ((r*q*s : ℕ) : ℝ) := by
      apply (le_div_iff₀ (zero_lt_one.trans_le hm')).mpr
      convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
        (by norm_num : (0:ℝ) ≤ 36)) (sq_nonneg (1 + log N)) using 1
      ring
    _ = _ := by rw [div_eq_mul_inv, Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv, mul_assoc _ _ (s:ℝ)⁻¹]

private theorem harmonic {u : Finset ℕ} (h : ∀ p ∈ u, 0 < p ∧ p ≤ N) :
    (∑ p ∈ u, (p : ℝ)⁻¹) ≤ 1 + log N :=
  (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹) (t := Icc 1 N)
    (fun p hp => mem_Icc.mpr (h p hp)) (fun _ _ _ => by positivity)).trans (Y09.harmonic_bound N)

private theorem reciprocal (hn : threshold ≤ N) :
    (∑ r ∈ G15.first N, ∑ q ∈ G15.second N r, ∑ s ∈ G15.third N r q,
      (r:ℝ)⁻¹ * ((q:ℝ)⁻¹ * (s:ℝ)⁻¹)) ≤ (1 + log N)^3 := by
  have hL := log_nonneg (one_le_N hn)
  have aux {u : Finset ℕ} (hu : u ⊆ primes N) :
      (∑ p ∈ u, (p:ℝ)⁻¹) ≤ 1 + log N :=
    harmonic fun p hp => ⟨(mem_filter.mp (hu hp)).2.pos, (mem_range.mp (mem_filter.mp (hu hp)).1).le⟩
  have hfirst : (∑ r ∈ G15.first N, (r:ℝ)⁻¹) ≤ 1 + log N := by
    apply harmonic
    intro r hr
    obtain ⟨pr,_,hl⟩ := F18.mem_late.mp (mem_filter.mp hr).1
    have h := rpow_le_rpow_of_exponent_le (one_le_N hn) (by norm_num : (0.2945:ℝ) ≤ 1)
    rw [rpow_one] at h
    exact ⟨pr.pos, hl.le.trans (Nat.ceil_le.mpr h)⟩
  rw [pow_succ, sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hfirst (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_comm _ (r:ℝ)⁻¹]
  simp only [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (aux (u := G15.second N r) (filter_subset _ _)) (by positivity))
  rw [sum_mul]
  exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (aux (u := G15.third N r q) (filter_subset _ _)) (by positivity)

/-- The row budget pays for both the squared norm and the reserved endpoint. -/
theorem term_le_main (hn : threshold ≤ N) (he : Even N) (d : ℕ → ℕ → ℕ → ℕ)
    (hd : ∀ r ∈ G15.first N, ∀ q ∈ G15.second N r, ∀ s ∈ G15.third N r q,
      1 ≤ d r q s ∧ ((r*q*s : ℕ) : ℝ) * (d r q s : ℝ)^2 ≤ budget N) :
    term N 4 1 ≤ (∑ r ∈ G15.first N, ∑ q ∈ G15.second N r, ∑ s ∈ G15.third N r q,
      Band.value N r * main N r q s (d r q s)) + H N / 10^150 := by
  have hl := log_nonneg (one_le_N hn)
  have err := (mul_le_mul_of_nonneg_left (reciprocal hn)
    (show 0 ≤ 36 * budget N * (1 + log N)^2 by unfold budget; positivity)).trans (absorb hn)
  refine (G15.term_le N).trans (le_trans ?_ (add_le_add le_rfl err))
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun r hr => sum_le_sum fun q hq => sum_le_sum fun s hs => ?_
  obtain ⟨pr,pq,ps,_⟩ := data hr hq hs
  obtain ⟨hD,hb⟩ := hd r hr q hq s hs
  have hv : 0 ≤ Band.value N r := by
    unfold Band.value
    linarith only [(V20.debit_bounds (Tables.level N r)).2]
  refine (mul_le_mul_of_nonneg_left (row_selberg he hD hr hq hs) hv).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (error_le hn he hD (Nat.mul_pos (Nat.mul_pos pr.pos pq.pos) ps.pos) hb)

/-- Uniform levels up to half the minimum last-factor exponent, less a small margin. -/
theorem uniform (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ)^(0.1472499999995 : ℝ)) :
    term N 4 1 ≤ (∑ r ∈ G15.first N, ∑ q ∈ G15.second N r, ∑ s ∈ G15.third N r q,
      Band.value N r * main N r q s D) + H N / 10^150 := by
  refine term_le_main hn he (fun _ _ _ => D) fun r hr q hq s hs => ⟨hd, ?_⟩
  refine (mul_le_mul (product_le hn hr hq hs) (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
    (sq_nonneg _) (by positivity)).trans_eq ?_
  have hp := zero_lt_one.trans_le (one_le_N hn)
  rw [sq, ← rpow_add hp, ← rpow_add hp, budget]
  norm_num

theorem fixed_level (hn : threshold ≤ N) (he : Even N) :
    term N 4 1 ≤ (∑ r ∈ G15.first N, ∑ q ∈ G15.second N r, ∑ s ∈ G15.third N r q,
      Band.value N r * main N r q s ⌊(N : ℝ)^(0.1472499999995 : ℝ)⌋₊) + H N / 10^150 :=
  uniform hn he (Nat.floor_pos.mpr (one_le_rpow (one_le_N hn) (by norm_num)))
    (Nat.floor_le (by positivity))

/-- The largest integral level allowed by the row budget. -/
def rowLevel (N r q s : ℕ) := Nat.sqrt (⌊budget N⌋₊ / (r*q*s))

theorem adaptive_level (hn : threshold ≤ N) (he : Even N) :
    term N 4 1 ≤ (∑ r ∈ G15.first N, ∑ q ∈ G15.second N r, ∑ s ∈ G15.third N r q,
      Band.value N r * main N r q s (rowLevel N r q s)) + H N / 10^150 := by
  refine term_le_main hn he (rowLevel N) fun r hr q hq s hs => ?_
  obtain ⟨pr,pq,ps,_⟩ := data hr hq hs
  have hm := Nat.mul_pos (Nat.mul_pos pr.pos pq.pos) ps.pos
  constructor
  · apply Nat.le_sqrt.mpr
    rw [one_mul, Nat.le_div_iff_mul_le hm, one_mul]
    exact Nat.le_floor ((product_le hn hr hq hs).trans
      (rpow_le_rpow_of_exponent_le (one_le_N hn) (by norm_num : (0.7055:ℝ) ≤ 0.999999999999)))
  · have hx : r*q*s * (rowLevel N r q s)^2 ≤ ⌊budget N⌋₊ := by
      rw [mul_comm, sq]
      exact (Nat.le_div_iff_mul_le hm).mp (Nat.sqrt_le _)
    exact (show ((r*q*s : ℕ) : ℝ) * (rowLevel N r q s : ℝ)^2 ≤ (⌊budget N⌋₊ : ℝ) by
      exact_mod_cast hx).trans (Nat.floor_le (by unfold budget; positivity))

end Article169.I14
