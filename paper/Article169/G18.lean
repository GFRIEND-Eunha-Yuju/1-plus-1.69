import Article169.Band
import Article169.F18

/-! Ordered rank-three rows with a two-form Selberg bound at slope r*q. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.G18
open Finset Thin F18 Quadratic Y15
variable {N r q s b D : ℕ}

/-- Upper endpoint for the last prime when the shifted prime is at least b. -/
def topS (N r q b : ℕ) := (N-b)/(r*q)

/-- The first possible last prime is at least q+1. -/
def rows (N r b : ℕ) := (middle N r).filter fun q => q < topS N r q b

def row (N r q b : ℕ) := (cleanRow N r q).filter fun s => b ≤ N-r*q*s

theorem bounds (hr : r ∈ latePrimes N) (hq : q ∈ middle N r) (hs : s ∈ row N r q b) :
    highStart N ≤ q ∧ q * (q+1) ≤ (N-b)/r ∧ s ∈ Ioc q (topS N r q b) := by
  obtain ⟨hs', hb⟩ := mem_filter.mp hs
  obtain ⟨_, hqs, hlt, _⟩ := mem_filter.mp (mem_filter.mp hs').1
  obtain ⟨hp, hh, _⟩ := mem_filter.mp hq
  have hpr := (mem_late.mp hr).1.pos
  have ha := Nat.mul_pos hpr (mem_filter.mp hp).2.pos
  have hle : r*q*s ≤ N-b := by omega
  refine ⟨hh, (Nat.le_div_iff_mul_le hpr).mpr ?_, mem_Ioc.mpr
    ⟨hqs, (Nat.le_div_iff_mul_le ha).mpr ((mul_comm s _).le.trans hle)⟩⟩
  rw [mul_comm _ r, ← mul_assoc]
  exact (Nat.mul_le_mul_left _ hqs).trans hle

private theorem nonneg (N r : ℕ) : 0 ≤ Band.value N r := by
  unfold Band.value
  linarith only [(V20.debit_bounds (Tables.level N r)).2]

def costAt (N b : ℕ) := ∑ r ∈ latePrimes N, ∑ q ∈ rows N r b,
  Band.value N r * ((row N r q b).card : ℝ)

private theorem expand (N b : ℕ) :
    costAt N b = ∑ x ∈ (triples N).filter (fun x => b ≤ shift N x), Band.value N x.1 := by
  rw [costAt, sum_filter, triples, sum_sigma]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_sigma, rows, sum_filter]
  refine sum_congr rfl fun q hq => ?_
  change (if q < topS N r q b then _ else _) =
    ∑ s ∈ cleanRow N r q, if b ≤ N-r*q*s then Band.value N r else 0
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  change _ = ((row N r q b).card : ℝ) * Band.value N r
  split
  · rfl
  · rename_i h
    have hem : row N r q b = ∅ := eq_empty_of_forall_notMem fun s hs =>
      h (let u := mem_Ioc.mp (bounds hr hq hs).2.2; u.1.trans_le u.2)
    simp [hem]

/-- The exact initial bounds use p at least two, with integral endpoints. -/
theorem term_eq (N : ℕ) : term N 3 1 = costAt N 2 := by
  rw [expand, filter_true_of_mem, F18.term_eq]
  · simp only [triples, sum_sigma]
    simp only [sum_const, nsmul_eq_mul, mul_comm, price, Band.value]
  · rintro ⟨r,q,s⟩ h
    exact (mem_filter.mp (mem_filter.mp (mem_sigma.mp (mem_sigma.mp h).2).2).1).2.2.2.two_le

/-- A small shifted prime is charged once across the entire family of rows. -/
theorem split (N : ℕ) (b : ℕ) :
    term N 3 1 ≤ 14.8301887 * ((primes b).card : ℝ) + costAt N b := by
  let u := (triples N).filter fun x => ¬ b ≤ shift N x
  have hc : u.card ≤ (primes b).card := by
    apply card_le_card_of_injOn (shift N)
    · rintro ⟨r,q,s⟩ h
      obtain ⟨ht,hl⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (not_le.mp hl),
        (mem_filter.mp (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ht).2).2).1).2.2.2⟩
    · intro x hx y hy h
      exact (shift_bij N).injOn (mem_filter.mp hx).1 (mem_filter.mp hy).1 h
  have ht : term N 3 1 = ∑ x ∈ triples N, Band.value N x.1 := by
    rw [F18.term_eq]
    simp only [triples, sum_sigma]
    simp only [sum_const, nsmul_eq_mul, mul_comm, price, Band.value]
  rw [ht, ← sum_filter_add_sum_filter_not (triples N) (fun x => b ≤ shift N x), expand, add_comm]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ _x ∈ u, (14.8301887:ℝ) := by
      refine sum_le_sum ?_
      rintro ⟨r,q,s⟩ h
      have ht := (mem_filter.mp h).1
      obtain ⟨hp,hf⟩ := recover ht
      have hw := weight hp (r := r)
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [hf]))
        (mem_late.mp (mem_sigma.mp ht).1).2.2
      exact hw.1.symm.trans_le hw.2.2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num)

/-- Neither prime form has a divisor below r after the global small-prime split. -/
theorem test_one (hr : r ∈ latePrimes N) (hq : q ∈ middle N r)
    (hs : s ∈ row N r q (highStart N)) (v : Plan r) :
    test N (r*q) s v.family v.weight = 1 := by
  obtain ⟨hs', hb⟩ := mem_filter.mp hs
  obtain ⟨hsp,hqs,hlt,hp⟩ := mem_filter.mp (mem_filter.mp hs').1
  have hrr := (mem_late.mp hr).2.2
  have hrq := hrr.trans_le (mem_filter.mp hq).2.1
  rw [test, sum_eq_single_of_mem ∅ v.empty]
  · simp [hit, v.unit]
  intro t ht hne
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨ha',hap⟩ := mem_filter.mp (v.allowed t ht ha)
  have har := mem_range.mp ha'
  apply ite_eq_right
  intro h
  rcases h a ha with hd | he
  · exact (har.trans (hrq.trans hqs)).ne
      ((Nat.prime_dvd_prime_iff_eq hap (mem_filter.mp hsp).2).mp hd)
  · exact ((har.trans hrr).trans_le hb).ne
      ((Nat.prime_dvd_prime_iff_eq hap hp).mp ((Q10.dvd_sub_iff_modEq hlt.le).mpr he))

def squares (N r q : ℕ) (v : Plan r) :=
  ∑ s ∈ Ioc q (topS N r q (highStart N)), test N (r*q) s v.family v.weight ^ 2

theorem row_test (hr : r ∈ latePrimes N) (hq : q ∈ middle N r) (v : Plan r) :
    ((row N r q (highStart N)).card : ℝ) ≤ squares N r q v := by
  calc
    _ = ∑ s ∈ row N r q (highStart N), test N (r*q) s v.family v.weight ^ 2 := by
      symm
      rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun _ h => by rw [test_one hr hq h, one_pow])]
      simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ h => (bounds hr hq h).2.2)
      (fun _ _ _ => sq_nonneg _)

def smallCost (N : ℕ) := 14.8301887 * ((primes (highStart N)).card : ℝ)

/-- A separate quadratic plan may be chosen for every pair of leading primes. -/
theorem term_le_tests (N : ℕ) (v : ∀ r : ℕ, ℕ → Plan r) :
    term N 3 1 ≤ smallCost N + ∑ r ∈ latePrimes N, ∑ q ∈ rows N r (highStart N),
      Band.value N r * squares N r q (v r q) := by
  refine (split N _).trans (add_le_add le_rfl (sum_le_sum fun r hr => sum_le_sum fun q hq => ?_))
  exact mul_le_mul_of_nonneg_left (row_test hr (mem_filter.mp hq).1 _) (nonneg N r)


/- Extend the interval calculation in K06 to slopes prime to the support. -/
private theorem gram (N m : ℕ) (I : Finset ℕ) (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ) :
    (∑ p ∈ I, test N m p T f ^ 2) =
      ∑ s ∈ T, ∑ t ∈ T, f s * f t * ((I.filter fun p => hit N m p (s ∪ t)).card : ℝ) := by
  simp only [test, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_boole, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have e : hit N m p (s ∪ t) ↔ hit N m p s ∧ hit N m p t := by
    simp only [hit, mem_union, or_imp, forall_and]
  by_cases hs : hit N m p s <;> by_cases ht : hit N m p t <;> simp [e, hs, ht]

private theorem hit_error (N m l b : ℕ) {u : Finset ℕ} (hp : ∀ p ∈ u, Nat.Prime p)
    (h1 : ∀ p ∈ u, ¬ p ∣ m) :
    |(((Ioc l b).filter fun p => hit N m p u).card : ℝ) -
      ((b - l : ℕ) : ℝ) * X05.density N u| ≤ (2 : ℝ) ^ u.card := by
  have hd : 0 < Sift.modulus u := prod_pos fun p h => (hp p h).pos
  have h := V05.hit_Ioc_error N m (t := u) hd
    (fun _ h => dvd_prod_of_mem (fun p => p) h) l b
  have cast : ((∏ p ∈ u, if p ∣ N then 1 else 2 : ℕ) : ℝ) =
      ∏ p ∈ u, if p ∣ N then (1 : ℝ) else 2 := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p _ => by split <;> norm_num
  rw [V06.card_hit N hp h1, cast, Sift.modulus, Nat.cast_prod, mul_div_assoc] at h
  rw [X05.density, prod_div_distrib]
  refine h.trans ?_
  rw [← prod_const]
  apply prod_le_prod₀ <;> intro p _ <;> split <;> norm_num

/-- The endpoint cost on any interval is bounded by the squared weighted norm. -/
theorem test_Ioc_error (m : ℕ) (he : Even N) (hD : 1 ≤ D) (z l b : ℕ)
    (hm : ∀ p ∈ primes z, ¬ p ∣ m) :
    |(∑ p ∈ Ioc l b, test N m p (family z D) (Selberg.weight N z D) ^ 2) -
      ((b - l : ℕ) : ℝ) / Selberg.G N z D| ≤ Selberg.norm N D z ^ 2 := by
  rw [gram, ← mul_one_div, ← K06.exact_density he hD z, Selberg.norm, sq, sum_mul_sum]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
  have hu : s ∪ t ⊆ primes z := union_subset (allowed hs) (allowed ht)
  have h := hit_error N m l b (u := s ∪ t) (fun _ hp => (mem_filter.mp (hu hp)).2)
    (fun p hp => hm p (hu hp))
  have hpow : (2 : ℝ) ^ (s ∪ t).card ≤ 2 ^ s.card * 2 ^ t.card := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (card_union_le s t)
  rw [mul_left_comm _ (Selberg.weight N z D s * Selberg.weight N z D t),
    ← mul_sub, abs_mul, abs_mul, mul_mul_mul_comm (|Selberg.weight N z D s|) (2 ^ s.card)]
  exact mul_le_mul_of_nonneg_left (h.trans hpow) (by positivity)


/-- No sieving prime below r divides the composite slope r*q. -/
theorem slope (hr : r ∈ latePrimes N) (hq : q ∈ middle N r) :
    ∀ a ∈ primes r, ¬ a ∣ r*q := by
  intro a ha hd
  obtain ⟨ha',hap⟩ := mem_filter.mp ha
  have har := mem_range.mp ha'
  have hrq := (mem_late.mp hr).2.2.trans_le (mem_filter.mp hq).2.1
  rcases hap.dvd_mul.mp hd with hd | hd
  · exact har.ne ((Nat.prime_dvd_prime_iff_eq hap (mem_late.mp hr).1).mp hd)
  · exact (har.trans hrq).ne
      ((Nat.prime_dvd_prime_iff_eq hap (mem_filter.mp (mem_filter.mp hq).1).2).mp hd)

def main (N r q D : ℕ) :=
  ((topS N r q (highStart N) - q : ℕ) : ℝ) / Selberg.G N r D

theorem row_selberg (he : Even N) (hd : 1 ≤ D) (hr : r ∈ latePrimes N)
    (hq : q ∈ middle N r) :
    ((row N r q (highStart N)).card : ℝ) ≤ main N r q D + Selberg.norm N D r ^ 2 :=
  (row_test hr hq (Selberg.plan he hd r)).trans
    (sub_le_iff_le_add'.mp (le_of_abs_le
      (test_Ioc_error (r*q) he hd r q _ (slope hr hq))))

/-- The modulus limit may vary with both leading primes. -/
theorem term_le_selberg (he : Even N) (d : ℕ → ℕ → ℕ)
    (hd : ∀ r ∈ latePrimes N, ∀ q ∈ rows N r (highStart N), 1 ≤ d r q) :
    term N 3 1 ≤ smallCost N + ∑ r ∈ latePrimes N, ∑ q ∈ rows N r (highStart N),
      Band.value N r * (main N r q (d r q) + Selberg.norm N (d r q) r ^ 2) := by
  refine (split N _).trans (add_le_add le_rfl (sum_le_sum fun r hr => sum_le_sum fun q hq => ?_))
  exact mul_le_mul_of_nonneg_left
    (row_selberg he (hd r hr q hq) hr (mem_filter.mp hq).1) (nonneg N r)

/-- Ordered leading pairs give distinct products of size at most N^0.7055. -/
theorem row_count (hN : 0 < N) :
    (((latePrimes N).sigma fun r => rows N r (highStart N)).card : ℝ) ≤
      (N:ℝ)^(0.7055:ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let pairs := (latePrimes N).sigma fun r => rows N r (highStart N)
  have hc : pairs.card ≤ (Icc 1 ⌊(N:ℝ)^(0.7055:ℝ)⌋₊).card := by
    apply card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ => x.1 * x.2)
    · rintro ⟨r,q⟩ h
      obtain ⟨hr,hq⟩ := mem_sigma.mp h
      obtain ⟨hp,hh,hu⟩ := mem_filter.mp (mem_filter.mp hq).1
      refine mem_Icc.mpr ⟨Nat.mul_pos (mem_late.mp hr).1.pos (mem_filter.mp hp).2.pos,
        Nat.le_floor ?_⟩
      have hl : (N:ℝ)^(0.2945:ℝ) ≤ q := Nat.ceil_le.mp hh
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn (0.2945:ℝ))
      rw [← Real.rpow_add hn, show (0.7055:ℝ) + 0.2945 = 1 by norm_num, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans (by exact_mod_cast hu.le)
    · rintro ⟨r,q⟩ hx ⟨a,b⟩ hy e
      change r*q = a*b at e
      obtain ⟨hr,hq⟩ := mem_sigma.mp hx
      obtain ⟨ha,hb⟩ := mem_sigma.mp hy
      have hp : r.Prime := (mem_late.mp hr).1
      have hap : a.Prime := (mem_late.mp ha).1
      obtain ⟨hbp, hb', _⟩ := mem_filter.mp (mem_filter.mp hb).1
      have hrb : r < b := (mem_late.mp hr).2.2.trans_le hb'
      have hd : r ∣ a*b := e ▸ dvd_mul_right r q
      rcases hp.dvd_mul.mp hd with hd | hd
      · have h : r = a := (Nat.prime_dvd_prime_iff_eq hp hap).mp hd
        subst a
        have := Nat.eq_of_mul_eq_mul_left hp.pos e
        subst b
        rfl
      · exact (hrb.ne ((Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hbp).2).mp hd)).elim
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

private def envelope (N : ℕ) := (N:ℝ)^(0.147:ℝ) * (1 + Real.log N)

private theorem absorb (hn : threshold ≤ N) :
    50 * (N:ℝ)^(0.7055:ℝ) * envelope N ^ 2 ≤ H N / 10^100 := by
  have hl := Sector.at_tower hn
  have hp : 0 < Real.log N := by linarith only [hl]
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  rw [H, div_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Sector.cn N).le hN.le)
  unfold envelope
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hN, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hN, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by norm_num) hN.ne']
  norm_num only [Nat.cast_ofNat]
  have h₀ := Real.log_le_sub_one_of_pos (show 0 < ((65:ℝ)/100)⁻¹ by norm_num)
  rw [Real.log_inv] at h₀
  linarith only [hl, h₀, Sector.log_cut hl,
    Real.log_le_log hp (show Real.log N ≤ 1 + Real.log N by linarith),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 50)]

private theorem norm_le (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hu : (D:ℝ) ≤ (N:ℝ)^(0.147:ℝ)) (r : ℕ) :
    Selberg.norm N D r ≤ envelope N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have hp : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hl := Real.log_le_log (zero_lt_one.trans_le hp)
    (hu.trans ((Real.rpow_le_rpow_of_exponent_le hN
      (by norm_num : (0.147:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
  refine le_trans ?_ (mul_le_mul hu (add_le_add le_rfl hl)
    (add_nonneg zero_le_one (Real.log_nonneg hp)) (by positivity))
  refine le_trans ?_ (Y09.aggregate (D := D) (T := family r D)
    (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
  exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (Selberg.weight_le he hs)

/-- Both the global small-prime loss and all row errors fit one allowance. -/
theorem term_le_main (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hu : (D:ℝ) ≤ (N:ℝ)^(0.147:ℝ)) :
    term N 3 1 ≤ (∑ r ∈ latePrimes N, ∑ q ∈ rows N r (highStart N),
      Band.value N r * main N r q D) + H N / 10^100 := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have ht := term_le_selberg he (fun _ _ => D) (fun _ _ _ _ => hd)
  simp only [mul_add, sum_add_distrib] at ht
  have herr : (∑ r ∈ latePrimes N, ∑ _q ∈ rows N r (highStart N),
      Band.value N r * Selberg.norm N D r ^ 2) ≤
      (N:ℝ)^(0.7055:ℝ) * (18 * envelope N ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (row_count (lt_of_lt_of_le (by decide : 0 < 2) (above hn))) (by positivity))
    rw [← nsmul_eq_mul, ← sum_const, sum_sigma]
    refine sum_le_sum fun r _ => sum_le_sum fun _ _ => ?_
    exact mul_le_mul (sub_le_self _ (V20.debit_bounds _).1)
      (pow_le_pow_left₀ (by unfold Selberg.norm; positivity) (norm_le hn he hd hu r) 2)
      (sq_nonneg _) (by norm_num)
  have hsmall : smallCost N ≤ 30 * (N:ℝ)^(0.7055:ℝ) := by
    have hc : ((primes (highStart N)).card : ℝ) ≤ highStart N :=
      Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq (card_range _))
    unfold highStart Cut.z at hc
    unfold smallCost highStart Cut.z
    linarith only [hc, Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)^(0.2945:ℝ)),
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (0.2945:ℝ) ≤ 0.7055),
      Real.one_le_rpow hN (by norm_num : (0:ℝ) ≤ 0.7055)]
  have hy : 1 ≤ envelope N := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hN (by norm_num)) (le_add_of_nonneg_right (Real.log_nonneg hN))
  linarith only [ht,herr,hsmall,absorb hn,mul_le_mul_of_nonneg_left (one_le_pow₀ hy (n := 2))
    (by positivity : 0 ≤ (N:ℝ)^(0.7055:ℝ)), (by positivity : 0 ≤ (N:ℝ)^(0.7055:ℝ))]

/-- The row cutoff includes the endpoint exactly when q+1 is still possible. -/
theorem rows_iff (hr : r ∈ latePrimes N) :
    q ∈ rows N r b ↔ q ∈ middle N r ∧ q*(q+1) ≤ (N-b)/r := by
  rw [rows, mem_filter]
  refine and_congr_right fun hq => ?_
  have hpr := (mem_late.mp hr).1.pos
  have hpq := (mem_filter.mp (mem_filter.mp hq).1).2.pos
  rw [topS, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (Nat.mul_pos hpr hpq),
    Nat.le_div_iff_mul_le hpr, mul_comm (q+1), mul_comm _ r, ← mul_assoc]

/-- A uniform explicit modulus limit for the switched main term. -/
theorem fixed_level (hn : threshold ≤ N) (he : Even N) :
    term N 3 1 ≤ (∑ r ∈ latePrimes N, ∑ q ∈ rows N r (highStart N),
      Band.value N r * main N r q ⌊(N:ℝ)^(0.147:ℝ)⌋₊) + H N / 10^100 := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  exact term_le_main hn he (Nat.floor_pos.mpr (Real.one_le_rpow hN (by norm_num)))
    (Nat.floor_le (by positivity))

end Article169.G18
