import Article169.M50

/-! A quadratic lower sieve for the initial primes. The local test keeps the
centered progression counts and removes simultaneous hits from the error term. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open scoped Classical

namespace Article169.M70
open Finset Real Sift Early

def initial (N : ℕ) := (small N ordinary).filter (· < cutoff N)

def family (s : Finset ℕ) (D : ℕ) :=
  s.powerset.filter fun t => modulus t ≤ D

def hit (d m : ℕ) : ℝ := if d ∣ m then 1 else 0

def rate (q : ℕ) : ℝ := 1 / ((q : ℝ) - 1)

def test (s : Finset ℕ) (D : ℕ) (w : Finset ℕ → ℝ) (m : ℕ) :=
  ∑ t ∈ family s D, w t * hit (modulus t) m

/-- On a missed q, one earlier hit suffices to cover the negative centered term. -/
def charge (s : Finset ℕ) (q m : ℕ) :=
  hit q m - rate q + rate q * ∑ r ∈ s, (hit r m - hit q m * hit r m)

private theorem clean {s : Finset ℕ} {m D : ℕ} {w : Finset ℕ → ℝ}
    (hD : 1 ≤ D) (hw : w ∅ = 1) (h : ∀ r ∈ s, ¬r ∣ m) : test s D w m = 1 := by
  have he : ∅ ∈ family s D := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), by simpa [modulus] using hD⟩
  rw [test, sum_eq_single_of_mem ∅ he]
  · simp [hw, hit, modulus]
  intro t ht hn
  obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr hn
  have hs := mem_powerset.mp (mem_filter.mp ht).1
  have hd : ¬modulus t ∣ m := fun hd => h r (hs hr)
    (dvd_trans (dvd_prod_of_mem (fun p : ℕ => p) hr) hd)
  simp [hit, hd]

private theorem rate_bounds {q : ℕ} (hq : q.Prime) : 0 ≤ rate q ∧ rate q ≤ 1 := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  exact ⟨div_nonneg zero_le_one (by linarith), div_le_self zero_le_one (by linarith)⟩

theorem pointwise (s : Finset ℕ) (m : ℕ) {q D : ℕ} {w : Finset ℕ → ℝ}
    (hq : q.Prime) (hD : 1 ≤ D) (hw : w ∅ = 1) :
    indicator s m * (hit q m - rate q) ≤ (test s D w m)^2 * charge s q m := by
  by_cases h : ∀ r ∈ s, ¬r ∣ m
  · have hz (r : ℕ) (hr : r ∈ s) : hit r m - hit q m * hit r m = 0 := by
      simp [hit, h r hr]
    rw [indicator, ite_eq_left h, clean hD hw h, charge, sum_eq_zero hz]
    simp
  rw [indicator, ite_eq_right h, zero_mul]
  apply mul_nonneg (sq_nonneg _)
  obtain ⟨ha, hb⟩ := rate_bounds hq
  by_cases hd : q ∣ m
  · simpa [charge, hit, hd] using sub_nonneg.mpr hb
  push Not at h
  obtain ⟨r, hr, he⟩ := h
  have hl : 1 ≤ ∑ u ∈ s, hit u m := by
    have hi := single_le_sum (f := fun u => hit u m) (fun u _ => by
      unfold hit; split <;> norm_num) hr
    simpa only [show hit r m = 1 from ite_eq_left he] using hi
  rw [charge, show hit q m = 0 from ite_eq_right hd]
  simp only [zero_mul, sub_zero]
  linarith only [mul_le_mul_of_nonneg_left hl ha]

def count (N d : ℕ) := ap N (fun _ => 1) d

/-- Each common modulus d carries a signed difference and a correction for earlier
hits outside the residue class of q. Least common multiples handle repeated factors. -/
def entry (N : ℕ) (s : Finset ℕ) (q d : ℕ) :=
  count N (Nat.lcm q d) - rate q * count N d +
    rate q * ∑ r ∈ s, (count N (Nat.lcm r d) - count N (Nat.lcm q (Nat.lcm r d)))

def form (N : ℕ) (s : Finset ℕ) (q D : ℕ) (w : Finset ℕ → ℝ) :=
  ∑ t ∈ family s D, ∑ u ∈ family s D,
    w t * w u * entry N s q (Nat.lcm (modulus t) (modulus u))

private theorem lcm_hit (a b m : ℕ) : hit (Nat.lcm a b) m = hit a m * hit b m := by
  by_cases h : a ∣ m <;> simp [hit, Nat.lcm_dvd_iff, h]

private theorem count_eq (N d : ℕ) : count N d = ∑ p ∈ pool N, hit d (N-p) := by
  unfold count ap
  refine sum_congr rfl fun p hp => ?_
  have h := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  simp only [hit, Q10.dvd_sub_iff_modEq h.le]

theorem entry_eq (N : ℕ) (s : Finset ℕ) (q d : ℕ) :
    entry N s q d = ∑ p ∈ pool N, hit d (N-p) * charge s q (N-p) := by
  simp only [entry, count_eq, lcm_hit, mul_sum, ← sum_sub_distrib]
  rw [sum_comm (s := s), ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [charge, mul_add, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun r _ => by ring

theorem form_eq (N : ℕ) (s : Finset ℕ) (q D : ℕ) (w : Finset ℕ → ℝ) :
    form N s q D w = ∑ p ∈ pool N, (test s D w (N-p))^2 * charge s q (N-p) := by
  simp only [form, entry_eq, mul_sum, lcm_hit]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [test, sq, sum_mul, mul_sum]
  exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => by ring

/-- The only inputs are a level and normalized real divisor coefficients. -/
theorem local_upper {N q D : ℕ} {s : Finset ℕ} {w : Finset ℕ → ℝ}
    (hs : ∀ r ∈ s, r.Prime) (hq : q ∈ s) (hD : 1 ≤ D) (hw : w ∅ = 1) :
    V02.localError N s (fun _ => 1) q ≤ form N (s.filter (· < q)) q D w := by
  rw [V02.localError, U07.firstLoss_eq _ _ _ hs,
    expand _ _ _ (fun r hr => hs r (mem_filter.mp hr).1), sum_div,
    ← sum_sub_distrib, form_eq]
  refine sum_le_sum fun p _ => ?_
  refine le_trans (le_of_eq ?_) (pointwise _ _ (hs q hq) hD hw)
  unfold hit rate
  ring

def adverse (N D : ℕ) (w : ℕ → Finset ℕ → ℝ) :=
  ∑ q ∈ initial N, form N ((initial N).filter (· < q)) q D (w q) *
    Q11.density ((initial N).filter (q < ·))

/-- Upper control on signed progression correlations yields a lower sieve. -/
theorem early_lower (N : ℕ) {D : ℕ} {w : ℕ → Finset ℕ → ℝ}
    (hD : 1 ≤ D) (hw : ∀ q ∈ initial N, w q ∅ = 1) :
    (pool N).card * Q11.density (initial N) - adverse N D w ≤ total N := by
  have hs : ∀ q ∈ initial N, q.Prime := fun q hq =>
    is_prime N ordinary q (mem_filter.mp hq).1
  have hl := V02.lower_of_local_le N (initial N) (fun _ => 1)
    (fun q => form N ((initial N).filter (· < q)) q D (w q)) hs
    (fun q hq => local_upper hs hq hD (hw q hq))
  rw [sum_const, nsmul_eq_mul, mul_one] at hl
  exact hl

/-- Damping the initial bound leaves all later signed errors and the exact debit intact. -/
theorem pooled {N D : ℕ} {w : ℕ → Finset ℕ → ℝ} {er : ℝ}
    (hn : threshold ≤ N) (hD : 1 ≤ D) (hw : ∀ q ∈ initial N, w q ∅ = 1)
    (h : (R - 18*er)*H N ≤ 18 * (((pool N).card * Q11.density (initial N) -
      adverse N D w) * Transfer.tail N (Late.prev N) -
        ∑ q ∈ late N, delta N q * Transfer.tail N q) - Credit.debit N) :
    Joint.Pooled N er := by
  have hp : 0 ≤ Transfer.tail N (Late.prev N) :=
    Q11.density_nonneg _ fun q hq => is_prime N ordinary q (mem_filter.mp hq).1
  rw [Joint.pooled_iff N er 0, ← euler, Net.exact, Late.survivors hn]
  exact h.trans (sub_le_sub (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_right (early_lower N hD hw) hp) le_rfl)
    (by norm_num)) le_rfl)

/-- The amount saved over charging every earlier hit, including those also hit by q. -/
def refund (N : ℕ) (s : Finset ℕ) (q D : ℕ) (w : Finset ℕ → ℝ) :=
  ∑ p ∈ pool N, (test s D w (N-p))^2 * rate q * hit q (N-p) * ∑ r ∈ s, hit r (N-p)

theorem refund_nonneg (N : ℕ) (s : Finset ℕ) {q : ℕ} (hq : q.Prime) (D : ℕ)
    (w : Finset ℕ → ℝ) : 0 ≤ refund N s q D w := by
  have hx (r m : ℕ) : 0 ≤ hit r m := by unfold hit; split <;> norm_num
  exact sum_nonneg fun p _ => mul_nonneg (mul_nonneg
    (mul_nonneg (sq_nonneg _) (rate_bounds hq).1) (hx _ _)) (sum_nonneg fun _ _ => hx _ _)

theorem form_add_refund (N : ℕ) (s : Finset ℕ) (q D : ℕ) (w : Finset ℕ → ℝ) :
    form N s q D w + refund N s q D w =
      ∑ p ∈ pool N, (test s D w (N-p))^2 *
        (hit q (N-p) - rate q + rate q * ∑ r ∈ s, hit r (N-p)) := by
  rw [form_eq, refund, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [charge, sum_sub_distrib, ← mul_sum]
  ring

/-- Both optional prime factors may be replaced by 1. This includes every modulus
in the quadratic expansion, even when the two divisor indices intersect. -/
theorem level_bound {N D q a b : ℕ} {t u : Finset ℕ} {s : Finset ℕ}
    (hn : 0 < N) (hq : q ∈ initial N) (ha : a ≤ q) (hb : b ≤ q)
    (hD : (D : ℝ) ≤ (N : ℝ) ^ (239/1000 : ℝ)) (ht : t ∈ family s D) (hu : u ∈ family s D) :
    (Nat.lcm a (Nat.lcm b (Nat.lcm (modulus t) (modulus u))) : ℝ) ≤
       (N : ℝ) ^ (498/1000 : ℝ) := by
  have hlcm (x y : ℕ) : Nat.lcm x y ≤ x * y := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp
    exact Nat.lcm_le_mul hx hy
  have hl : Nat.lcm a (Nat.lcm b (Nat.lcm (modulus t) (modulus u))) ≤ q*q*(D*D) := by
    rw [mul_assoc]
    exact (hlcm _ _).trans (Nat.mul_le_mul ha ((hlcm _ _).trans
      (Nat.mul_le_mul hb ((hlcm _ _).trans
        (Nat.mul_le_mul (mem_filter.mp ht).2 (mem_filter.mp hu).2)))))
  have hz : (q : ℝ) ≤ (N : ℝ) ^ (1/100 : ℝ) :=
    (Nat.lt_ceil.mp (mem_filter.mp hq).2).le
  have hp : 0 < (N : ℝ) := by exact_mod_cast hn
  refine (Nat.cast_le.mpr hl).trans ?_
  simp only [Nat.cast_mul]
  refine (mul_le_mul (mul_self_le_mul_self (by positivity) hz)
    (mul_self_le_mul_self (by positivity) hD) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
  norm_num

/-- A common model cancels from the centered progression difference. -/
def remainderAP (N d : ℕ) (M : ℝ) := count N d - M / (Nat.totient d : ℝ)

theorem centered {q d : ℕ} (hq : q.Prime) (hc : q.Coprime d) (N : ℕ) (M : ℝ) :
    count N (Nat.lcm q d) - rate q * count N d =
      remainderAP N (q*d) M - rate q * remainderAP N d M := by
  rw [hc.lcm_eq_mul, remainderAP, remainderAP, Nat.totient_mul hc, Nat.totient_prime hq,
    Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one, rate, div_mul_eq_div_div]
  ring

theorem coprime_index {q : ℕ} {s : Finset ℕ} {D : ℕ} {t u : Finset ℕ}
    (hq : q.Prime) (hs : ∀ r ∈ s, r.Prime)
    (ht : t ∈ family (s.filter (· < q)) D) (hu : u ∈ family (s.filter (· < q)) D) :
    q.Coprime (Nat.lcm (modulus t) (modulus u)) := by
  have hc (v : Finset ℕ) (hv : v ∈ family (s.filter (· < q)) D) :
      q.Coprime (modulus v) := by
    refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
    have hm := mem_filter.mp (mem_powerset.mp (mem_filter.mp hv).1 hr)
    exact (Nat.coprime_primes hq (hs r hm.1)).mpr (ne_of_gt hm.2)
  exact Nat.Coprime.of_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    ((hc t ht).mul_right (hc u hu))

/-- The predicted term involves only earlier hits. The error keeps both signs
of every progression discrepancy and uses a single reference mass M. -/
theorem entry_split {q d : ℕ} {s : Finset ℕ} (hq : q.Prime) (hc : q.Coprime d)
    (hs : ∀ r ∈ s, r.Prime ∧ r < q) (N : ℕ) (M : ℝ) :
    entry N s q d =
      rate q * (1 - rate q) * (∑ r ∈ s, M / (Nat.totient (Nat.lcm r d) : ℝ)) +
      (remainderAP N (q*d) M - rate q * remainderAP N d M +
        rate q * ∑ r ∈ s, (remainderAP N (Nat.lcm r d) M -
          remainderAP N (q * Nat.lcm r d) M)) := by
  have he (r : ℕ) (hr : r ∈ s) :
      count N (Nat.lcm r d) - count N (Nat.lcm q (Nat.lcm r d)) =
      (1 - rate q) * (M / (Nat.totient (Nat.lcm r d) : ℝ)) +
      (remainderAP N (Nat.lcm r d) M - remainderAP N (q * Nat.lcm r d) M) := by
    have hq' := (Nat.coprime_primes hq (hs r hr).1).mpr (ne_of_gt (hs r hr).2)
    have h : q.Coprime (Nat.lcm r d) := Nat.Coprime.of_dvd_right
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) (hq'.mul_right hc)
    have a := centered hq h N M
    unfold remainderAP at a ⊢
    linarith only [a]
  rw [entry, centered hq hc N M, sum_congr rfl he, sum_add_distrib, ← mul_sum]
  ring

/-- The initial form and the later signed errors share the same deficit allowance. -/
theorem pooled_of_adverse {N D : ℕ} {w : ℕ → Finset ℕ → ℝ} {er : ℝ}
    (hn : threshold ≤ N) (he : Even N) (hD : 1 ≤ D) (hw : ∀ q ∈ initial N, w q ∅ = 1)
    (h : 18 * (adverse N D w * Transfer.tail N (Late.prev N) +
      ∑ q ∈ late N, delta N q * Transfer.tail N q) + Credit.debit N ≤
        (9753407/100000 + 18*er) * H N) : Joint.Pooled N er := by
  have hz : 3 ≤ cutoff N := K14.three_le_z hn
  have hs : (small N ordinary).filter (Late.prev N < ·) = late N := by
    ext p
    simp only [Late.prev, late, mem_filter]
    grind
  have hd : Q11.density (small N ordinary) =
      Q11.density (initial N) * Transfer.tail N (Late.prev N) := by
    rw [Transfer.tail, hs]
    exact Late.product_split _ _
  apply Net.pooled_of_deficit hn he
  have hb := Moment.split_sum N
  rw [Net.exact, Late.survivors hn, Moment.principal, hd] at hb
  have hp : 0 ≤ Transfer.tail N (Late.prev N) :=
    Q11.density_nonneg _ fun q hq => is_prime N ordinary q (mem_filter.mp hq).1
  linarith only [hb, h, mul_le_mul_of_nonneg_right (early_lower N hD hw) hp]

end Article169.M70
