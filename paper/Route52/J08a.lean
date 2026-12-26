import Article169

/-! Unit-weight progressions in the marked Buchstab expansion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical

namespace Article169.J08a
open Finset Sift V04

variable {N d q D z p : ℕ} {c : ℝ}

/-- The actual progression count, with the two pool exclusions retained. -/
def datum (N q : ℕ) : ℝ := ap N (fun _ => 1) q

/-- The congruence expansion with the marked part of the modulus kept fixed. -/
def price (N : ℕ) (c : ℝ) (d : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ t ∈ (small N c).powerset, (-1 : ℝ)^t.card * f (d * modulus t)

theorem restricted_eq_price (hc : ∀ r ∈ small N c, d.Coprime r) :
    restricted N c (fun _ => 1) d = price N c d (datum N) :=
  Z04.restrictedAP_moduli N (fun _ => 1) (is_prime N c) hc

private theorem pool_bounds (hp : p ∈ pool N) : 2 ≤ p ∧ p < N := by
  obtain ⟨hr, h⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact ⟨h.two_le, mem_range.mp hr⟩

/-- Write the residue class as positive multiples with the exact upper endpoint. -/
theorem ap_multiples (N : ℕ) (hd : 0 < d) (w : ℕ → ℝ) :
    ap N w d = ∑ k ∈ Icc 1 ((N - 2) / d),
      if N - d*k ∈ pool N then w (N - d*k) else 0 := by
  rw [V07.ap_eq_sum_dvd, ← sum_filter, ← sum_filter]
  refine sum_bij' (fun p _ => (N-p)/d) (fun k _ => N-d*k) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    obtain ⟨h2, hl⟩ := pool_bounds hp
    have he := Nat.mul_div_cancel' h
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩, ?_⟩
    · exact (Nat.le_div_iff_mul_le hd).mpr (by
        rw [one_mul]
        exact Nat.le_of_dvd (by omega) h)
    · rwa [he, Nat.sub_sub_self hl.le]
  · intro k hk
    obtain ⟨hm, hp⟩ := mem_filter.mp hk
    have h : d*k ≤ N := by
      rw [mul_comm]
      exact ((Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hm).2).trans (Nat.sub_le _ _)
    exact mem_filter.mpr ⟨hp, by rw [Nat.sub_sub_self h]; exact dvd_mul_right _ _⟩
  · intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    rw [Nat.mul_div_cancel' h, Nat.sub_sub_self (pool_bounds hp).2.le]
  · intro k hk
    have h : d*k ≤ N := by
      rw [mul_comm]
      exact ((Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp (mem_filter.mp hk).1).2).trans
        (Nat.sub_le _ _)
    rw [Nat.sub_sub_self h, Nat.mul_div_cancel_left _ hd]
  · intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    rw [Nat.mul_div_cancel' h, Nat.sub_sub_self (pool_bounds hp).2.le]

theorem datum_nonneg (N q : ℕ) : 0 ≤ datum N q := by
  unfold datum ap
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem datum_le (N : ℕ) (hd : 0 < d) : datum N d ≤ (((N-2) / d : ℕ) : ℝ) := by
  rw [datum, ap_multiples N hd, sum_boole]
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel]))

theorem restricted_le (N : ℕ) (c : ℝ) (hd : 0 < d) :
    restricted N c (fun _ => 1) d ≤ (((N-2) / d : ℕ) : ℝ) :=
  (restricted_bounds _ (fun _ _ => zero_le_one) c d).2.trans (datum_le N hd)

theorem price_le (hd : 0 < d) (hc : ∀ r ∈ small N c, d.Coprime r) :
    price N c d (datum N) ≤ (((N-2) / d : ℕ) : ℝ) :=
  (restricted_eq_price hc).symm.trans_le (restricted_le N c hd)

/-- Each multiple of the base modulus costs at most its share of the remaining interval. -/
theorem datum_mul_le (N : ℕ) (hd : 0 < d) (hq : 0 < q) :
    datum N (d*q) ≤ ((((N-2) / d : ℕ) : ℝ) / q) := by
  refine (datum_le N (Nat.mul_pos hd hq)).trans ?_
  rw [← Nat.div_div_eq_div_mul, le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)]
  exact_mod_cast Nat.div_mul_le_self ((N-2)/d) q

/-- Only positive quotients up to the length of the progression can contribute. -/
theorem sum_multiples_le (N : ℕ) (hd : 0 < d) (A : Finset ℕ) (hA : ∀ q ∈ A, 0 < q) :
    (∑ q ∈ A, datum N (d*q)) ≤
      (((N-2) / d : ℕ) : ℝ) * (1 + Real.log ((N-2) / d : ℕ)) := by
  let X := (N-2)/d
  have sub : A.filter (· ≤ X) ⊆ Icc 1 X := by
    intro q hq
    exact mem_Icc.mpr ⟨hA q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  calc
    _ = ∑ q ∈ A with q ≤ X, datum N (d*q) := by
      rw [sum_filter]
      refine sum_congr rfl fun q hq => ?_
      split
      · rfl
      · rename_i h
        have hu := datum_le N (Nat.mul_pos hd (hA q hq))
        rw [← Nat.div_div_eq_div_mul, Nat.div_eq_of_lt (lt_of_not_ge h), Nat.cast_zero] at hu
        exact le_antisymm hu (datum_nonneg _ _)
    _ ≤ ∑ q ∈ Icc 1 X, datum N (d*q) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => datum_nonneg _ _
    _ ≤ (X : ℝ) * ∑ q ∈ Icc 1 X, (q : ℝ)⁻¹ := by
      rw [mul_sum]
      exact sum_le_sum fun q hq => by
        rw [← div_eq_mul_inv]
        exact datum_mul_le N hd (mem_Icc.mp hq).1
    _ ≤ _ := mul_le_mul_of_nonneg_left (Y09.harmonic_bound X) (Nat.cast_nonneg X)

/-- Absolute cost of any retained subfamily. The fixed modulus is never discarded. -/
theorem expansion_cost_le (hd : 0 < d) {T : Finset (Finset ℕ)}
    (ht : ∀ t ∈ T, t ⊆ small N c) :
    (∑ t ∈ T, |(-1 : ℝ)^t.card * datum N (d * modulus t)|) ≤
      (((N-2) / d : ℕ) : ℝ) * (1 + Real.log ((N-2) / d : ℕ)) := by
  have hp : ∀ t ∈ T, ∀ r ∈ t, r.Prime := fun t h r hr => is_prime N c r (ht t h hr)
  have hA : ∀ q ∈ T.image modulus, 0 < q := by
    intro q hq
    obtain ⟨t, h, rfl⟩ := mem_image.mp hq
    exact prod_pos fun r hr => (hp t h r hr).pos
  refine le_trans (le_of_eq ?_) (sum_multiples_le N hd _ hA)
  rw [sum_image (V11.modulus_injOn hp)]
  exact sum_congr rfl fun t _ => by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (datum_nonneg _ _)]

/-- The absolute cost also has a product bound depending on the sieve cutoff. -/
theorem expansion_cost_product (N : ℕ) (c : ℝ) (hd : 0 < d) :
    (∑ t ∈ (small N c).powerset, |(-1 : ℝ)^t.card * datum N (d * modulus t)|) ≤
      (((N-2)/d : ℕ) : ℝ) * ∏ r ∈ small N c, (1 + (r : ℝ)⁻¹) := by
  rw [prod_one_add, mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hp : 0 < modulus t := prod_pos fun r hr =>
    (is_prime N c r (mem_powerset.mp ht hr)).pos
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (datum_nonneg _ _),
    prod_inv_distrib, ← Nat.cast_prod, ← div_eq_mul_inv]
  exact datum_mul_le N hd hp

/-! Sieve the quotient and the shifted prime on the same interval of multiples. -/

private theorem avoids (hp : p ∈ pool N) (hs : ∀ r ∈ small N c, ¬r ∣ N-p)
    (hz : ∀ r ∈ primes z, size N r < c) :
    ∀ r ∈ primes z, ¬r ∣ N-p := by
  intro r hr h
  have hl := (pool_bounds hp).2
  have hf := Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hr).2, h, Nat.sub_ne_zero_of_lt hl⟩
  exact (hz r hr).not_ge (((root_iff hp c).mpr hs).2 r hf)

private theorem test_one {k : ℕ} (v : Quadratic.Plan z)
    (hk : d*k ≤ N) (hp : N-d*k ∈ pool N) (hl : z ≤ N-d*k)
    (hs : ∀ r ∈ primes z, ¬r ∣ d*k) :
    Quadratic.test N d k v.family v.weight = 1 := by
  rw [Quadratic.test, sum_eq_single_of_mem ∅ v.empty]
  · simp [Quadratic.hit, v.unit]
  intro t ht hn
  obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr hn
  have h := v.allowed t ht hr
  apply ite_eq_right
  intro hit
  rcases hit r hr with hd | he
  · exact hs r h (dvd_mul_of_dvd_right hd d)
  · have hlt := (mem_range.mp (mem_filter.mp h).1).trans_le hl
    have hpr := (mem_filter.mp (mem_filter.mp hp).1).2
    exact hlt.ne ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp h).2 hpr).mp
      ((Q10.dvd_sub_iff_modEq hk).mpr he))

/-- The tail interval counts only multiples whose shifted prime is below the sieve. -/
theorem restricted_test (hd : 0 < d) (hz : ∀ r ∈ primes z, size N r < c)
    (v : Quadratic.Plan z) :
    restricted N c (fun _ => 1) d ≤
      (∑ k ∈ Ioc 0 ((N-z)/d), Quadratic.test N d k v.family v.weight ^ 2) +
      (((N-2)/d - (N-z)/d : ℕ) : ℝ) := by
  let X := (N-2)/d
  let Y := (N-z)/d
  rw [restricted, ap_multiples N hd]
  let f := fun k : ℕ => if N-d*k ∈ pool N then
    indicator (small N c) (N - (N-d*k)) * 1 else 0
  change (∑ k ∈ Icc 1 X, f k) ≤ _ + ((X - Y : ℕ) : ℝ)
  have hf (k : ℕ) : 0 ≤ f k ∧ f k ≤ 1 := by
    unfold f indicator
    split_ifs <;> norm_num
  have hu : Icc 1 X ⊆ Ioc 0 Y ∪ Ioc Y X := by
    intro k h
    simp only [mem_Icc] at h
    simp only [mem_union, mem_Ioc]
    omega
  have hdis : Disjoint (Ioc 0 Y) (Ioc Y X) := by
    exact disjoint_left.mpr fun _ h₁ h₂ => (mem_Ioc.mp h₂).1.not_ge (mem_Ioc.mp h₁).2
  refine (sum_le_sum_of_subset_of_nonneg hu (fun k _ _ => (hf k).1)).trans ?_
  rw [sum_union hdis]
  refine add_le_add (sum_le_sum fun k hk => ?_) ?_
  · have h1 := (mem_Ioc.mp hk).1
    have h2 : d*k ≤ N-z := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp (mem_Ioc.mp hk).2
    have h3 := Nat.mul_pos hd h1
    have hkN : d*k ≤ N := by omega
    unfold f
    split
    · rename_i hp
      unfold indicator
      split
      · rename_i hs
        have h := avoids hp hs hz
        rw [Nat.sub_sub_self hkN] at h
        rw [test_one v hkN hp (by omega) h, one_pow, one_mul]
      · rw [zero_mul]
        exact sq_nonneg _
    · exact sq_nonneg _
  · refine (sum_le_sum (s := Ioc Y X) (fun k _ => (hf k).2)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]

/-- A two-form upper price with its exact finite endpoint cost. -/
def upper (N d z D : ℕ) : ℝ :=
  (((N-z)/d : ℕ) : ℝ) / Selberg.G N z D + Selberg.norm N D z ^ 2 +
    (((N-2)/d - (N-z)/d : ℕ) : ℝ)

/-- The modulus may be composite. A hit by any sieving prime forces a zero row. -/
theorem restricted_upper (he : Even N) (hd : 0 < d) (hD : 1 ≤ D)
    (hz : ∀ r ∈ primes z, size N r < c) :
    restricted N c (fun _ => 1) d ≤ upper N d z D := by
  by_cases hm : ∀ r ∈ primes z, ¬r ∣ d
  · have h := G18.test_Ioc_error d he hD z 0 ((N-z)/d) hm
    rw [Nat.sub_zero] at h
    exact (restricted_test hd hz (Selberg.plan he hD z)).trans
      (add_le_add (sub_le_iff_le_add'.mp (le_of_abs_le h)) le_rfl)
  push Not at hm
  obtain ⟨r, hr, hrd⟩ := hm
  have h0 : restricted N c (fun _ => 1) d = 0 := by
    rw [restricted, V07.ap_eq_sum_dvd]
    refine sum_eq_zero fun p hp => ?_
    split
    · rename_i h
      have hn : ¬ (∀ a ∈ small N c, ¬a ∣ N-p) :=
        fun hs => avoids hp hs hz r hr (dvd_trans hrd h)
      simp [indicator, hn]
    · rfl
  rw [h0, upper]
  have hg := Selberg.G_pos he hD z
  positivity

/-- A pool prime cannot lie in a nonreduced class of this form. -/
theorem ap_zero (h : ¬d.Coprime N) (w : ℕ → ℝ) : ap N w d = 0 := by
  refine sum_eq_zero fun p hp => ite_eq_right fun hm => ?_
  obtain ⟨hp, _, hnd⟩ := mem_filter.mp hp
  have hd : N.gcd d ∣ p := by
    rw [← hm.gcd_eq]
    exact Nat.gcd_dvd_left p d
  rcases (Nat.dvd_prime (mem_filter.mp hp).2).mp hd with h1 | he
  · exact h (Nat.Coprime.symm h1)
  · exact hnd (he ▸ Nat.gcd_dvd_left N d)

/-- Use the better of the interval length and the two-form estimate. -/
def cap (N d : ℕ) (c : ℝ) (D : ℕ) : ℝ :=
  if d.Coprime N then min (((N-2)/d : ℕ) : ℝ) (upper N d (Cut.z N c) D) else 0

theorem restricted_cap (hn : 1 < N) (he : Even N) (hd : 0 < d) (hD : 1 ≤ D) (c : ℝ) :
    restricted N c (fun _ => 1) d ≤ cap N d c D := by
  rw [cap]
  split
  · refine le_min (restricted_le N c hd) (restricted_upper he hd hD ?_)
    intro r hr
    have hl : (1 : ℝ) < N := by exact_mod_cast hn
    have hr' : (0 : ℝ) < r := by exact_mod_cast (mem_filter.mp hr).2.pos
    have hlt : (r : ℝ) < (N : ℝ)^c := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)
    rw [size, div_lt_iff₀ (Real.log_pos hl), ← Real.log_rpow (zero_lt_one.trans hl)]
    exact Real.log_lt_log hr' hlt
  · rename_i h
    exact (ap_zero h _).le

variable {A B : Finset ℕ} {lo hi : ℝ} {a b : ℕ}

private theorem band_prime (hq : q ∈ band N lo hi) : q.Prime :=
  (mem_filter.mp (mem_band.mp hq).1).2

/-- No parity, size or distribution hypothesis is needed for the reciprocal bound. -/
theorem triples_multiples (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b)
    (N : ℕ) (lo hi : ℝ) (u : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ q ∈ band N lo hi,
      restricted N (u a b q) (fun _ => 1) (a*b*q)) ≤
    (∑ a ∈ A, ∑ b ∈ B, (((N-2)/(a*b) : ℕ) : ℝ)) *
      ∑ q ∈ band N lo hi, (q : ℝ)⁻¹ := by
  rw [sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [sum_mul]
  refine sum_le_sum fun b hb => ?_
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [← div_eq_mul_inv]
  exact (restricted_bounds _ (fun _ _ => zero_le_one) _ _).2.trans
    (datum_mul_le N (Nat.mul_pos (hA a ha) (hB b hb)) (band_prime hq).pos)

/-- The third mark may have its own sieve cutoff and its own Selberg radius. -/
theorem triples_upper (hn : 1 < N) (he : Even N)
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b)
    (u : ℕ → ℕ → ℕ → ℝ) (L : ℕ → ℕ → ℕ → ℕ)
    (hL : ∀ a ∈ A, ∀ b ∈ B, ∀ q ∈ band N lo hi, 1 ≤ L a b q) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ q ∈ band N lo hi,
      restricted N (u a b q) (fun _ => 1) (a*b*q)) ≤
    ∑ a ∈ A, ∑ b ∈ B, ∑ q ∈ band N lo hi,
      cap N (a*b*q) (u a b q) (L a b q) :=
  sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun q hq =>
    restricted_cap hn he (Nat.mul_pos (Nat.mul_pos (hA a ha) (hB b hb)) (band_prime hq).pos)
      (hL a ha b hb q hq) _

/-- All three prime marks lie above the variable inner cutoff. -/
theorem triple_eq_price (ha : a.Prime) (hb : b.Prime)
    (ha' : hi ≤ size N a) (hb' : hi ≤ size N b) (hq : q ∈ band N lo hi)
    (hc : c ≤ size N q) :
    restricted N c (fun _ => 1) (a*b*q) = price N c (a*b*q) (datum N) := by
  have hl := hc.trans (mem_band.mp hq).2.2.2.le
  exact restricted_eq_price fun r hr => Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_mul_iff_left.mpr ⟨coprime_small ha (hl.trans ha') r hr,
      coprime_small hb (hl.trans hb') r hr⟩, coprime_small (band_prime hq) hc r hr⟩

/-- The upper estimate directly on the signed congruence sums of the third marks. -/
theorem triples_price_upper (hn : 1 < N) (he : Even N)
    (hA : ∀ a ∈ A, a.Prime ∧ hi ≤ size N a) (hB : ∀ b ∈ B, b.Prime ∧ hi ≤ size N b)
    (u : ℕ → ℕ → ℕ → ℝ) (L : ℕ → ℕ → ℕ → ℕ)
    (hu : ∀ a ∈ A, ∀ b ∈ B, ∀ q ∈ band N lo hi, u a b q ≤ size N q)
    (hL : ∀ a ∈ A, ∀ b ∈ B, ∀ q ∈ band N lo hi, 1 ≤ L a b q) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ q ∈ band N lo hi, price N (u a b q) (a*b*q) (datum N)) ≤
    ∑ a ∈ A, ∑ b ∈ B, ∑ q ∈ band N lo hi, cap N (a*b*q) (u a b q) (L a b q) := by
  refine (le_of_eq ?_).trans (triples_upper hn he (fun a h => (hA a h).1.pos)
    (fun b h => (hB b h).1.pos) u L hL)
  exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun q hq =>
    (triple_eq_price (hA a ha).1 (hB b hb).1 (hA a ha).2 (hB b hb).2 hq
      (hu a ha b hb q hq)).symm

/-! A modulus from disjoint outer bands occurs at most once. -/

private theorem remove_small {m : ℕ} {t : Finset ℕ}
    (hp : p.Prime) (hl : c ≤ size N p) (ht : t ⊆ small N c)
    (h : p ∣ m * modulus t) : p ∣ m := by
  have hc : p.Coprime (modulus t) :=
    Nat.coprime_prod_right_iff.mpr fun r hr => coprime_small hp hl r (ht hr)
  exact (hp.dvd_mul.mp h).resolve_right (hp.coprime_iff_not_dvd.mp hc)

private theorem outer_dvd {m : ℕ} {t : Finset ℕ}
    (hp : p.Prime) (hl : hi ≤ size N p) (hq : q ∈ band N lo hi)
    (ht : t ⊆ small N (size N q)) (h : p ∣ m*q * modulus t) : p ∣ m := by
  have hq' := (mem_band.mp hq).2.2.2
  have hn : p ≠ q := fun e => (hq'.trans_le hl).ne (congrArg (size N) e.symm)
  exact (hp.dvd_mul.mp (remove_small hp (hq'.le.trans hl) ht h)).resolve_right
    (fun h' => hn ((Nat.prime_dvd_prime_iff_eq hp (band_prime hq)).mp h'))

private theorem inner_inj {r : ℕ} {s t : Finset ℕ}
    (hq : q ∈ band N lo hi) (hr : r ∈ band N lo hi)
    (hs : s ⊆ small N (size N q)) (ht : t ⊆ small N (size N r))
    (h : q * modulus s = r * modulus t) : q = r ∧ s = t := by
  have e : q = r := by
    rcases le_total (size N r) (size N q) with hl | hl
    · exact (Nat.prime_dvd_prime_iff_eq (band_prime hq) (band_prime hr)).mp
        (remove_small (band_prime hq) hl ht (h ▸ dvd_mul_right _ _))
    · exact ((Nat.prime_dvd_prime_iff_eq (band_prime hr) (band_prime hq)).mp
        (remove_small (band_prime hr) hl hs (h.symm ▸ dvd_mul_right _ _))).symm
  subst r
  have hm := Nat.eq_of_mul_eq_mul_left (band_prime hq).pos h
  have h₁ : (modulus s).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => is_prime N _ p (hs hp)
  have h₂ : (modulus t).primeFactors = t :=
    Nat.primeFactors_prod fun p hp => is_prime N _ p (ht hp)
  exact ⟨rfl, h₁.symm.trans ((congrArg Nat.primeFactors hm).trans h₂)⟩

/-- The two outer primes are identified by their bands and the third by its strict cutoff. -/
theorem modulus_inj (hab : Disjoint A B)
    (hA : ∀ a ∈ A, a.Prime ∧ hi ≤ size N a) (hB : ∀ b ∈ B, b.Prime ∧ hi ≤ size N b)
    {x y r : ℕ} {s t : Finset ℕ}
    (ha : a ∈ A) (hb : b ∈ B) (hq : q ∈ band N lo hi) (hs : s ⊆ small N (size N q))
    (hx : x ∈ A) (hy : y ∈ B) (hr : r ∈ band N lo hi) (ht : t ⊆ small N (size N r))
    (h : a*b*q * modulus s = x*y*r * modulus t) : a = x ∧ b = y ∧ q = r ∧ s = t := by
  have ha' := hA a ha
  have hb' := hB b hb
  have da : a ∣ x*y := outer_dvd ha'.1 ha'.2 hr ht (by
    rw [← h]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have db : b ∣ x*y := outer_dvd hb'.1 hb'.2 hr ht (by
    rw [← h]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have ea : a = x := by
    rcases ha'.1.dvd_mul.mp da with dx | dy
    · exact (Nat.prime_dvd_prime_iff_eq ha'.1 (hA x hx).1).mp dx
    · have e := (Nat.prime_dvd_prime_iff_eq ha'.1 (hB y hy).1).mp dy
      exact (disjoint_left.mp hab ha (e.symm ▸ hy)).elim
  have eb : b = y := by
    rcases hb'.1.dvd_mul.mp db with dx | dy
    · have e := (Nat.prime_dvd_prime_iff_eq hb'.1 (hA x hx).1).mp dx
      exact (disjoint_left.mp hab hx (e ▸ hb)).elim
    · exact (Nat.prime_dvd_prime_iff_eq hb'.1 (hB y hy).1).mp dy
  subst x y
  rw [mul_assoc (a*b), mul_assoc (a*b)] at h
  exact ⟨rfl, rfl, inner_inj hq hr hs ht
    (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha'.1.pos hb'.1.pos) h)⟩

/-- No multiplicity factor is needed for a nonnegative cost on any retained family. -/
theorem sum_moduli_le (hab : Disjoint A B)
    (hA : ∀ a ∈ A, a.Prime ∧ hi ≤ size N a) (hB : ∀ b ∈ B, b.Prime ∧ hi ≤ size N b)
    (T : ℕ → ℕ → ℕ → Finset (Finset ℕ)) (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m)
    (ht : ∀ a ∈ A, ∀ b ∈ B, ∀ q ∈ band N lo hi, ∀ t ∈ T a b q,
      t ⊆ small N (size N q) ∧ a*b*q * modulus t ∈ S) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ q ∈ band N lo hi, ∑ t ∈ T a b q, f (a*b*q * modulus t)) ≤
      ∑ m ∈ S, f m := by
  rw [sum_sigma', sum_sigma', sum_sigma']
  let e : (Σ _ : (Σ _ : (Σ _ : ℕ, ℕ), ℕ), Finset ℕ) → ℕ :=
    fun x => x.1.1.1 * x.1.1.2 * x.1.2 * modulus x.2
  apply sum_le_sum_of_injOn e
  · rintro ⟨⟨⟨a,b⟩,q⟩,s⟩ h ⟨⟨⟨x,y⟩,r⟩,t⟩ k eq
    obtain ⟨h₁,hs⟩ := mem_sigma.mp h
    obtain ⟨h₂,hq⟩ := mem_sigma.mp h₁
    obtain ⟨ha,hb⟩ := mem_sigma.mp h₂
    obtain ⟨k₁,kt⟩ := mem_sigma.mp k
    obtain ⟨k₂,kr⟩ := mem_sigma.mp k₁
    obtain ⟨kx,ky⟩ := mem_sigma.mp k₂
    obtain ⟨rfl,rfl,rfl,rfl⟩ := modulus_inj hab hA hB ha hb hq
      (ht a ha b hb q hq s hs).1 kx ky kr (ht x kx y ky r kr t kt).1 eq
    rfl
  · intro m hm
    obtain ⟨⟨⟨⟨a,b⟩,q⟩,t⟩, h, rfl⟩ := mem_image.mp hm
    obtain ⟨h₁,hs⟩ := mem_sigma.mp h
    obtain ⟨h₂,hq⟩ := mem_sigma.mp h₁
    obtain ⟨ha,hb⟩ := mem_sigma.mp h₂
    exact (ht a ha b hb q hq t hs).2
  · exact fun _ _ => le_rfl
  · exact fun m _ _ => hf m

/-- All possible nonzero unit counts lie in this reduced interval. -/
def active (N : ℕ) := (Icc 1 (N-2)).filter fun m => m.Coprime N

theorem datum_support {m : ℕ} (hm : m ∉ active N) : datum N m = 0 := by
  by_cases hc : m.Coprime N
  · by_cases hp : 0 < m
    · have h : N-2 < m := lt_of_not_ge fun h =>
        hm (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, h⟩, hc⟩)
      have hu := datum_le N hp
      rw [Nat.div_eq_of_lt h, Nat.cast_zero] at hu
      exact le_antisymm hu (datum_nonneg _ _)
    · have h0 : m = 0 := by omega
      subst m
      rw [datum, V07.ap_eq_sum_dvd]
      exact sum_eq_zero fun p h => ite_eq_right fun hd =>
        (Nat.sub_ne_zero_of_lt (pool_bounds h).2) (zero_dvd_iff.mp hd)
  · exact ap_zero hc _

/-- Sum over the full moduli themselves, with the divisibility restriction explicit. -/
theorem sum_dvd_le (N : ℕ) (hd : 0 < d) (S : Finset ℕ) :
    (∑ m ∈ S with d ∣ m, datum N m) ≤
      (((N-2)/d : ℕ) : ℝ) * (1 + Real.log ((N-2)/d : ℕ)) := by
  let T := S.filter fun m => d ∣ m ∧ 0 < m
  have inj : Set.InjOn (fun m => m/d) (↑T : Set ℕ) := by
    intro m hm n hn he
    exact (Nat.mul_div_cancel' (mem_filter.mp hm).2.1).symm.trans
      ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hn).2.1))
  have hp : ∀ q ∈ T.image (fun m => m/d), 0 < q := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hq
    obtain ⟨_, h, h'⟩ := mem_filter.mp hm
    exact Nat.div_pos (Nat.le_of_dvd h' h) hd
  refine (le_of_eq ?_).trans (sum_multiples_le N hd _ hp)
  rw [sum_image inj]
  calc
    _ = ∑ m ∈ T, datum N m := by
      symm
      refine sum_subset (fun m h => mem_filter.mpr
        ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩) ?_
      intro m hm h
      apply datum_support
      intro ha
      exact h (mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2,
        (mem_Icc.mp (mem_filter.mp ha).1).1⟩)
    _ = _ := sum_congr rfl fun m hm => by rw [Nat.mul_div_cancel' (mem_filter.mp hm).2.1]

/-- A comparison table only needs to approximate the multiples of the fixed modulus. -/
theorem price_error_multiples (hd : 0 < d) (hc : ∀ r ∈ small N c, d.Coprime r)
    (f : ℕ → ℝ) (hs : ∀ m ∉ active N, f m = 0) :
    |restricted N c (fun _ => 1) d - price N c d f| ≤
      ∑ m ∈ active N with d ∣ m, |datum N m - f m| := by
  let T := (small N c).powerset
  let e := fun t => d * modulus t
  let g := fun m => |datum N m - f m|
  have inj : Set.InjOn e (↑T : Set (Finset ℕ)) := by
    intro s h t k he
    exact V11.modulus_injOn (T := T)
      (fun _ hu r hr => is_prime N c r (mem_powerset.mp hu hr)) h k
      (Nat.eq_of_mul_eq_mul_left hd he)
  rw [restricted_eq_price hc, price, price, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ m ∈ T.image e, g m := by
      rw [sum_image inj]
      refine sum_congr rfl fun t _ => ?_
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ = ∑ m ∈ T.image e with m ∈ active N, g m := by
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      split
      · rfl
      · rename_i hm
        simp only [g, datum_support hm, hs m hm, sub_self, abs_zero]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
      intro m hm
      obtain ⟨h, h'⟩ := mem_filter.mp hm
      obtain ⟨t, _, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨h', dvd_mul_right _ _⟩

private theorem sum_active (hab : Disjoint A B)
    (hA : ∀ a ∈ A, a.Prime ∧ hi ≤ size N a) (hB : ∀ b ∈ B, b.Prime ∧ hi ≤ size N b)
    (u : ℕ → ℕ → ℕ → ℝ)
    (hu : ∀ a ∈ A, ∀ b ∈ B, ∀ q ∈ band N lo hi, u a b q ≤ size N q)
    (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) (hs : ∀ m ∉ active N, f m = 0) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ q ∈ band N lo hi, ∑ t ∈ (small N (u a b q)).powerset,
      f (a*b*q * modulus t)) ≤ ∑ m ∈ active N, f m := by
  let T := fun a b q => (small N (u a b q)).powerset.filter
    fun t => a*b*q * modulus t ∈ active N
  have ht : ∀ a ∈ A, ∀ b ∈ B, ∀ q ∈ band N lo hi, ∀ t ∈ T a b q,
      t ⊆ small N (size N q) ∧ a*b*q * modulus t ∈ active N := by
    intro a ha b hb q hq t h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact ⟨(mem_powerset.mp h₁).trans (U09.small_mono N (hu a ha b hb q hq)), h₂⟩
  refine (le_of_eq ?_).trans (sum_moduli_le hab hA hB T _ f hf ht)
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun q _ => ?_
  unfold T
  rw [sum_filter]
  exact sum_congr rfl fun t _ => by split <;> first | rfl | exact hs _ (by assumption)

/-- Simultaneous absolute error of all triple prices, charged once per reduced modulus. -/
theorem triples_error_le (hab : Disjoint A B)
    (hA : ∀ a ∈ A, a.Prime ∧ hi ≤ size N a) (hB : ∀ b ∈ B, b.Prime ∧ hi ≤ size N b)
    (u : ℕ → ℕ → ℕ → ℝ)
    (hu : ∀ a ∈ A, ∀ b ∈ B, ∀ q ∈ band N lo hi, u a b q ≤ size N q)
    (f : ℕ → ℝ) (hs : ∀ m ∉ active N, f m = 0) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ q ∈ band N lo hi,
      |restricted N (u a b q) (fun _ => 1) (a*b*q) - price N (u a b q) (a*b*q) f|) ≤
      ∑ m ∈ active N, |datum N m - f m| := by
  refine le_trans ?_ (sum_active hab hA hB u hu (fun m => |datum N m - f m|)
    (fun _ => abs_nonneg _) (fun m hm => by rw [datum_support hm, hs m hm, sub_self, abs_zero]))
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun q hq => ?_
  rw [triple_eq_price (hA a ha).1 (hB b hb).1 (hA a ha).2 (hB b hb).2 hq (hu a ha b hb q hq),
    price, price, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun t _ => ?_)
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Even before cancellation, all triple expansions together cost at most one divisor sum. -/
theorem triples_abs_le (hab : Disjoint A B)
    (hA : ∀ a ∈ A, a.Prime ∧ hi ≤ size N a) (hB : ∀ b ∈ B, b.Prime ∧ hi ≤ size N b)
    (u : ℕ → ℕ → ℕ → ℝ)
    (hu : ∀ a ∈ A, ∀ b ∈ B, ∀ q ∈ band N lo hi, u a b q ≤ size N q) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ q ∈ band N lo hi, ∑ t ∈ (small N (u a b q)).powerset,
      |(-1 : ℝ)^t.card * datum N (a*b*q * modulus t)|) ≤
      ((N-2 : ℕ) : ℝ) * (1 + Real.log (N-2 : ℕ)) := by
  have hm := sum_multiples_le N (Nat.zero_lt_one) (active N)
    (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1)
  simp only [one_mul, Nat.div_one] at hm
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (datum_nonneg _ _)]
  exact (sum_active hab hA hB u hu (datum N) (datum_nonneg N)
    (fun _ hm => datum_support hm)).trans hm

end Article169.J08a
