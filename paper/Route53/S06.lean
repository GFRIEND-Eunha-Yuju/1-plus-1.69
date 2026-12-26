import Route53.Core53

/-! Size and support of the moduli occurring in the signed sums. -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.S06
open Core53 Finset Sift Tables

variable {N p d m : ℕ} {k : List ℕ} {t : Finset ℕ}

/-- Sorting the tags preserves their number, including repeated tags. -/
theorem card_choices (ht : t ∈ choices N k) : t.card = k.length := by
  simpa only [labels, List.length_insertionSort, List.length_map, length_toList] using
    congrArg List.length (mem_filter.mp ht).2

theorem subset_low (ht : t ∈ choices N k) : t ⊆ low N (primes N) :=
  mem_powerset.mp (mem_filter.mp ht).1

theorem prime (ht : t ∈ choices N k) (hp : p ∈ t) : p.Prime :=
  (mem_filter.mp (mem_filter.mp (subset_low ht hp)).1).2

theorem primeFactors_modulus (ht : t ∈ choices N k) : (modulus t).primeFactors = t :=
  Nat.primeFactors_prod fun _ hp => prime ht hp

theorem squarefree (ht : t ∈ choices N k) : Squarefree (modulus t) := by
  have h := Nat.squarefree_prod_primeFactors (modulus t)
  rw [primeFactors_modulus ht] at h
  exact h

theorem modulus_pos (ht : t ∈ choices N k) : 0 < modulus t :=
  Nat.pos_of_ne_zero (squarefree ht).ne_zero

theorem dvd_modulus (hp : p ∈ t) : p ∣ modulus t :=
  dvd_prod_of_mem (fun q => q) hp

/-- Divisibility by a chosen modulus is simultaneous divisibility by its marks. -/
theorem divides (ht : t ∈ choices N k) : modulus t ∣ m ↔ ∀ p ∈ t, p ∣ m :=
  (Q10.forall_dvd_iff_prod_dvd t m fun _ hp => prime ht hp).symm

theorem divides_iff_subset (ht : t ∈ choices N k) (hm : m ≠ 0) :
    modulus t ∣ m ↔ t ⊆ m.primeFactors := by
  rw [divides ht]
  exact ⟨fun h p hp => Nat.mem_primeFactors.mpr ⟨prime ht hp, h p hp, hm⟩,
    fun h _ hp => (Nat.mem_primeFactors.mp (h hp)).2.1⟩

theorem prime_lt (ht : t ∈ choices N k) (hp : p ∈ t) :
    (p : ℝ) < (N : ℝ) ^ (0.2945 : ℝ) := by
  obtain ⟨hm, hl⟩ := mem_filter.mp (subset_low ht hp)
  have hpN := mem_range.mp (mem_filter.mp hm).1
  have hN : 1 < (N : ℝ) := by exact_mod_cast (prime ht hp).one_lt.trans hpN
  have hpos := zero_lt_one.trans hN
  have hr : Real.log p / Real.log N < 0.2945 :=
    lt_of_not_ge fun h => hl.not_ge (V20.level_ge h)
  apply (Real.log_lt_log_iff (by exact_mod_cast (prime ht hp).pos)
    (Real.rpow_pos_of_pos hpos _)).mp
  rw [Real.log_rpow hpos]
  exact (div_lt_iff₀ (Real.log_pos hN)).mp hr

/-- The empty choice gives equality, with no lower bound on the base needed. -/
theorem modulus_le (ht : t ∈ choices N k) :
    (modulus t : ℝ) ≤ (N : ℝ) ^ ((0.2945 : ℝ) * k.length) := by
  rw [modulus, Nat.cast_prod, Real.rpow_mul_natCast (Nat.cast_nonneg N),
    ← card_choices ht, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun _ hp => (prime_lt ht hp).le

/-- A common divisor divides the pool prime, which cannot divide the target. -/
theorem gcd_eq_one_of_modEq (hp : p ∈ pool N) (h : p ≡ N [MOD d]) :
    Nat.gcd N d = 1 := by
  obtain ⟨hm, _, hnd⟩ := mem_filter.mp hp
  have hd : N.gcd d ∣ p := h.gcd_eq ▸ Nat.gcd_dvd_left p d
  rcases (Nat.dvd_prime (mem_filter.mp hm).2).mp hd with h1 | he
  · exact h1
  · exact (hnd (he ▸ Nat.gcd_dvd_left N d)).elim

theorem gcd_eq_one_of_dvd (hp : p ∈ pool N) (hd : d ∣ N - p) :
    Nat.gcd N d = 1 := by
  have hlt := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  exact gcd_eq_one_of_modEq hp ((Q10.dvd_sub_iff_modEq hlt.le).mp hd)

theorem pieces_eq_empty (h : Nat.gcd N d ≠ 1) : pieces N d = ∅ := by
  apply eq_empty_of_forall_notMem
  intro m hm
  obtain ⟨p, hp, _⟩ := mem_image.mp hm
  exact h (gcd_eq_one_of_dvd (mem_filter.mp hp).1 (mem_filter.mp hp).2)

/-- The excluded moduli vanish for arbitrary signed weights. -/
theorem ap_eq_zero (h : Nat.gcd N d ≠ 1) (w : ℕ → ℝ) : ap N w d = 0 := by
  unfold ap
  exact sum_eq_zero fun _ hp => ite_eq_right fun he => h (gcd_eq_one_of_modEq hp he)

theorem restricted_eq_zero (h : Nat.gcd N d ≠ 1) (c : ℝ) (w : ℕ → ℝ) :
    V04.restricted N c w d = 0 :=
  ap_eq_zero h _

theorem gcd_eq_one_of_nonzero {c : ℝ} {w : ℕ → ℝ}
    (h : V04.restricted N c w (modulus t) ≠ 0) : Nat.gcd N (modulus t) = 1 :=
  by_contra fun hn => h (restricted_eq_zero hn c w)

theorem obsSum_coprime (N : ℕ) (k : List ℕ) :
    obsSum N k = ∑ t ∈ choices N k with Nat.Coprime N (modulus t),
      V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  unfold obsSum
  symm
  refine sum_subset (filter_subset _ _) fun t ht h => ?_
  exact restricted_eq_zero (fun hc => h (mem_filter.mpr ⟨ht, hc⟩)) _ _

end Article169.S06
