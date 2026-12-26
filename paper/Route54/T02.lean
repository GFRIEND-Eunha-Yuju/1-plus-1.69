import Route53.Ideal53

/-! Unique factorization of the moduli in the signed remainder. -/
namespace Article169.T02
open Finset Scheme53 Sift
open scoped Classical

variable {N q r : ℕ} {k j : List ℕ} {t u : Finset ℕ}

theorem eligible_separated (ht : t ∈ eligible N k) :
    Ideal53.separated N (modulus t) ordinary :=
  S16.modulus_coprime (mem_filter.mp ht).1

theorem modulus_pos (ht : t ∈ eligible N k) : 0 < modulus t :=
  S06.modulus_pos (mem_filter.mp (mem_filter.mp ht).1).1

theorem modulus_injOn (N : ℕ) (k : List ℕ) :
    Set.InjOn modulus ↑(eligible N k) :=
  V11.modulus_injOn fun _ ht _ hp => S06.prime (mem_filter.mp (mem_filter.mp ht).1).1 hp

theorem coprime_of_dvd (ht : t ∈ eligible N k) (hq : q ∣ modulus (small N ordinary)) :
    (modulus t).Coprime q :=
  Nat.Coprime.of_dvd_right hq (Nat.coprime_prod_right_iff.mpr (eligible_separated ht))

theorem coprime_mul (ht : t ∈ eligible N k) (hq : q ∣ modulus (small N ordinary)) :
    N.Coprime (modulus t * q) :=
  Nat.coprime_mul_iff_right.mpr ⟨(mem_filter.mp ht).2,
    Nat.Coprime.of_dvd_right hq (Sift.coprime (mem_powerset.mpr (Subset.refl _)))⟩

private theorem small_pos (N : ℕ) : 0 < modulus (small N ordinary) :=
  prod_pos fun p hp => (is_prime N ordinary p hp).pos

theorem modulus_mul_pos (ht : t ∈ eligible N k) (hq : q ∣ modulus (small N ordinary)) :
    0 < modulus t * q :=
  Nat.mul_pos (modulus_pos ht) (Nat.pos_of_dvd_of_pos hq (small_pos N))

/-- The boundary belongs to the marked set, since the sieve cutoff is strict. -/
theorem recover (ht : t ∈ eligible N k) (hq : q ∣ modulus (small N ordinary)) :
    (modulus t * q).primeFactors.filter (fun p => ordinary ≤ V04.size N p) = t := by
  obtain ⟨hc, hh⟩ := mem_filter.mp (mem_filter.mp ht).1
  have sub := Nat.primeFactors_mono hq (small_pos N).ne'
  rw [show (modulus (small N ordinary)).primeFactors = small N ordinary from
    Nat.primeFactors_prod (is_prime N ordinary)] at sub
  rw [Nat.primeFactors_mul (modulus_pos ht).ne' (Nat.pos_of_dvd_of_pos hq (small_pos N)).ne',
    S06.primeFactors_modulus hc]
  ext p
  rw [mem_filter, mem_union]
  exact ⟨fun h => h.1.resolve_right fun hp => (mem_filter.mp (sub hp)).2.1.not_ge h.2,
    fun hp => ⟨Or.inl hp, hh p hp⟩⟩

/-- The two keys need not coincide. The product determines both the prime set and the divisor. -/
theorem modulus_mul_eq_iff (ht : t ∈ eligible N k) (hu : u ∈ eligible N j)
    (hq : q ∣ modulus (small N ordinary)) (hr : r ∣ modulus (small N ordinary)) :
    modulus t * q = modulus u * r ↔ t = u ∧ q = r := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have e : t = u := by rw [← recover ht hq, h, recover hu hr]
  subst u
  exact ⟨rfl, Nat.mul_left_cancel (modulus_pos ht) h⟩

theorem modulus_mul_injOn (N : ℕ) (k : List ℕ) :
    Set.InjOn (fun x : Finset ℕ × ℕ => modulus x.1 * x.2)
      ↑(eligible N k ×ˢ (modulus (small N ordinary)).divisors) := by
  intro x hx y hy h
  obtain ⟨ht, hq⟩ := mem_product.mp hx
  obtain ⟨hu, hr⟩ := mem_product.mp hy
  exact Prod.ext_iff.mpr ((modulus_mul_eq_iff ht hu (Nat.mem_divisors.mp hq).1
    (Nat.mem_divisors.mp hr).1).mp h)

/-- Injectivity in the least common multiple form used by the sieve tail. -/
theorem lcm_injOn (N : ℕ) (k : List ℕ) :
    Set.InjOn (fun x : Finset ℕ × ℕ => Nat.lcm (modulus x.1) x.2)
      ↑(eligible N k ×ˢ (modulus (small N ordinary)).divisors) := by
  intro x hx y hy h
  obtain ⟨ht, hq⟩ := mem_product.mp hx
  obtain ⟨hu, hr⟩ := mem_product.mp hy
  apply modulus_mul_injOn N k hx hy
  exact (coprime_of_dvd ht (Nat.mem_divisors.mp hq).1).lcm_eq_mul.symm.trans
    (h.trans (coprime_of_dvd hu (Nat.mem_divisors.mp hr).1).lcm_eq_mul)

end Article169.T02
