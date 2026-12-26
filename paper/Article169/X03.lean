import Article169.Deficit

namespace Article169.X03
open Finset Sift

/-- Odd exponents recover the selected primes, even when they divide the dilating factor. -/
theorem inj (s J : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (hj : ∀ j ∈ J, 0 < j) :
    Set.InjOn (fun z : Finset ℕ × ℕ => Sift.modulus z.1 * z.2^2) ↑(s.powerset ×ˢ J) := by
  have factors (t : Finset ℕ) (ht : t ∈ s.powerset) : (modulus t).primeFactors = t :=
    Nat.primeFactors_prod fun p hp => hs p (mem_powerset.mp ht hp)
  have free (t : Finset ℕ) (ht : t ∈ s.powerset) : Squarefree (modulus t) := by
    have h := Nat.squarefree_prod_primeFactors (modulus t)
    rw [factors t ht] at h
    exact h
  rintro ⟨t, j⟩ htj ⟨u, k⟩ huk he
  obtain ⟨ht, hj'⟩ := mem_product.mp htj
  obtain ⟨hu, hk'⟩ := mem_product.mp huk
  have hft := free t ht
  have hfu := free u hu
  have hjs := pow_ne_zero 2 (hj j hj').ne'
  have hks := pow_ne_zero 2 (hj k hk').ne'
  change modulus t * j^2 = modulus u * k^2 at he
  have hm : modulus t = modulus u := by
    apply Nat.eq_of_factorization_eq hft.ne_zero hfu.ne_zero
    intro p
    have h := congrArg (fun n : ℕ => n.factorization p) he
    simp only [Nat.factorization_mul hft.ne_zero hjs, Nat.factorization_mul hfu.ne_zero hks,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at h
    have ht1 := hft.natFactorization_le_one p
    have hu1 := hfu.natFactorization_le_one p
    omega
  have htu := (factors t ht).symm.trans ((congrArg Nat.primeFactors hm).trans (factors u hu))
  rw [hm] at he
  have hsq := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfu.ne_zero) he
  exact Prod.ext htu (show j = k by nlinarith)

end Article169.X03
