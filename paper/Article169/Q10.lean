import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q10

theorem forall_dvd_iff_prod_dvd (t : Finset ℕ) (m : ℕ)
    (ht : ∀ p ∈ t, p.Prime) :
    (∀ p ∈ t, p ∣ m) ↔ (∏ p ∈ t, p) ∣ m := by
  constructor
  · intro h
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      have hp := ht p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => ht q (Finset.mem_insert_of_mem hq)
      have hc : p.Coprime (∏ q ∈ s, q) := by
        refine Nat.coprime_prod_right_iff.mpr ?_
        intro q hq
        exact (Nat.coprime_primes hp (hs q hq)).mpr (fun he => hps (he.symm ▸ hq))
      rw [Finset.prod_insert hps]
      exact hc.mul_dvd_of_dvd_of_dvd (h p (Finset.mem_insert_self p s))
        (ih hs (fun q hq => h q (Finset.mem_insert_of_mem hq)))
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) h

theorem dvd_sub_iff_modEq {N p d : ℕ} (hle : p ≤ N) :
    d ∣ (N - p) ↔ p ≡ N [MOD d] :=
  (Nat.modEq_iff_dvd' hle).symm

theorem prime_eq_of_dvd_sub {N p d : ℕ} (hle : p ≤ N)
    (hp : p.Prime) (hd : d.Prime) (hdN : d ∣ N) (hsub : d ∣ (N - p)) :
    p = d := by
  have he : p ≡ N [MOD d] := (dvd_sub_iff_modEq hle).mp hsub
  have hdp : d ∣ p := Nat.modEq_zero_iff_dvd.mp (he.trans hdN.modEq_zero_nat)
  exact ((Nat.prime_dvd_prime_iff_eq hd hp).mp hdp).symm

end Article169.Q10
