import Route53.Core53
import PreGen52

/-! Cancellation of the reciprocal-totient main term in a marked sieve remainder. -/
noncomputable section
set_option autoImplicit false

namespace Article169.S09
open Core53 Finset Sift GoldbachBelowTwo.Sieve GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Decomp

variable {d q : ℕ} {P : Finset ℕ}

/-- The local factors recover the reciprocal totient on squarefree moduli. -/
theorem gMul_gShift (hq : Squarefree q) :
    gMul gShift q = 1 / (q.totient : ℝ) := by
  have h := Z13.rho_eq (s := q.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  rw [modulus, Nat.prod_primeFactors_of_squarefree hq] at h
  exact h

/-- Any compatible main term cancels before the weights are summed. -/
theorem ap_sub_of_main (N : ℕ) (f : ℕ → ℝ) (hf : f (d*q) = gMul gShift q * f d) :
    ap N (fun _ => 1) (d*q) - gMul gShift q * ap N (fun _ => 1) d =
      (ap N (fun _ => 1) (d*q) - f (d*q)) -
        gMul gShift q * (ap N (fun _ => 1) d - f d) := by
  rw [hf, mul_sub]
  abel

/-- The scale X is arbitrary and the fixed modulus d need not be squarefree. -/
theorem ap_sub_discrepancy (N : ℕ) (X : ℝ) (hd : d.Coprime q) (hq : Squarefree q) :
    ap N (fun _ => 1) (d*q) - gMul gShift q * ap N (fun _ => 1) d =
      U12.discrepancy N (fun _ => 1) X (d*q) -
        gMul gShift q * U12.discrepancy N (fun _ => 1) X d := by
  refine ap_sub_of_main N (fun m => X / (m.totient : ℝ)) ?_
  rw [gMul_gShift hq, Nat.totient_mul hd, Nat.cast_mul, ← div_div, one_div, inv_mul_eq_div]

private theorem divMass_pieces (N : ℕ) (hd : d.Coprime q) :
    sieveDivMass (pieces N d) (fun _ => 1) q = ap N (fun _ => 1) (d*q) := by
  have hinj : Set.InjOn (fun p => N-p) (↑((pool N).filter (fun p => d ∣ N-p)) : Set ℕ) := by
    intro p hp r hr h
    have hp' := (mem_filter.mp (mem_filter.mp hp).1).2.1
    have hr' := (mem_filter.mp (mem_filter.mp hr).1).2.1
    dsimp only at h
    omega
  rw [sieveDivMass, sum_filter, pieces, sum_image hinj, sum_filter, V07.ap_eq_sum_dvd]
  refine sum_congr rfl fun p _ => ?_
  have h : d*q ∣ N-p ↔ d ∣ N-p ∧ q ∣ N-p :=
    ⟨fun e => ⟨dvd_of_mul_right_dvd e, dvd_of_mul_left_dvd e⟩,
      fun e => hd.mul_dvd_of_dvd_of_dvd e.1 e.2⟩
  simp only [h, ite_and]

/-- On the marked complements the two masses are the progressions at dq and d. -/
theorem sieveRem_discrepancy (N : ℕ) (X : ℝ) (hd : d.Coprime q) (hq : Squarefree q) :
    sieveRem (pieces N d) (fun _ => 1) (gMul gShift) q =
      U12.discrepancy N (fun _ => 1) X (d*q) -
        gMul gShift q * U12.discrepancy N (fun _ => 1) X d := by
  have hm : sieveMass (pieces N d) (fun _ => 1) = ap N (fun _ => 1) d := by
    simpa only [sieveDivMass, one_dvd, filter_true, mul_one, sieveMass] using
      divMass_pieces N (Nat.coprime_one_right d)
  rw [sieveRem, divMass_pieces N hd, hm, ap_sub_discrepancy N X hd hq]

/-- The full signed remainder for arbitrary sieve weights, with the base error collected. -/
theorem wRem_discrepancy (N : ℕ) (X : ℝ) (lam : ℕ → ℝ)
    (hp : ∀ p ∈ P, p.Prime) (hd : d.Coprime (modulus P)) :
    wRem (pieces N d) (fun _ => 1) gShift P lam =
      (∑ q ∈ (modulus P).divisors, lam q * U12.discrepancy N (fun _ => 1) X (d*q)) -
        wDensity P gShift lam * U12.discrepancy N (fun _ => 1) X d := by
  have hs : Squarefree (modulus P) := by
    have h := Nat.squarefree_prod_primeFactors (modulus P)
    rw [show (modulus P).primeFactors = P from Nat.primeFactors_prod hp] at h
    exact h
  rw [wRem, wDensity, modulus, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hv : q ∣ modulus P := (Nat.mem_divisors.mp hq).1
  rw [sieveRem_discrepancy N X (Nat.Coprime.of_dvd_right hv hd) (hs.squarefree_of_dvd hv),
    mul_sub, mul_assoc]

end Article169.S09
