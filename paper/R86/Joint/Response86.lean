import Uniform86
import B86N09

/-! Exceptional Rosser response. For squarefree odd d, the empty
configuration response has square at most 3/d. The large-prime case uses the one-coordinate change of probability from B86N09. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
open scoped Classical
namespace Article169.Product86
open Finset Real Product85 A86N09
open private Article169.A86N09.factor_sub Article169.A86N09.three from A86N09
variable {N d : ℕ}

theorem ratio_sq (he : Even N) (hd : d ∈ factors N) :
    (d:ℝ) * |ratio d.primeFactors| ^ 2 ≤ 3 := by
  have hs := Article169.A86N09.factor_sub hd
  have h0 := Nat.squarefree_prod_primeFactors (Sift.modulus (cutPrimes N))
  rw [show (Sift.modulus (cutPrimes N)).primeFactors = cutPrimes N from
    Nat.primeFactors_prod (Sift.is_prime N _)] at h0
  have hsf := h0.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
  have id : (d:ℝ) = ∏ p ∈ d.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
  unfold ratio
  rw [id, sq_abs, ← prod_pow, ← prod_mul_distrib]
  refine le_trans (Finset.prod_le_prod₀ (g:=fun p : ℕ => if p = 3 then (3:ℝ) else 1)
    (fun p _ => by positivity) ?_) ?_
  · intro p hp
    have hp3 := Article169.A86N09.three he (hs hp)
    by_cases h : p = 3
    · subst p; norm_num
    rw [ite_eq_right h]
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hn4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hprime
    have h3 : 3 ≤ p := by exact_mod_cast hp3
    have h5 : (5:ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
    have h2 : 0 < (p:ℝ) - 2 := by linarith
    field_simp
    nlinarith only [h5]
  rw [prod_ite_eq']
  split <;> norm_num

theorem tiny_ratio (he : Even N) (hd : d ∈ factors N) (hh : 10^100 ≤ d) :
    |ratio d.primeFactors| ≤ 1/10^40 := by
  have h1 : (10:ℝ)^100 ≤ d := by exact_mod_cast hh
  have h2 := (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (ratio_sq he hd)
  nlinarith only [h2,abs_nonneg (ratio d.primeFactors)]

theorem exceptional_mass (hn : threshold ≤ N) (he : Even N) (hh : 10^100 ≤ d) :
    |response N d| ≤ (8.001617521 * (1/10^40)) * CN N / log N := by
  rw [mul_div_assoc]
  exact B86N09.response_of_ratio hn he (by norm_num) (fun hd => tiny_ratio he hd hh)

#print axioms tiny_ratio
#print axioms exceptional_mass
end Article169.Product86
