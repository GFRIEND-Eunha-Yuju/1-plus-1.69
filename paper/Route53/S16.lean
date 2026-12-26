import Route53.Core53

/-! Two Buchstab steps for the full sum of observations at a fixed key. -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.S16
open Core53 Finset Sift V04

variable {N q : ℕ} {k : List ℕ} {t : Finset ℕ}

/-- Keep the boundary prime when its size equals the ordinary cutoff. -/
def highChoices (N : ℕ) (k : List ℕ) :=
  (choices N k).filter fun t => ∀ a ∈ t, ordinary ≤ size N a

private theorem prime_of_choice (ht : t ∈ choices N k) (hq : q ∈ t) : q.Prime := by
  have h := mem_powerset.mp (mem_filter.mp ht).1 hq
  exact (mem_filter.mp (mem_filter.mp h).1).2

/-- A surviving complement cannot contain a marked prime below the cutoff.
The pool condition also handles primes dividing the target. -/
theorem restricted_zero_of_lt (w : ℕ → ℝ) (ht : t ∈ choices N k)
    (hq : q ∈ t) (hlt : size N q < ordinary) :
    restricted N ordinary w (modulus t) = 0 := by
  rw [← sift_mark, expand _ _ _ (is_prime N ordinary)]
  refine sum_eq_zero fun p hp => ?_
  by_cases hd : modulus t ∣ N - p
  · have hqdiv : q ∣ N - p := dvd_trans (dvd_prod_of_mem (fun a : ℕ => a) hq) hd
    have h : ¬ (∀ r ∈ small N ordinary, ¬ r ∣ N - p) := by
      intro hs
      have hr := (root_iff hp ordinary).mpr hs
      have hm : q ∈ (N - p).primeFactors := Nat.mem_primeFactors.mpr
        ⟨prime_of_choice ht hq, hqdiv, (zero_lt_one.trans hr.1).ne'⟩
      exact hlt.not_ge (hr.2 q hm)
    rw [indicator, ite_eq_right h, zero_mul]
  · rw [mark, ite_eq_right hd, mul_zero]

/-- Each prime in a retained modulus is coprime to every ordinary sieve prime. -/
theorem modulus_coprime (ht : t ∈ highChoices N k) :
    ∀ r ∈ small N ordinary, Nat.Coprime (modulus t) r := by
  obtain ⟨hc, hs⟩ := mem_filter.mp ht
  intro r hr
  rw [modulus, Nat.coprime_prod_left_iff]
  exact fun a ha => coprime_small (prime_of_choice hc ha) (hs a ha) r hr

/-- Removing the low choices is exact even for signed weights. -/
theorem weighted_filter (c : Finset ℕ → ℝ) (w : Finset ℕ → ℕ → ℝ) :
    (∑ t ∈ choices N k, c t * restricted N ordinary (w t) (modulus t)) =
      ∑ t ∈ highChoices N k, c t * restricted N ordinary (w t) (modulus t) := by
  symm
  refine sum_subset (filter_subset _ _) fun t ht hout => ?_
  have h : ¬ ∀ a ∈ t, ordinary ≤ size N a :=
    fun ha => hout (mem_filter.mpr ⟨ht, ha⟩)
  push Not at h
  obtain ⟨a, ha, hlt⟩ := h
  rw [restricted_zero_of_lt (w t) ht ha hlt, mul_zero]

/-- The two lower cutoffs may depend on the chosen set. The second one may
also depend on the next prime, but is common to all its fourth marks. -/
theorem weighted_decomposition (c : Finset ℕ → ℝ) (w : Finset ℕ → ℕ → ℝ)
    (lo : Finset ℕ → ℝ) (hlo : ∀ t ∈ highChoices N k, lo t ≤ ordinary)
    (u : Finset ℕ → ℕ → ℝ)
    (hu : ∀ t ∈ highChoices N k, ∀ q ∈ band N (lo t) ordinary, u t q ≤ size N q) :
    (∑ t ∈ choices N k, c t * restricted N ordinary (w t) (modulus t)) =
      (∑ t ∈ highChoices N k, c t * restricted N (lo t) (w t) (modulus t)) -
      (∑ t ∈ highChoices N k, ∑ q ∈ band N (lo t) ordinary,
        c t * restricted N (u t q) (w t) (modulus t * q)) +
      ∑ t ∈ highChoices N k, ∑ q ∈ band N (lo t) ordinary,
        ∑ l ∈ band N (u t q) (size N q),
          c t * restricted N (size N l) (w t) (modulus t * q * l) := by
  rw [weighted_filter, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [restricted_decomposition (w t) (modulus_coprime ht) (hlo t ht) (u t) (hu t ht)]
  simp only [mul_add, mul_sub, mul_sum]

/-- The full observation sum is supported on the choices above the sieve. -/
theorem obsSum_filter (N : ℕ) (k : List ℕ) :
    obsSum N k = ∑ t ∈ highChoices N k, restricted N ordinary (fun _ => 1) (modulus t) := by
  simpa only [obsSum, one_mul] using
    weighted_filter (N := N) (k := k) (fun _ => 1) (fun _ _ => 1)

/-- Exact base count minus the third-mark debit plus the fourth-mark credit. -/
theorem obsSum_decomposition {lo : ℝ} (hlo : lo ≤ ordinary) (u : Finset ℕ → ℕ → ℝ)
    (hu : ∀ t ∈ highChoices N k, ∀ q ∈ band N lo ordinary, u t q ≤ size N q) :
    obsSum N k =
      (∑ t ∈ highChoices N k, restricted N lo (fun _ => 1) (modulus t)) -
      (∑ t ∈ highChoices N k, ∑ q ∈ band N lo ordinary,
        restricted N (u t q) (fun _ => 1) (modulus t * q)) +
      ∑ t ∈ highChoices N k, ∑ q ∈ band N lo ordinary,
        ∑ l ∈ band N (u t q) (size N q),
          restricted N (size N l) (fun _ => 1) (modulus t * q * l) := by
  simpa only [obsSum, one_mul] using weighted_decomposition (N := N) (k := k)
    (fun _ => 1) (fun _ _ => 1) (fun _ => lo) (fun _ _ => hlo) u hu

end Article169.S16
