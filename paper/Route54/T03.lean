import Route53.Ideal53
import Wider51

namespace Article169.T03
open Finset Sift Z07
open scoped Classical

/-- At the BV endpoint the only losses are prime divisors in the given class. -/
theorem pi_gap (N d : ℕ) :
    (piAP (N-2) d N : ℝ) - ap N (fun _ => 1) d =
      ((N.primeFactors.filter fun p => p ≤ N-2 ∧ p ≡ N [MOD d]).card : ℝ) := by
  have hs : pool N ⊆ (N-2).primesLE := by
    intro p hp
    obtain ⟨hp,hg,_⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, (mem_filter.mp hp).2⟩
  rw [piAP, ← sum_boole, ap, ← sum_sdiff_eq_sub hs, sum_boole]
  congr 2
  ext p
  simp only [mem_filter, mem_sdiff, Nat.mem_primesLE, pool, primes, mem_range,
    Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨⟨hle,hp⟩,hout⟩,hc⟩
    have h := hp.two_le
    exact ⟨⟨hp, Classical.byContradiction fun hd => hout ⟨⟨by omega,hp⟩,by omega,hd⟩, by omega⟩, hle, hc⟩
  · rintro ⟨⟨hp,hd,_⟩,hle,hc⟩
    exact ⟨⟨⟨hle,hp⟩,fun h => h.2.2 hd⟩,hc⟩

/-- The error is one-sided for every modulus, including zero. -/
theorem pi_bounds (N d : ℕ) :
    (piAP (N-2) d N : ℝ) - ap N (fun _ => 1) d ∈ Set.Icc 0 (Nat.log 2 N : ℝ) := by
  rw [pi_gap]
  refine ⟨by positivity, Nat.cast_le.mpr ((card_filter_le _ _).trans ?_)⟩
  by_cases hn : N = 0
  · simp [hn]
  exact Nat.le_log_of_pow_le (by decide)
    ((pow_card_le_prod N.primeFactors (fun p => p) 2
      (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd N)))

/-- In a lower estimate the pool restriction costs only the positive coefficients. -/
theorem signed_lower (N : ℕ) (s : Finset ℕ) (c : ℕ → ℝ) (M : ℝ)
    (hs : ∀ d ∈ s, 0 < d ∧ d.Coprime N) :
    -(∑ d ∈ s, |c d| * maxError (N-2) d M) -
        (∑ d ∈ s, max (c d) 0) * (Nat.log 2 N : ℝ) ≤
      ∑ d ∈ s, c d * (ap N (fun _ => 1) d - M / d.totient) := by
  rw [← sum_neg_distrib, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd',hc⟩ := hs d hd
  have he := pi_error_le_max hd' hc.symm (N-2) M
  have hm := mul_le_mul_of_nonneg_left he (abs_nonneg (c d))
  rw [← abs_mul] at hm
  obtain ⟨h₁,h₂⟩ := pi_bounds N d
  have hp := mul_le_mul (le_max_left (c d) 0) h₂ h₁ (le_max_right _ _)
  linarith only [(abs_le.mp hm).1, hp]

/-- Signed coefficients at the wider level. The inclusive endpoint is N. -/
theorem weighted_pool {N : ℕ} {s : Finset ℕ} {c : ℕ → ℝ}
    (hn : threshold ≤ N) (hs : s ⊆ Icc 1 (Wider51.capN N))
    (hc : ∀ d ∈ s, |c d| ≤ 54 * Weighted.tau d ^ 3) :
    ∑ d ∈ s, |c d| * |ap N (fun _ => 1) d - (piAP N d N : ℝ)| ≤
      3 * (H N / 10^150) := by
  have hl : 1 ≤ Real.log N := by linarith only [Sector.at_tower hn]
  have hm := Wider51.combined hn hs hc (fun _ => N) (fun _ => 0)
    (fun _ _ => Nat.cast_nonneg _)
  have hmass : (∑ d ∈ s, |c d|) * Real.log N ≤ H N / 10^150 :=
    (le_add_of_nonneg_left (sum_nonneg fun _ _ =>
      mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans hm
  calc
    _ ≤ ∑ d ∈ s, |c d| * (3 * Real.log N) := sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left ((abs_ap_sub_pi N d).trans (by linarith)) (abs_nonneg _)
    _ = 3 * ((∑ d ∈ s, |c d|) * Real.log N) := by rw [← sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by norm_num)

/-- An absolute transfer at N with arbitrary real main mass. -/
theorem weighted_bv {N : ℕ} {s : Finset ℕ} {c : ℕ → ℝ}
    (hn : threshold ≤ N) (hs : s ⊆ Icc 1 (Wider51.capN N))
    (hc : ∀ d ∈ s, |c d| ≤ 54 * Weighted.tau d ^ 3)
    (hr : ∀ d ∈ s, d.Coprime N) (M : ℝ) :
    |∑ d ∈ s, c d * (ap N (fun _ => 1) d - M / d.totient)| ≤
      (∑ d ∈ s, |c d| * maxError N d M) + 3 * (H N / 10^150) := by
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (add_le_add le_rfl (weighted_pool hn hs hc)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul, ← mul_add, add_comm]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le _ (piAP N d N : ℝ) _).trans
    (add_le_add le_rfl (pi_error_le_max (mem_Icc.mp (hs hd)).1 (hr d hd).symm N M)))
      (abs_nonneg _)

end Article169.T03
