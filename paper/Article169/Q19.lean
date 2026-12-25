import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.Q19
open Tables

theorem exists_prime_sq_dvd {m : ℕ} (_hm : 1 < m) (hs : ¬ Squarefree m) :
    ∃ r : ℕ, r.Prime ∧ r ^ 2 ∣ m := by
  by_contra h
  apply hs
  refine Nat.squarefree_iff_prime_squarefree.mpr fun r hr hd => ?_
  exact h ⟨r, hr, by simpa only [sq] using hd⟩

theorem prime_sq_bounds {N m r : ℕ} (hN : 4 ≤ N) (hm : rough N m)
    (hr : r.Prime) (hd : r ^ 2 ∣ m) :
    (N : ℝ) ^ (100 / 1149 : ℝ) ≤ r ∧ (r : ℝ) ≤ Real.sqrt m := by
  have hm0 : 0 < m := lt_trans Nat.zero_lt_one hm.1
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hrd : r ∣ m := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hd
  have hlog := hm.2 r (hr.mem_primeFactors hrd hm0.ne')
  constructor
  · rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hN1), mul_comm]
    apply (Real.exp_le_exp.mpr ((le_div_iff₀ (Real.log_pos hN1)).mp hlog)).trans
    exact (Real.exp_log (by exact_mod_cast hr.pos : (0 : ℝ) < r)).le
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.le_of_dvd hm0 hd

def exceptionalPrimes (N : ℕ) : Finset ℕ :=
  (primes N).filter fun r =>
    (N : ℝ) ^ (100 / 1149 : ℝ) ≤ r ∧ (r : ℝ) ≤ Real.sqrt N

theorem exists_exception {N m : ℕ} (hN : 4 ≤ N) (hlt : m < N)
    (hm : rough N m) (hs : ¬ Squarefree m) :
    ∃ r ∈ exceptionalPrimes N, r ^ 2 ∣ m := by
  obtain ⟨r, hr, hd⟩ := exists_prime_sq_dvd hm.1 hs
  obtain ⟨hlo, hhi⟩ := prime_sq_bounds hN hm hr hd
  have hrd : r ∣ m := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hd
  have hrN := lt_of_le_of_lt (Nat.le_of_dvd (lt_trans Nat.zero_lt_one hm.1) hrd) hlt
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hrN, hr⟩, hlo, hhi.trans (Real.sqrt_le_sqrt ?_)⟩, hd⟩
  exact_mod_cast hlt.le

theorem rough_cover {N : ℕ} (hN : 4 ≤ N) :
    ((Finset.range N).filter fun m => rough N m ∧ ¬ Squarefree m) ⊆
      (exceptionalPrimes N).biUnion (fun r =>
        (Finset.range N).filter fun m => 0 < m ∧ r ^ 2 ∣ m) := by
  intro m h
  obtain ⟨hlt, hm, hs⟩ := Finset.mem_filter.mp h
  obtain ⟨r, hr, hd⟩ := exists_exception hN (Finset.mem_range.mp hlt) hm hs
  exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr
    ⟨hlt, lt_trans Nat.zero_lt_one hm.1, hd⟩⟩

theorem loss_le_squarefree_add {N : ℕ} (hN : 4 ≤ N) :
    loss N (W N) ≤
      (∑ p ∈ (primes N).filter (fun p => ¬ Two (N-p) ∧ Squarefree (N-p)),
        max (W N (N-p)) 0) +
      ∑ r ∈ exceptionalPrimes N,
        ∑ p ∈ (primes N).filter (fun p => ¬ Two (N-p) ∧ r ^ 2 ∣ N-p),
          max (W N (N-p)) 0 := by
  unfold loss
  simp only [Finset.sum_filter]
  conv_rhs =>
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hterm : ∀ r ∈ exceptionalPrimes N,
      (0 : ℝ) ≤ if ¬ Two (N-p) ∧ r ^ 2 ∣ N-p then max (W N (N-p)) 0 else 0 := by
    intro r _
    split
    · exact le_max_right _ _
    · exact le_rfl
  have hsum := Finset.sum_nonneg hterm
  by_cases ht : ¬ Two (N-p)
  · rw [ite_eq_left ht]
    by_cases hs : Squarefree (N-p)
    · rw [ite_eq_left (And.intro ht hs)]
      exact le_add_of_nonneg_right hsum
    rw [ite_eq_right (fun h => hs h.2), zero_add]
    by_cases hm : rough N (N-p)
    · have hp0 := (Finset.mem_filter.mp hp).2.pos
      have hlt := Nat.sub_lt (show 0 < N by omega) hp0
      obtain ⟨r, hr, hd⟩ := exists_exception hN hlt hm hs
      have h := Finset.single_le_sum hterm hr
      rw [ite_eq_left (And.intro ht hd)] at h
      exact h
    · conv_lhs => rw [show W N (N-p) = 0 from ite_eq_right hm, max_self]
      exact hsum
  · rw [ite_eq_right ht, ite_eq_right (fun h => ht h.1), zero_add]
    exact hsum

end Article169.Q19
