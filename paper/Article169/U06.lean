import Article169.Joint

/-! Exact truncation by the number of sieve primes dividing each complement. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.U06
open Sift Bonferroni Joint

/-- Only entries dividing m consume depth. Repeated entries count separately. -/
theorem alt_atom (m : ℕ) (v : ℝ) (qs : List ℕ) (k : ℕ)
    (hk : qs.countP (fun q => decide (q ∣ m)) ≤ k) :
    alt qs k (atom m v) = avoid m qs v := by
  induction qs generalizing k with
  | nil => simp [alt, atom, avoid]
  | cons q qs ih =>
    cases k with
    | zero =>
      simp only [Nat.le_zero, List.countP_eq_length_filter, List.length_eq_zero_iff,
        List.filter_eq_nil_iff] at hk
      have h : ∀ r ∈ q :: qs, ¬ r ∣ m := by simpa using hk
      rw [alt, avoid, ite_eq_left h]
      simp [atom]
    | succ k =>
      rw [alt]
      by_cases h : q ∣ m
      · have ht : qs.countP (fun r => decide (r ∣ m)) ≤ k := by
          simpa [List.countP_cons, h] using hk
        have e : (fun ds => atom m v (q :: ds)) = atom m v := by
          funext ds
          simp [atom, h]
        rw [e, ih (k+1) (Nat.le_succ_of_le ht), ih k ht]
        simp [avoid, h]
      · have ht : qs.countP (fun r => decide (r ∣ m)) ≤ k+1 := by
          simpa [List.countP_cons, h] using hk
        have e : (fun ds => atom m v (q :: ds)) = fun _ => 0 := by
          funext ds
          simp [atom, h]
        rw [e, Bonferroni.zero, ih (k+1) ht]
        simp [avoid, h]

theorem saturation_of_hits (N : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime)
    (k : ℕ) (w : ℕ → ℝ) (hk : ∀ p ∈ pool N, (s.filter (fun q => q ∣ N-p)).card ≤ k) :
    approx N s k w = sumAP N s w := by
  rw [Bonferroni.eval _ _ hs, expand _ _ _ hs]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have h := s.nodup_toList.card_eq_countP (P := fun q => q ∣ N-p)
  rw [Finset.toList_toFinset] at h
  rw [alt_atom _ _ _ _ (h.ge.trans (hk p hp))]
  simp only [avoid, Finset.mem_toList, indicator, ite_mul, one_mul, zero_mul]

theorem hits_le (N : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime)
    (p : ℕ) (hp : p ∈ pool N) :
    (s.filter (fun q => q ∣ N-p)).card ≤ (N-p).primeFactors.card := by
  have hm := (Finset.mem_filter.mp hp).2.1
  apply Finset.card_le_card
  intro q hq
  obtain ⟨h, hd⟩ := Finset.mem_filter.mp hq
  exact Nat.mem_primeFactors.mpr ⟨hs q h, hd, by omega⟩

theorem factors_le_log (N p : ℕ) (hp : p ∈ pool N) :
    (N-p).primeFactors.card ≤ Nat.log 2 N := by
  have hm := (Finset.mem_filter.mp hp).2.1
  apply Nat.le_log_of_pow_le (by decide)
  exact (Finset.pow_card_le_prod (N-p).primeFactors (fun q => q) 2
    (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)).trans
    ((Nat.le_of_dvd (by omega : 0 < N-p) (Nat.prod_primeFactors_dvd (N-p))).trans
      (Nat.sub_le N p))

theorem lower_of_hits (N : ℕ) (c : ℝ) (k : ℕ) (w : ℕ → ℝ)
    (hk : ∀ p ∈ pool N, ((small N c).filter (fun q => q ∣ N-p)).card ≤ 2*k) :
    lower N c k w = sumAP N (small N c) w := by
  unfold lower
  rw [saturation_of_hits _ _ (is_prime N c) _ _ (fun p hp => Nat.le_succ_of_le (hk p hp)),
    saturation_of_hits _ _ (is_prime N c) _ _ hk]
  simp only [expand _ _ _ (is_prime N c), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [← mul_sub]
  congr 1
  grind

theorem lower_of_log (N : ℕ) (c : ℝ) (k : ℕ) (w : ℕ → ℝ)
    (hk : Nat.log 2 N ≤ 2*k) :
    lower N c k w = sumAP N (small N c) w :=
  lower_of_hits N c k w fun p hp =>
    (hits_le N _ (is_prime N c) p hp).trans ((factors_le_log N p hp).trans hk)

/-- Exact signed truncation for every N, cutoff and weight. -/
theorem lower_log (N : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    lower N c ((Nat.log 2 N + 1) / 2) w = sumAP N (small N c) w :=
  lower_of_log N c _ w (by omega)

theorem pooled_iff_of_hits (N : ℕ) (er : ℝ) (k : ℕ)
    (hk : ∀ p ∈ pool N, ((small N ordinary).filter (fun q => q ∣ N-p)).card ≤ 2*k) :
    Pooled N er ↔ (R-18*er)*H N ≤ lower N ordinary k (combined N) := by
  constructor
  · rintro ⟨j, hj⟩
    rw [lower_of_hits _ _ _ _ hk]
    exact hj.trans (lower_le _ _ _ _)
  · exact fun h => ⟨k, h⟩

/-- A uniform witness for the existential depth, without a lower bound on the sum. -/
theorem pooled_iff_log (N : ℕ) (er : ℝ) :
    Pooled N er ↔ (R-18*er)*H N ≤ lower N ordinary ((Nat.log 2 N + 1) / 2) (combined N) := by
  constructor
  · rintro ⟨k, hk⟩
    rw [lower_log]
    exact hk.trans (lower_le _ _ _ _)
  · exact fun h => ⟨_, h⟩

end Article169.U06
