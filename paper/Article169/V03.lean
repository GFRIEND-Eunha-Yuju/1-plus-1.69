import Article169.Stops

/-! Square divisors in marked progressions of the pooled sieve. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.V03
open Finset Tables Sift

/-- Telescope along the selected integers, allowing gaps between them. -/
theorem reciprocal_square_tail (S : Finset ℕ) {y : ℕ} (hy : 0 < y)
    (hS : ∀ q ∈ S, y < q) :
    ∑ q ∈ S, 1 / (q : ℝ)^2 ≤ 1 / (y : ℝ) := by
  induction S using Finset.induction_on_min generalizing y with
  | empty => rw [sum_empty]; positivity
  | @insert q S h ih =>
    have hq := hS q (mem_insert_self q S)
    have hp : 0 < q := hy.trans hq
    have hg : (y : ℝ) + 1 ≤ q := by exact_mod_cast hq
    have step : 1 / (q : ℝ)^2 ≤ 1 / (y : ℝ) - 1 / (q : ℝ) := by
      field_simp
      nlinarith
    rw [sum_insert (fun he => lt_irrefl q (h q he))]
    exact (add_le_add step (ih hp h)).trans_eq (sub_add_cancel _ _)

/-- Each square modulus costs at most N/q², with no endpoint term. -/
theorem ap_square_tail (N : ℕ) (S : Finset ℕ) {y : ℕ} (hy : 0 < y)
    (hS : ∀ q ∈ S, y < q) :
    ∑ q ∈ S, ap N (fun _ => 1) (q^2) ≤ (N : ℝ) / y := by
  calc
    _ ≤ ∑ q ∈ S, (N : ℝ) * (1 / (q : ℝ)^2) := by
      refine sum_le_sum fun q hq => ?_
      simpa only [Nat.cast_pow, ← mul_div_assoc, mul_one] using
        U03.ap_one_le N (pow_pos (hy.trans (hS q hq)) 2)
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_one_div (N : ℝ)]
      exact mul_le_mul_of_nonneg_left (reciprocal_square_tail S hy hS) (Nat.cast_nonneg _)

private theorem pool_lt {N p : ℕ} (hp : p ∈ pool N) : p < N :=
  mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1

/-- A marker is repeated precisely when it still divides the quotient. -/
theorem repeat_eq (N q : ℕ) (hq : 0 < q) :
    ap N (fun _ => 1) q - ap N (fun p => if q ∣ (N-p)/q then 0 else 1) q =
      ap N (fun _ => 1) (q^2) := by
  unfold ap
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  simp only [← Q10.dvd_sub_iff_modEq (pool_lt hp).le, sq]
  by_cases hd : q ∣ N-p
  · have e : q * q ∣ N-p ↔ q ∣ (N-p)/q := by
      conv_lhs => rhs; rw [← Nat.mul_div_cancel' hd]
      exact Nat.mul_dvd_mul_iff_left hq
    simp only [e, ite_eq_left hd]
    split <;> simp
  · have h2 : ¬ q * q ∣ N-p := fun h => hd (dvd_trans (dvd_mul_right _ _) h)
    simp [hd, h2]

/-- The total loss from deleting each marker's own repetitions. -/
theorem selected_repeat_correction (N : ℕ) (S : Finset ℕ) {y : ℕ} (hy : 0 < y)
    (hS : ∀ q ∈ S, y < q) :
    (∑ q ∈ S, ap N (fun _ => 1) q) -
      (∑ q ∈ S, ap N (fun p => if q ∣ (N-p)/q then 0 else 1) q) ≤ (N : ℝ) / y := by
  rw [← sum_sub_distrib]
  exact (sum_congr rfl (fun q hq => repeat_eq N q (hy.trans (hS q hq)))).le.trans
    (ap_square_tail N S hy hS)

/-- Charge every discarded complement once per dividing marker. The square
witness need not be a marker, and different witnesses may overlap. -/
theorem marked_discard_le (N : ℕ) (S T : Finset ℕ) (bad : ℕ → Prop) [DecidablePred bad]
    {y k : ℕ} (hy : 0 < y) (hT : ∀ r ∈ T, y < r)
    (cover : ∀ p ∈ pool N, bad p → ∃ r ∈ T, r^2 ∣ N-p)
    (hits : ∀ p ∈ pool N, bad p → (S.filter fun q => q ∣ N-p).card ≤ k) :
    ∑ q ∈ S, ap N (fun p => if bad p then 1 else 0) q ≤
      (k : ℝ) * ((N : ℝ) / y) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ap_square_tail N T hy hT)
    (Nat.cast_nonneg k))
  unfold ap
  rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  simp only [← Q10.dvd_sub_iff_modEq (pool_lt hp).le, sum_boole]
  by_cases hb : bad p
  · obtain ⟨r, hr, hd⟩ := cover p hp hb
    have hc := card_pos.mpr (show (T.filter fun t => t^2 ∣ N-p).Nonempty from
      ⟨r, mem_filter.mpr ⟨hr, hd⟩⟩)
    simp only [ite_eq_left hb, sum_boole]
    exact (Nat.cast_le.mpr (hits p hp hb)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hc))
  · simp only [ite_eq_right hb, ite_self, sum_const_zero]
    positivity

/-- Before sifting, all large square divisors together cost at most
one square tail per possible distinct prime factor. -/
theorem marked_large_square_tail (N : ℕ) (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime)
    {y : ℕ} (hy : 0 < y) :
    ∑ q ∈ S, ap N (fun p => if ∃ r : ℕ, y < r ∧ r^2 ∣ N-p then 1 else 0) q ≤
      (Nat.log 2 N : ℝ) * ((N : ℝ) / y) := by
  apply marked_discard_le N S (Ioc y N)
    (fun p => ∃ r : ℕ, y < r ∧ r^2 ∣ N-p) hy (fun _ h => (mem_Ioc.mp h).1)
  · rintro p hp ⟨r, hr, hd⟩
    have hpos := Nat.sub_pos_of_lt (pool_lt hp)
    have hdiv := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hd
    exact ⟨r, mem_Ioc.mpr ⟨hr, (Nat.le_of_dvd hpos hdiv).trans (Nat.sub_le N p)⟩, hd⟩
  · exact fun p hp _ => (U06.hits_le N S hs p hp).trans (U06.factors_le_log N p hp)

/-- At least one of the eleven possible prime factors is a repetition. -/
theorem rough_distinct_le {N m : ℕ} (hn : 4 ≤ N) (hm : m < N)
    (hr : rough N m) (hb : ¬ Squarefree m) : m.primeFactors.card ≤ 10 := by
  have hlt : m.primeFactors.card < m.primeFactorsList.length := by
    refine lt_of_le_of_ne (List.toFinset_card_le _) fun he => hb ?_
    apply (Nat.squarefree_iff_nodup_primeFactorsList (ne_of_gt (zero_lt_one.trans hr.1))).mpr
    exact (Multiset.toFinset_card_eq_card_iff_nodup
      (m := (m.primeFactorsList : Multiset ℕ))).mp he
  exact Nat.le_of_lt_succ (hlt.trans_le (Q05.rough_length hn hm hr))

/-- All nonsquarefree rough complements, counted with every selected
prime marker, including markers different from the repeated prime. -/
theorem rough_marked_tail {N y : ℕ} (hN : 4 ≤ N) (hy : 0 < y)
    (hcut : (y : ℝ) < (N : ℝ) ^ (100/1149 : ℝ))
    (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ S, ap N (fun p => if rough N (N-p) ∧ ¬ Squarefree (N-p) then 1 else 0) q ≤
      10 * ((N : ℝ) / y) := by
  have hlt (p : ℕ) (hp : p ∈ pool N) : N-p < N :=
    Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 4) hN) (mem_filter.mp (mem_filter.mp hp).1).2.pos
  have hT (r : ℕ) (hr : r ∈ Q19.exceptionalPrimes N) : y < r :=
    Nat.cast_lt.mp (hcut.trans_le (mem_filter.mp hr).2.1)
  have h := marked_discard_le N S (Q19.exceptionalPrimes N)
    (fun p => rough N (N-p) ∧ ¬ Squarefree (N-p)) (k := 10) hy hT
    (fun p hp hb => Q19.exists_exception hN (hlt p hp) hb.1 hb.2)
    (fun p hp hb => (U06.hits_le N S hs p hp).trans
      (rough_distinct_le hN (hlt p hp) hb.1 hb.2))
  simpa only [Nat.cast_ofNat] using h

/-- The project cutoff absorbs all prime-marker multiplicities. -/
theorem rough_marked_discard_le {N : ℕ} (hn : threshold ≤ N)
    (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ S, ap N (fun p => if rough N (N-p) ∧ ¬ Squarefree (N-p) then 1 else 0) q ≤
      H N / 10^149 := by
  obtain ⟨hy, hcut, ht⟩ := Exceptions.cutoff_spec hn
  refine (rough_marked_tail (tower_facts.2.1.trans hn) hy hcut S hs).trans ?_
  linarith only [ht]

/-- Total change in the sifted marked progressions under a squarefree restriction. -/
theorem sifted_marker_correction {N : ℕ} (hn : threshold ≤ N)
    (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    (∑ q ∈ S, ap N (fun p => indicator (small N ordinary) (N-p)) q) -
      (∑ q ∈ S, ap N (fun p => if Squarefree (N-p) then
        indicator (small N ordinary) (N-p) else 0) q) ≤ H N / 10^149 := by
  refine le_trans ?_ (rough_marked_discard_le hn S hs)
  rw [← sum_sub_distrib]
  refine le_of_eq (sum_congr rfl fun q _ => ?_)
  unfold ap
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have he : rough N (N-p) ↔ ∀ r ∈ small N ordinary, ¬ r ∣ N-p := root_iff hp ordinary
  simp only [indicator, ← he]
  by_cases h : Squarefree (N-p) <;> simp [h]

/-- A lower bound on the squarefree pool suffices with the indicated reserve.
Here each complement carries a single signed weight. -/
theorem pooled_of_squarefree {N : ℕ} (hn : threshold ≤ N) {er : ℝ}
    (h : (R - 18*er)*H N + H N / 10^143 ≤
      ∑ p ∈ (pool N).filter (fun p => Squarefree (N-p)), W N (N-p)) :
    Joint.Pooled N er := by
  rw [Joint.pooled_iff N er 0, ← euler, Joint.on_pool]
  let s := (pool N).filter fun p => Squarefree (N-p)
  have hs : s ⊆ pool N := filter_subset _ _
  have bound : |(∑ p ∈ pool N, W N (N-p)) - ∑ p ∈ s, W N (N-p)| ≤
      H N / 10^143 := by
    rw [← sum_sdiff_eq_sub hs]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ pool N \ s, if p ∈ Exceptions.squares N then (10 : ℝ)^7 else 0 := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp, hps⟩ := mem_sdiff.mp hp
        have hp' := (mem_filter.mp hp).1
        by_cases hr : rough N (N-p)
        · have he : p ∈ Exceptions.squares N :=
            mem_filter.mpr ⟨hp', hr, fun hf => hps (mem_filter.mpr ⟨hp, hf⟩)⟩
          rw [ite_eq_left he]
          exact Joint.abs_weight (tower_facts.2.1.trans hn) hp'
        · rw [W, ite_eq_right hr, abs_zero]
          split <;> norm_num
      _ ≤ _ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have ht : ((pool N \ s).filter fun p => p ∈ Exceptions.squares N) ⊆
            Exceptions.squares N := fun _ hp => (mem_filter.mp hp).2
        have hc := (Nat.cast_le.mpr (card_le_card ht)).trans (Exceptions.square_bound hn)
        linarith only [hc]
  change (R - 18*er)*H N + H N / 10^143 ≤ ∑ p ∈ s, W N (N-p) at h
  linarith only [h, (abs_le.mp bound).1]

end Article169.V03
