import Article169.Credit

/-! Singleton debits as progressions with one prime omitted from the sieve. -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.Z08
open Finset Tables Sift V20 Joint

/-- The singleton kernel is defined even before the ordinary sieve. -/
def f (N p : ℕ) : ℝ :=
  match low N (N-p) with
  | [i] => debit i
  | _ => 0

theorem f_single {N p i : ℕ} (h : low N (N-p) = [i]) : f N p = debit i := by
  simp only [f, h]

theorem f_nonneg (N p : ℕ) : 0 ≤ f N p := by
  unfold f
  split
  · exact (debit_bounds _).1
  · exact le_rfl

/-- Only the marked prime must also clear the ordinary lower endpoint. -/
def marked (N : ℕ) :=
  (small N 0.2945).filter fun q : ℕ => ordinary ≤ Real.log q / Real.log N

/-- Erasing q allows every positive valuation of q, including powers q² and above. -/
def hit (N p q : ℕ) : Prop :=
  q ∣ N-p ∧ ∀ r ∈ (small N 0.2945).erase q, ¬r ∣ N-p

theorem mem_small_iff {N q : ℕ} (hn : 1 < N) :
    q ∈ small N 0.2945 ↔ q.Prime ∧ ¬q ∣ N ∧ (q : ℝ) < (N : ℝ) ^ (0.2945 : ℝ) := by
  have hN : 1 < (N : ℝ) := by exact_mod_cast hn
  have hpos := lt_trans zero_lt_one hN
  have he (hq : q.Prime) :
      Real.log q / Real.log N < 0.2945 ↔ (q : ℝ) < (N : ℝ) ^ (0.2945 : ℝ) := by
    rw [div_lt_iff₀ (Real.log_pos hN), ← Real.log_rpow hpos,
      Real.log_lt_log_iff (by exact_mod_cast hq.pos) (Real.rpow_pos_of_pos hpos _)]
  constructor
  · intro h
    obtain ⟨_, hl, hd⟩ := mem_filter.mp h
    have hq := is_prime _ _ _ h
    exact ⟨hq, hd, (he hq).mp hl⟩
  · rintro ⟨hq, hd, hl⟩
    have hlt : (q : ℝ) < N := hl.trans (by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num : (0.2945 : ℝ) < 1))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hlt), hq⟩,
      (he hq).mpr hl, hd⟩

theorem mem_marked_iff {N q : ℕ} (hn : 1 < N) :
    q ∈ marked N ↔ q.Prime ∧ ¬q ∣ N ∧ (N : ℝ) ^ ordinary ≤ q ∧
      (q : ℝ) < (N : ℝ) ^ (0.2945 : ℝ) := by
  have hN : 1 < (N : ℝ) := by exact_mod_cast hn
  have hpos := lt_trans zero_lt_one hN
  have he (hq : q.Prime) :
      ordinary ≤ Real.log q / Real.log N ↔ (N : ℝ) ^ ordinary ≤ q := by
    rw [le_div_iff₀ (Real.log_pos hN), ← Real.log_rpow hpos,
      Real.log_le_log_iff (Real.rpow_pos_of_pos hpos _) (by exact_mod_cast hq.pos)]
  rw [marked, mem_filter, mem_small_iff hn]
  exact ⟨fun ⟨⟨hq, hd, hu⟩, hl⟩ => ⟨hq, hd, (he hq).mp hl, hu⟩,
    fun ⟨hq, hd, hl, hu⟩ => ⟨⟨hq, hd, hu⟩, (he hq).mpr hl⟩⟩

theorem level_lt_iff (N q : ℕ) :
    level N q < 16 ↔ Real.log q / Real.log N < 0.2945 := by
  refine ⟨fun h => lt_of_not_ge fun h' => h.not_ge (level_ge h'), fun h => ?_⟩
  have ht : ∀ i ∈ Ico 15 24, (589 : ℚ) / 2000 ≤ edges.getD (i+1) 0 := by decide +kernel
  suffices level N q ≤ (range 15).card by simpa using Nat.lt_succ_of_le this
  apply card_le_card
  intro i hi
  obtain ⟨hi', he⟩ := mem_filter.mp hi
  apply mem_range.mpr
  by_contra! hl
  have hc := (Rat.cast_le (K := ℝ)).mpr (ht i (mem_Ico.mpr ⟨hl, mem_range.mp hi'⟩))
  push_cast at hc
  exact h.not_ge (le_trans (by norm_num) (hc.trans he))

/-- Deduplicate primes before mapping them to levels. Equal labels can occur twice. -/
private def factors (N m : ℕ) :=
  m.primeFactorsList.dedup.filter fun q => level N q < 16

private theorem mem_factors {N p q : ℕ} (hp : p ∈ pool N) :
    q ∈ factors N (N-p) ↔ q ∈ small N 0.2945 ∧ q ∣ N-p := by
  obtain ⟨h, hm, hnd⟩ := mem_filter.mp hp
  obtain ⟨hpN, hp'⟩ := mem_filter.mp h
  have hlt := mem_range.mp hpN
  simp only [factors, List.mem_filter, List.mem_dedup, decide_eq_true_eq,
    ← Nat.mem_primeFactors_iff_mem_primeFactorsList, level_lt_iff]
  constructor
  · rintro ⟨hq, hl⟩
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqN := (Nat.le_of_dvd (by omega : 0 < N-p) hd).trans_lt
      (Nat.sub_lt (by omega) hp'.pos)
    have hn : ¬q ∣ N := fun hdN =>
      hnd ((Q10.prime_eq_of_dvd_sub hlt.le hp' hpr hdN hd).symm ▸ hdN)
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqN, hpr⟩, hl, hn⟩, hd⟩
  · rintro ⟨hq, hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨is_prime _ _ _ hq, hd, by omega⟩, (mem_filter.mp hq).2.1⟩

private theorem factors_single {N p q : ℕ} (hp : p ∈ pool N) :
    factors N (N-p) = [q] ↔ q ∈ small N 0.2945 ∧ hit N p q := by
  constructor
  · intro e
    obtain ⟨hq, hd⟩ := (mem_factors (q := q) hp).mp (by rw [e]; simp)
    refine ⟨hq, hd, fun r hr h => ?_⟩
    obtain ⟨hne, hr'⟩ := mem_erase.mp hr
    have hm := (mem_factors hp).mpr ⟨hr', h⟩
    rw [e, List.mem_singleton] at hm
    exact hne hm
  · rintro ⟨hq, hd, hu⟩
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _) (by simp)).mpr
    intro r
    change r ∈ factors N (N-p) ↔ r ∈ [q]
    rw [mem_factors hp, List.mem_singleton]
    exact ⟨fun ⟨hr, h⟩ => by_contra fun hn => hu r (mem_erase.mpr ⟨hn, hr⟩) h,
      fun e => e.symm ▸ ⟨hq, hd⟩⟩

theorem low_single_iff {N p i : ℕ} (hp : p ∈ pool N) :
    low N (N-p) = [i] ↔ ∃ q ∈ small N 0.2945, hit N p q ∧ level N q = i := by
  have perm : (low N (N-p)).Perm ((factors N (N-p)).map (level N)) := by
    unfold low marks
    have h := (List.perm_insertionSort (· ≤ ·)
      ((N-p).primeFactorsList.dedup.map (level N))).filter (· < 16)
    rw [List.filter_map] at h
    exact h
  have he : low N (N-p) = [i] ↔ (factors N (N-p)).map (level N) = [i] := by
    constructor
    · intro h
      rw [h] at perm
      exact perm.symm.eq_singleton
    · intro h
      rw [h] at perm
      exact perm.eq_singleton
  simp only [he, List.map_eq_singleton_iff, factors_single hp, and_assoc]

theorem hit_unique {N p q r : ℕ} (hq : hit N p q)
    (hr : r ∈ small N 0.2945) (h : hit N p r) : r = q :=
  by_contra fun hn => hq.2 r (mem_erase.mpr ⟨hn, hr⟩) h.1

theorem rough_iff_marked {N p q : ℕ} (hp : p ∈ pool N) (hq : q ∈ small N 0.2945)
    (h : hit N p q) : rough N (N-p) ↔ q ∈ marked N := by
  rw [marked, mem_filter, and_iff_right hq]
  constructor
  · intro hr
    have hm := (mem_filter.mp hp).2.1
    exact hr.2 q (Nat.mem_primeFactors.mpr ⟨is_prime _ _ _ hq, h.1, by omega⟩)
  · intro hl
    apply (root_iff hp ordinary).mpr
    intro r hr
    obtain ⟨hr', hlt, hd⟩ := mem_filter.mp hr
    have hne : r ≠ q := fun e => (e ▸ hlt : Real.log q / Real.log N < ordinary).not_ge hl
    exact h.2 r (mem_erase.mpr ⟨hne, mem_filter.mpr
      ⟨hr', hlt.trans (by norm_num [ordinary]), hd⟩⟩)

/-- Each singleton survivor has exactly one preimage, regardless of the marked valuation. -/
theorem survivor_bij (N : ℕ) :
    Set.BijOn Prod.fst {z : ℕ × ℕ | z.1 ∈ pool N ∧ z.2 ∈ marked N ∧ hit N z.1 z.2}
      {p | p ∈ survivors N ∧ (low N (N-p)).length = 1} := by
  refine Set.BijOn.mk ?_ ?_ ?_
  · rintro ⟨p, q⟩ ⟨hp, hq, h⟩
    have hq' := (mem_filter.mp hq).1
    exact ⟨mem_filter.mpr ⟨hp, (rough_iff_marked hp hq' h).mpr hq⟩,
      List.length_eq_one_iff.mpr ⟨_, (low_single_iff hp).mpr ⟨q, hq', h, rfl⟩⟩⟩
  · rintro ⟨p, q⟩ ⟨_, _, h⟩ ⟨p', r⟩ ⟨_, hr, h'⟩ e
    change p = p' at e
    subst p'
    exact Prod.ext rfl (hit_unique h (mem_filter.mp hr).1 h').symm
  · rintro p ⟨hs, hl⟩
    obtain ⟨hp, hr⟩ := mem_filter.mp hs
    obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨q, hq, h, _⟩ := (low_single_iff hp).mp hi
    exact ⟨(p, q), ⟨hp, (rough_iff_marked hp hq h).mp hr, h⟩, rfl⟩

/-- The unique low prime can be recovered even before imposing roughness. -/
theorem f_eq {N p : ℕ} (hp : p ∈ pool N) :
    f N p = ∑ q ∈ small N 0.2945, if hit N p q then debit (level N q) else 0 := by
  by_cases he : ∃ q ∈ small N 0.2945, hit N p q
  · obtain ⟨q, hq, h⟩ := he
    have hl : low N (N-p) = [level N q] := (low_single_iff hp).mpr ⟨q, hq, h, rfl⟩
    rw [f_single hl, sum_eq_single_of_mem q hq, ite_eq_left h]
    exact fun r hr hn => ite_eq_right fun h' => hn (hit_unique h hr h')
  · rw [sum_eq_zero (fun q hq => ite_eq_right (fun h => he ⟨q, hq, h⟩))]
    unfold f
    split
    · rename_i i hi
      obtain ⟨q, hq, h, _⟩ := (low_single_iff hp).mp hi
      exact (he ⟨q, hq, h⟩).elim
    · rfl

/-- The progression of modulus q is sieved by all other primes below the cutoff
that do not divide N. -/
def markedAP (N q : ℕ) : ℝ :=
  sumAP N ((small N 0.2945).erase q) (fun p => if q ∣ N-p then 1 else 0)

theorem markedAP_eq (N q : ℕ) :
    markedAP N q = ∑ p ∈ pool N, if hit N p q then (1 : ℝ) else 0 := by
  rw [markedAP, expand _ _ _ (fun r hr => is_prime N _ r (mem_erase.mp hr).2)]
  refine sum_congr rfl fun p _ => ?_
  by_cases hd : q ∣ N-p <;> simp [hit, hd, indicator]

/-- All inner APs have unit weight. The marked prime occurs once in the modulus. -/
theorem markedAP_expansion {N q : ℕ} (hq : q ∈ small N 0.2945) :
    markedAP N q = ∑ t ∈ ((small N 0.2945).erase q).powerset,
      (-1 : ℝ)^t.card * ap N (fun _ => 1) (q * modulus t) := by
  unfold markedAP sumAP
  refine sum_congr rfl fun t ht => congrArg (_ * ·) ?_
  have hs := mem_powerset.mp ht
  have hc : q.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
    obtain ⟨hne, hr'⟩ := mem_erase.mp (hs hr)
    exact (Nat.coprime_primes (is_prime _ _ _ hq) (is_prime _ _ _ hr')).mpr hne.symm
  refine sum_congr rfl fun p hp => ?_
  have hl := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hd : q * modulus t ∣ N-p ↔ modulus t ∣ N-p ∧ q ∣ N-p :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_left _ _) h, dvd_trans (dvd_mul_right _ _) h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.2 h.1⟩
  simp only [← Q10.dvd_sub_iff_modEq hl.le, hd]
  by_cases h : modulus t ∣ N-p <;> simp [h]

theorem markedAP_nonneg (N q : ℕ) : 0 ≤ markedAP N q := by
  rw [markedAP_eq, sum_boole]
  positivity

/-- Total debit over a chosen set of possible marks. -/
def cost (N : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ q ∈ s, debit (level N q) * markedAP N q

private theorem cost_eq (N : ℕ) (s : Finset ℕ) :
    cost N s = ∑ p ∈ pool N, ∑ q ∈ s, if hit N p q then debit (level N q) else 0 := by
  simp only [cost, markedAP_eq, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]

theorem pool_eq (N : ℕ) : ∑ p ∈ pool N, f N p = cost N (small N 0.2945) := by
  rw [cost_eq]
  exact sum_congr rfl fun _ hp => f_eq hp

theorem singleCost_eq_f (N : ℕ) : singleCost N = ∑ p ∈ survivors N, f N p := by
  have he : singleCost N = ∑ p ∈ survivors N,
      ∑ i ∈ range 16, if low N (N-p) = [i] then debit i else 0 := by
    rw [sum_comm]
    unfold singleCost
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [he]
  refine sum_congr rfl fun p _ => ?_
  unfold f
  match h : low N (N-p) with
  | [] => simp
  | [i] =>
    have hi : i ∈ low N (N-p) := by rw [h]; simp
    have hlt : i < 16 := of_decide_eq_true (List.mem_filter.mp hi).2
    simp [hlt]
  | _ :: _ :: _ => simp

theorem sift_f (N : ℕ) : sumAP N (small N ordinary) (f N) = singleCost N := by
  rw [singleCost_eq_f, survivors, sum_filter, expand _ _ _ (is_prime N ordinary)]
  refine sum_congr rfl fun p hp => ?_
  have hr : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
  simp only [indicator, ← hr, ite_mul, one_mul, zero_mul]

/-- The ordinary sieve removes precisely the marks below the ordinary endpoint. -/
theorem singleCost_eq (N : ℕ) : singleCost N = cost N (marked N) := by
  rw [singleCost_eq_f, survivors, sum_filter, cost_eq]
  refine sum_congr rfl fun p hp => ?_
  rw [f_eq hp, marked, sum_filter]
  have hi := sum_ite_irrel (rough N (N-p)) (small N 0.2945)
    (fun q => if hit N p q then debit (level N q) else 0) (fun _ => 0)
  rw [sum_const_zero] at hi
  rw [← hi]
  refine sum_congr rfl fun q hq => ?_
  by_cases h : hit N p q
  · rw [rough_iff_marked hp hq h, marked, mem_filter, and_iff_right hq]
  · simp [h]

/-- Any per-prime upper sieve for the marked APs gives a singleton upper bound. -/
theorem singleCost_le (N : ℕ) (B : ℕ → ℝ) (hB : ∀ q ∈ marked N, markedAP N q ≤ B q) :
    singleCost N ≤ ∑ q ∈ marked N, debit (level N q) * B q := by
  rw [singleCost_eq]
  exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hB q hq) (debit_bounds _).1

theorem singleCost_le_all (N : ℕ) :
    singleCost N ≤ ∑ q ∈ small N 0.2945, debit (level N q) * markedAP N q := by
  rw [singleCost_eq]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
    mul_nonneg (debit_bounds _).1 (markedAP_nonneg N q)

/-- Equivalently, keep the sieve indicator as the weight on the progression modulo q. -/
theorem markedAP_as_ap (N q : ℕ) :
    markedAP N q = ap N (fun p => indicator ((small N 0.2945).erase q) (N-p)) q := by
  rw [markedAP_eq, ap]
  refine sum_congr rfl fun p hp => ?_
  have hl := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  simp only [← Q10.dvd_sub_iff_modEq hl.le]
  by_cases h : q ∣ N-p <;> simp [hit, h, indicator]

theorem singleCost_eq_ap (N : ℕ) :
    singleCost N = ∑ q ∈ marked N, debit (level N q) *
      ap N (fun p => indicator ((small N 0.2945).erase q) (N-p)) q := by
  simp only [singleCost_eq, cost, markedAP_as_ap]

/-- Restore only the singleton debit before estimating the signed sieve errors. -/
def compensated (N p : ℕ) : ℝ := combined N p + f N p

theorem compensated_eq (N p : ℕ) :
    compensated N p = 18 +
      if 2 ≤ (low N (N-p)).length then U04.correction N p else 0 := by
  rw [compensated, U04.combined_eq]
  unfold f
  match h : low N (N-p) with
  | [] => simp [correction_nil h]
  | [i] => simp [correction_single h]
  | _ :: _ :: _ => simp

/-- All other signed corrections are retained, including positive ones. -/
theorem signed_eq (N : ℕ) :
    sumAP N (small N ordinary) (combined N) =
      sumAP N (small N ordinary) (compensated N) - cost N (marked N) := by
  rw [← singleCost_eq, ← sift_f, eq_sub_iff_add_eq]
  simp only [expand _ _ _ (is_prime N ordinary), compensated, mul_add, sum_add_distrib]

theorem pooled_iff (N : ℕ) (er : ℝ) :
    Pooled N er ↔ (R - 18 * er) * H N + cost N (marked N) ≤
      sumAP N (small N ordinary) (compensated N) := by
  rw [Joint.pooled_iff N er 0, ← euler, signed_eq, le_sub_iff_add_le]

def main (N : ℕ) : ℝ :=
  (∑ p ∈ pool N, compensated N p) * Q11.density (small N ordinary) -
    Credit.envelope N (compensated N)

theorem signed_lower {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    main N - cost N (marked N) ≤ sumAP N (small N ordinary) (combined N) := by
  rw [signed_eq]
  exact sub_le_sub (Credit.sift_lower hn he (compensated N)) le_rfl

theorem pooled {N : ℕ} (hn : threshold ≤ N) (he : Even N) {er : ℝ}
    (B : ℕ → ℝ) (hB : ∀ q ∈ marked N, markedAP N q ≤ B q)
    (h : (R - 18 * er) * H N + (∑ q ∈ marked N, debit (level N q) * B q) ≤ main N) :
    Pooled N er := by
  apply (pooled_iff N er).mpr
  rw [← singleCost_eq]
  exact (add_le_add le_rfl (singleCost_le N B hB)).trans
    (h.trans (Credit.sift_lower hn he (compensated N)))

end Article169.Z08
