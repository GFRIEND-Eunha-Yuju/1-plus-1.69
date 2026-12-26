import Article169.X11
import Article169.Credit

/-! A descending odd sieve with a moving pair cutoff and one distribution error. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Z11
open Finset Sift

/-- Before taking a pair starting at q, reserve room for q and any later r ≤ q.
Equality at the integer threshold permits descent. -/
def sliding (D : ℕ) : List ℕ → Finset ℕ → Finset (Finset ℕ)
  | [], a => {a}
  | q :: qs, a =>
    if a.card % 2 = 1 ∧ D / q ^ 2 < modulus a then {a}
    else sliding D qs a ∪ sliding D qs (insert q a)

/-- The product alone recovers the selected primes. Test all candidates below them. -/
def pairCut (D : ℕ) (s : Finset ℕ) (_ d : ℕ) : Prop :=
  ∃ r ∈ s, (∀ p ∈ d.primeFactors, r < p) ∧ D < d * r ^ 2

variable {D N : ℕ} {qs : List ℕ} {a t s : Finset ℕ}

/-- At an odd prefix, any candidate that would force a cut is still unprocessed.
Skipping a passing head preserves this fact and taking it starts a new prefix. -/
private theorem encode (D : ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    (ho : qs.Pairwise (· > ·)) (hs : ∀ q ∈ qs, q ∈ s)
    (htail : ∀ q ∈ qs, ∀ r ∈ s, r < q → r ∈ qs)
    (ha : a ⊆ s) (hsep : ∀ q ∈ qs, ∀ p ∈ a, q < p)
    (hlive : a.card % 2 = 1 → ∀ r ∈ s, (∀ p ∈ a, r < p) →
      D < modulus a * r ^ 2 → r ∈ qs) :
    sliding D qs a = U08.trie 1 (pairCut D s) qs a := by
  induction qs generalizing a with
  | nil => rw [sliding, U08.trie]
  | cons q qs ih =>
    obtain ⟨hq, ho'⟩ := List.pairwise_cons.mp ho
    have hqs := hs q List.mem_cons_self
    have hpos := (hp q hqs).pos
    have hfac : (modulus a).primeFactors = a :=
      Nat.primeFactors_prod (fun p h => hp p (ha h))
    have test : (a.card % 2 = 1 ∧ D / q ^ 2 < modulus a) ↔
        (a.card % 2 = 1 ∧ pairCut D s a.card (modulus a)) := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hpos 2), pairCut, hfac]
      constructor
      · exact fun ⟨he, hd⟩ => ⟨he, q, hqs, hsep q List.mem_cons_self, hd⟩
      · rintro ⟨he, r, hr, hrp, hd⟩
        have hrq : r ≤ q := (List.mem_cons.mp (hlive he r hr hrp hd)).elim
          (fun e => e.le) (fun h => (hq r h).le)
        exact ⟨he, hd.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrq 2))⟩
    rw [sliding, U08.trie]
    by_cases stop : a.card % 2 = 1 ∧ pairCut D s a.card (modulus a)
    · rw [ite_eq_left (test.mpr stop), ite_eq_left stop]
    rw [ite_eq_right (mt test.mp stop), ite_eq_right stop]
    have below (r : ℕ) (hr : r ∈ s) (h : r < q) : r ∈ qs :=
      (List.mem_cons.mp (htail q List.mem_cons_self r hr h)).resolve_left h.ne
    have tail : ∀ p ∈ qs, ∀ r ∈ s, r < p → r ∈ qs :=
      fun p h r hr hrp => below r hr (hrp.trans (hq p h))
    have sub : ∀ p ∈ qs, p ∈ s := fun p h => hs p (List.mem_cons_of_mem _ h)
    have sep : ∀ p ∈ qs, ∀ r ∈ a, p < r :=
      fun p h => hsep p (List.mem_cons_of_mem _ h)
    refine congrArg₂ (· ∪ ·) (ih ho' sub tail ha sep ?_)
      (ih ho' sub tail (insert_subset hqs ha) ?_ ?_)
    · intro he r hr hrp hd
      exact (stop ⟨he, r, hr, by rwa [hfac], hd⟩).elim
    · intro p h r hr
      rcases mem_insert.mp hr with rfl | h'
      · exact hq p h
      · exact sep p h r h'
    · intro _ r hr hrp _
      exact below r hr (hrp q (mem_insert_self q a))

/-- The head-dependent recursion is exactly an odd U08 trie on descending primes. -/
theorem sliding_eq_trie (D : ℕ) (ho : qs.Pairwise (· > ·))
    (hp : ∀ p ∈ qs, Nat.Prime p) :
    sliding D qs ∅ = U08.trie 1 (pairCut D qs.toFinset) qs ∅ :=
  encode D (fun p h => hp p (List.mem_toFinset.mp h)) ho
    (fun _ h => List.mem_toFinset.mpr h) (fun _ _ _ h _ => List.mem_toFinset.mp h)
    (empty_subset _) (by simp) (by simp)

/-- At even depth there is room for one more prime from the remaining list. -/
private theorem prefix_support (ho : qs.Pairwise (· > ·)) (hp : ∀ q ∈ qs, 0 < q)
    (ha : modulus a ≤ D) (he : a.card % 2 = 0 → ∀ q ∈ qs, modulus a * q ≤ D)
    (ht : t ∈ sliding D qs a) : modulus t ≤ D := by
  induction qs generalizing a with
  | nil => rw [sliding, mem_singleton] at ht; exact ht.symm ▸ ha
  | cons q qs ih =>
    obtain ⟨hq, ho'⟩ := List.pairwise_cons.mp ho
    have hpos := hp q List.mem_cons_self
    have hp' : ∀ r ∈ qs, 0 < r := fun r h => hp r (List.mem_cons_of_mem _ h)
    have skip := ih ho' hp' ha (fun h r hr => he h r (List.mem_cons_of_mem _ hr))
    rw [sliding] at ht
    split at ht
    · rw [mem_singleton.mp ht]
      exact ha
    rename_i pass
    rcases mem_union.mp ht with h | h
    · exact skip h
    by_cases hmem : q ∈ a
    · rw [insert_eq_of_mem hmem] at h
      exact skip h
    have pair (hodd : a.card % 2 = 1) : modulus a * q * q ≤ D := by
      rw [mul_assoc, ← sq]
      exact (Nat.le_div_iff_mul_le (pow_pos hpos 2)).mp
        (not_lt.mp fun hcut => pass ⟨hodd, hcut⟩)
    have prod : modulus (insert q a) = modulus a * q := by
      rw [mul_comm]
      exact prod_insert hmem
    refine ih ho' hp' ?_ ?_ h
    · rw [prod]
      by_cases hodd : a.card % 2 = 1
      · exact (Nat.le_mul_of_pos_right _ hpos).trans (pair hodd)
      exact he (by omega) q List.mem_cons_self
    · intro hzero r hr
      rw [card_insert_of_notMem hmem] at hzero
      rw [prod]
      exact (Nat.mul_le_mul_left _ (hq r hr).le).trans (pair (by omega))

theorem sliding_support (hD : 0 < D) (ho : qs.Pairwise (· > ·))
    (hp : ∀ q ∈ qs, Nat.Prime q) (hle : ∀ q ∈ qs, q ≤ D)
    (ht : t ∈ sliding D qs ∅) : modulus t ≤ D :=
  prefix_support ho (fun q h => (hp q h).pos) (by simpa [modulus] using (show 1 ≤ D from hD))
    (fun _ q h => by simpa [modulus] using hle q h) ht

/-- Evaluate the progression sum in the order used by the trie. -/
theorem trie_value (N b : ℕ) (qs : List ℕ) (cut : ℕ → ℕ → Prop) (w : ℕ → ℝ) :
    V11.restrictedValue N (U08.trie b cut qs ∅) w =
      ∑ p ∈ pool N, U08.sieve b cut qs (N - p) * w p := by
  unfold V11.restrictedValue U08.sieve
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [ap, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hl := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  simp only [Q10.dvd_sub_iff_modEq hl.le]
  split <;> simp

/-- Either parity and arbitrary real weights have unit absolute error coefficient.
No order assumption is needed once the product support is known. -/
theorem trie_error_le {b : ℕ} {cut : ℕ → ℕ → Prop}
    (hp : ∀ q ∈ qs, Nat.Prime q) (hc : ∀ q ∈ qs, ¬ q ∣ N)
    (hd : ∀ t ∈ U08.trie b cut qs ∅, modulus t ≤ D) (w : ℕ → ℝ) (M : ℝ) :
    |V11.restrictedValue N (U08.trie b cut qs ∅) w - M * V11.density (U08.trie b cut qs ∅)| ≤
      V11.l1 N D w M := by
  let T := U08.trie b cut qs ∅
  have sub (t : Finset ℕ) (ht : t ∈ T) : t ⊆ qs.toFinset := by
    simpa using (U08.support b cut ht).2
  have prime (t : Finset ℕ) (ht : t ∈ T) (p : ℕ) (h : p ∈ t) :=
    hp p (List.mem_toFinset.mp (sub t ht h))
  have cop (t : Finset ℕ) (ht : t ∈ T) : N.Coprime (modulus t) := by
    unfold modulus
    refine Nat.coprime_prod_right_iff.mpr fun p h => ?_
    exact ((prime t ht p h).coprime_iff_not_dvd.mpr
      (hc p (List.mem_toFinset.mp (sub t ht h)))).symm
  exact (V11.restricted_error_le_cost N T w M).trans (V11.retained_l1_le w M prime cop hd)

/-- Any order and odd stopping rule suffice for a nonnegative weight on the pool.
The level controls only the retained products. -/
theorem trie_lower (cut : ℕ → ℕ → Prop) (hn : qs.Nodup)
    (hp : ∀ q ∈ qs, Nat.Prime q) (hc : ∀ q ∈ qs, ¬ q ∣ N)
    (hd : ∀ t ∈ U08.trie 1 cut qs ∅, modulus t ≤ D)
    (w : ℕ → ℝ) (M : ℝ) (hw : ∀ p ∈ pool N, 0 ≤ w p) :
    M * V11.density (U08.trie 1 cut qs ∅) - V11.l1 N D w M ≤
      sumAP N qs.toFinset w := by
  refine le_trans (b := V11.restrictedValue N (U08.trie 1 cut qs ∅) w) ?_ ?_
  · linarith only [(abs_le.mp (trie_error_le hp hc hd w M)).1]
  rw [trie_value, expand _ _ _ (fun p h => hp p (List.mem_toFinset.mp h))]
  exact sum_le_sum fun p h => mul_le_mul_of_nonneg_right
    (U08.odd_lower cut qs hn hp (N - p)) (hw p h)

/-- Descending primes need only fit individually at the root. -/
theorem sliding_lower (hD : 0 < D) (ho : qs.Pairwise (· > ·))
    (hp : ∀ q ∈ qs, Nat.Prime q) (hc : ∀ q ∈ qs, ¬ q ∣ N)
    (hle : ∀ q ∈ qs, q ≤ D) (w : ℕ → ℝ) (M : ℝ) (hw : ∀ p ∈ pool N, 0 ≤ w p) :
    M * V11.density (sliding D qs ∅) - V11.l1 N D w M ≤ sumAP N qs.toFinset w := by
  rw [sliding_eq_trie D ho hp]
  refine trie_lower _ ho.nodup hp hc ?_ w M hw
  rw [← sliding_eq_trie D ho hp]
  exact fun _ h => sliding_support hD ho hp hle h

/-- Both the cutoff and the distribution sum use the same floored level. -/
def level (N : ℕ) := X11.floorPow N (49 / 100)
def ordered (N : ℕ) := (small N ordinary).sort (· ≥ ·)
def oddTerms (N : ℕ) := sliding (level N) (ordered N) ∅

theorem level_pos (hn : 0 < N) : 0 < level N :=
  Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N from hn))
    (by norm_num : (0 : ℝ) ≤ 49 / 100))

theorem small_le_level (hn : 0 < N) (q : ℕ) (hq : q ∈ small N ordinary) : q ≤ level N :=
  (X11.small_le_z N q hq).trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ N from hn) : (1 : ℝ) ≤ N)
    (by norm_num [ordinary] : ordinary ≤ 49 / 100)))

private theorem descending (N : ℕ) : (ordered N).Pairwise (· > ·) :=
  (sortedGT_sort _).pairwise

private theorem ordered_prime (N : ℕ) : ∀ q ∈ ordered N, Nat.Prime q :=
  fun q h => is_prime N ordinary q ((mem_sort _).mp h)

theorem oddTerms_eq_trie (N : ℕ) :
    oddTerms N = U08.trie 1 (pairCut (level N) (small N ordinary)) (ordered N) ∅ := by
  rw [oddTerms, sliding_eq_trie _ (descending N) (ordered_prime N), ordered, sort_toFinset]

theorem oddTerms_support (hn : 0 < N) (ht : t ∈ oddTerms N) : modulus t ≤ level N :=
  sliding_support (level_pos hn) (descending N) (ordered_prime N)
    (fun q h => small_le_level hn q ((mem_sort _).mp h)) ht

/-- The weighted lower bound counts precisely the rough complements in the pool. -/
theorem weighted_survivors_lower (hn : 0 < N) (w : ℕ → ℝ) (M : ℝ)
    (hw : ∀ p ∈ pool N, 0 ≤ w p) :
    M * V11.density (oddTerms N) - V11.l1 N (level N) w M ≤
      ∑ p ∈ V20.survivors N, w p := by
  have h := sliding_lower (level_pos hn) (descending N) (ordered_prime N)
    (fun _ h => (mem_filter.mp ((mem_sort _).mp h)).2.2)
    (fun q h => small_le_level hn q ((mem_sort _).mp h)) w M hw
  refine h.trans_eq ?_
  rw [ordered, sort_toFinset, expand _ _ _ (is_prime N ordinary), V20.survivors, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have hr : Tables.rough N (N - p) ↔ ∀ q ∈ small N ordinary, ¬ q ∣ N - p :=
    root_iff hp ordinary
  simp only [indicator, ← hr, ite_mul, one_mul, zero_mul]

/-- Unit weights charge a single ordinary distribution sum at level N^(49/100). -/
theorem survivors_lower (hn : 0 < N) (M : ℝ) :
    M * V11.density (oddTerms N) - V11.l1 N (level N) (fun _ => 1) M ≤
      ((V20.survivors N).card : ℝ) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    weighted_survivors_lower hn (fun _ => 1) M (fun _ _ => zero_le_one)

/-- The correction is charged separately from the unsigned progression estimate. -/
theorem pooled_of_l1 (hn : 0 < N) {er M : ℝ}
    (h : (R - 18 * er) * H N + Credit.debit N ≤
      18 * (M * V11.density (oddTerms N) - V11.l1 N (level N) (fun _ => 1) M)) :
    Joint.Pooled N er := by
  apply (V20.pooled_iff_split N er).mpr
  unfold Credit.debit at h
  linarith only [h, survivors_lower hn M]

end Article169.Z11
