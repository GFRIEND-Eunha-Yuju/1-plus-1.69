import Article169.Progressions

/-! Pointwise Bonferroni bounds on a pruned divisor trie. -/

noncomputable section
open scoped Classical
namespace Article169.U08
open Sift

/-- At parity b, a cut retains the chosen set and omits all its strict extensions
in this subtree. The test can depend on both the depth and the current product. -/
def trie (b : ℕ) (cut : ℕ → ℕ → Prop) : List ℕ → Finset ℕ → Finset (Finset ℕ)
  | [], a => {a}
  | q :: qs, a =>
    if a.card % 2 = b ∧ cut a.card (modulus a) then {a}
    else trie b cut qs a ∪ trie b cut qs (insert q a)

variable (b : ℕ) (cut : ℕ → ℕ → Prop)

theorem support {qs : List ℕ} {a t : Finset ℕ} (ht : t ∈ trie b cut qs a) :
    a ⊆ t ∧ t ⊆ a ∪ qs.toFinset := by
  induction qs generalizing a with
  | nil => simp [trie] at ht; simp [ht]
  | cons q qs ih =>
    rw [trie] at ht
    split at ht
    · rw [Finset.mem_singleton.mp ht]
      exact ⟨Finset.Subset.rfl, Finset.subset_union_left⟩
    · rw [List.toFinset_cons]
      rcases Finset.mem_union.mp ht with h | h
      · obtain ⟨ha, hs⟩ := ih h
        exact ⟨ha, hs.trans (Finset.union_subset_union_right (Finset.subset_insert _ _))⟩
      · obtain ⟨ha, hs⟩ := ih h
        exact ⟨(Finset.subset_insert _ _).trans ha, by simpa using hs⟩

/-- The signed contribution of a chosen set. -/
def term (m : ℕ) (a : Finset ℕ) : ℝ :=
  (-1 : ℝ) ^ a.card * (if ∀ q ∈ a, q ∣ m then 1 else 0)

private theorem branch (m q : ℕ) (qs : List ℕ) (a : Finset ℕ) (hq : q ∉ a) :
    term m a * indicator (q :: qs).toFinset m =
      term m a * indicator qs.toFinset m + term m (insert q a) * indicator qs.toFinset m := by
  by_cases h : q ∣ m <;>
    simp [term, indicator, Finset.card_insert_of_notMem hq, pow_succ, h]
  split_ifs <;> simp

private theorem stop_nonneg (m : ℕ) (a : Finset ℕ) (h : a.card % 2 = b) :
    0 ≤ (-1 : ℝ) ^ b * term m a := by
  have e : (-1 : ℝ) ^ a.card = (-1 : ℝ) ^ b := by
    calc
      _ = (-1 : ℝ) ^ (a.card % 2 + 2 * (a.card / 2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, h]; norm_num
  rw [term, e, ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) (by split <;> norm_num)

/-- The exact contribution beneath a prefix is its signed term times tail avoidance. -/
theorem signed_bound (m : ℕ) (qs : List ℕ) (a : Finset ℕ) (hn : qs.Nodup)
    (ha : ∀ q ∈ qs, q ∉ a) :
    (-1 : ℝ) ^ b * (term m a * indicator qs.toFinset m) ≤
      (-1 : ℝ) ^ b * ∑ t ∈ trie b cut qs a, term m t := by
  induction qs generalizing a with
  | nil => simp [trie, indicator]
  | cons q qs ih =>
    obtain ⟨hq, hn'⟩ := List.nodup_cons.mp hn
    have hqa := ha q List.mem_cons_self
    have ht : ∀ r ∈ qs, r ∉ a := fun r hr ↦ ha r (List.mem_cons_of_mem _ hr)
    rw [trie]
    split
    · rename_i h
      rw [Finset.sum_singleton, ← mul_assoc]
      exact mul_le_of_le_one_right (stop_nonneg b m a h.1) (by unfold indicator; split <;> simp)
    · have hd : Disjoint (trie b cut qs a) (trie b cut qs (insert q a)) := by
        refine Finset.disjoint_left.mpr fun t hl hr ↦ ?_
        have hqt := (support b cut hr).1 (Finset.mem_insert_self q a)
        exact (Finset.mem_union.mp ((support b cut hl).2 hqt)).elim hqa
          (fun h ↦ hq (List.mem_toFinset.mp h))
      rw [Finset.sum_union hd, branch m q qs a hqa, mul_add, mul_add]
      refine add_le_add (ih a hn' ht) (ih _ hn' ?_)
      intro r hr h
      exact (Finset.mem_insert.mp h).elim (fun he ↦ hq (he ▸ hr)) (ht r hr)

/-- Inclusion-exclusion on the retained divisors, in the given prime order. -/
def sieve (qs : List ℕ) (m : ℕ) : ℝ :=
  ∑ t ∈ trie b cut qs ∅, (-1 : ℝ) ^ t.card * (if modulus t ∣ m then 1 else 0)

theorem pointwise (qs : List ℕ) (hn : qs.Nodup) (hp : ∀ q ∈ qs, Nat.Prime q) (m : ℕ) :
    (-1 : ℝ) ^ b * indicator qs.toFinset m ≤ (-1 : ℝ) ^ b * sieve b cut qs m := by
  have e : sieve b cut qs m = ∑ t ∈ trie b cut qs ∅, term m t := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hs : t ⊆ qs.toFinset := by simpa using (support b cut ht).2
    have h := Q10.forall_dvd_iff_prod_dvd t m (fun q hq ↦ hp q (List.mem_toFinset.mp (hs hq)))
    by_cases hd : ∀ q ∈ t, q ∣ m
    · rw [ite_eq_left (show modulus t ∣ m from h.mp hd), term, ite_eq_left hd]
    · rw [ite_eq_right (show ¬ modulus t ∣ m from mt h.mpr hd), term, ite_eq_right hd]
  rw [e]
  simpa [show term m ∅ = 1 by simp [term]] using
    signed_bound b cut m qs ∅ hn (by simp)

/-- Odd stops give a lower bound for every input, including zero. -/
theorem odd_lower (qs : List ℕ) (hn : qs.Nodup) (hp : ∀ q ∈ qs, Nat.Prime q) (m : ℕ) :
    sieve 1 cut qs m ≤ indicator qs.toFinset m := by
  simpa using pointwise 1 cut qs hn hp m

/-- Even stops give an upper bound, with a possible cut at the root. -/
theorem even_upper (qs : List ℕ) (hn : qs.Nodup) (hp : ∀ q ∈ qs, Nat.Prime q) (m : ℕ) :
    indicator qs.toFinset m ≤ sieve 0 cut qs m := by
  simpa using pointwise 0 cut qs hn hp m

/-- A depth-dependent product threshold, tested only at the permitted parity. -/
theorem product_bounds (s : Finset ℕ) (hp : ∀ q ∈ s, Nat.Prime q) (D : ℕ → ℕ) (m : ℕ) :
    sieve 1 (fun k d ↦ D k ≤ d) s.toList m ≤ indicator s m ∧
    indicator s m ≤ sieve 0 (fun k d ↦ D k ≤ d) s.toList m := by
  have h : ∀ q ∈ s.toList, Nat.Prime q := by simpa using hp
  exact ⟨by simpa using odd_lower (fun k d ↦ D k ≤ d) _ s.nodup_toList h m,
    by simpa using even_upper (fun k d ↦ D k ≤ d) _ s.nodup_toList h m⟩

end Article169.U08
