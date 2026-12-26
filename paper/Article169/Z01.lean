import Article169.X11

/-! Exact Euler density errors for parity stops in the divisor trie. -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Z01
open Finset Sift

/-- Signed reciprocal totient of the prefix product. -/
def d (a : Finset ℕ) : ℝ := (-1 : ℝ) ^ a.card / (Nat.totient (modulus a) : ℝ)

/-- A cut omits the full remaining suffix, including its first prime.
An exhausted suffix contributes no error. -/
def stopError (b : ℕ) (cut : ℕ → ℕ → Prop) : List ℕ → Finset ℕ → ℝ
  | [], _ => 0
  | q :: qs, a =>
    if a.card % 2 = b ∧ cut a.card (modulus a) then
      d a * (1 - Q11.density (q :: qs).toFinset)
    else stopError b cut qs a + stopError b cut qs (insert q a)

private theorem euler_step {q : ℕ} {qs : List ℕ} {a : Finset ℕ}
    (hp : q.Prime) (hn : q ∉ qs) (ha : ∀ p ∈ a, p.Prime) (hq : q ∉ a) :
    d a * Q11.density (q :: qs).toFinset =
      d a * Q11.density qs.toFinset + d (insert q a) * Q11.density qs.toFinset := by
  have hc : q.Coprime (modulus a) := by
    refine Nat.coprime_prod_right_iff.mpr fun p h => ?_
    exact (Nat.coprime_primes hp (ha p h)).mpr (fun e => hq (e.symm ▸ h))
  have hi : d (insert q a) = -d a / ((q : ℝ) - 1) := by
    have hm : modulus (insert q a) = q * modulus a := prod_insert hq
    rw [d, d, card_insert_of_notMem hq, pow_succ, hm, Nat.totient_mul hc,
      Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one,
      mul_comm ((q : ℝ) - 1), ← div_div, mul_neg_one, neg_div]
  rw [hi, List.toFinset_cons]
  unfold Q11.density
  rw [prod_insert (show q ∉ qs.toFinset from fun h => hn (List.mem_toFinset.mp h))]
  ring

/-- The retained sum minus the unpruned Euler term is exactly the recursive
sum of the errors at the first cuts on each branch. -/
theorem density_error (b : ℕ) (cut : ℕ → ℕ → Prop) (qs : List ℕ) (a : Finset ℕ)
    (hn : qs.Nodup) (hp : ∀ q ∈ qs, q.Prime) (ha : ∀ p ∈ a, p.Prime)
    (hd : ∀ q ∈ qs, q ∉ a) :
    V11.density (U08.trie b cut qs a) - d a * Q11.density qs.toFinset =
      stopError b cut qs a := by
  change (∑ t ∈ U08.trie b cut qs a, d t) - d a * Q11.density qs.toFinset = _
  induction qs generalizing a with
  | nil => simp [U08.trie, stopError, Q11.density]
  | cons q qs ih =>
    rw [U08.trie, stopError]
    split
    · rw [sum_singleton, mul_sub, mul_one]
    · obtain ⟨hnq, hnt⟩ := List.nodup_cons.mp hn
      have hq := hd q List.mem_cons_self
      have hpq := hp q List.mem_cons_self
      have hpt : ∀ p ∈ qs, p.Prime := fun p h => hp p (List.mem_cons_of_mem _ h)
      have hdt : ∀ p ∈ qs, p ∉ a := fun p h => hd p (List.mem_cons_of_mem _ h)
      have hai : ∀ p ∈ insert q a, p.Prime := by
        intro p h
        rcases mem_insert.mp h with rfl | h
        · exact hpq
        · exact ha p h
      have hdi : ∀ p ∈ qs, p ∉ insert q a := by
        intro p h he
        exact (mem_insert.mp he).elim (fun e => hnq (e ▸ h)) (hdt p h)
      have hdis : Disjoint (U08.trie b cut qs a) (U08.trie b cut qs (insert q a)) := by
        refine disjoint_left.mpr fun t hl hr => ?_
        have hqt := (U08.support b cut hr).1 (mem_insert_self q a)
        exact (mem_union.mp ((U08.support b cut hl).2 hqt)).elim hq
          (fun h => hnq (List.mem_toFinset.mp h))
      rw [sum_union hdis, euler_step hpq hnq ha hq,
        ← ih a hnt hpt ha hdt, ← ih _ hnt hpt hai hdi]
      ring

private theorem density_le_one (qs : List ℕ) (hp : ∀ q ∈ qs, q.Prime) :
    Q11.density qs.toFinset ≤ 1 := by
  have hden (p : ℕ) (h : p ∈ qs.toFinset) : 1 ≤ (p : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p (List.mem_toFinset.mp h)).two_le
    linarith
  exact prod_le_one₀ (fun p h => sub_nonneg.mpr (div_le_self zero_le_one (hden p h)))
    (fun p h => sub_le_self _ (div_nonneg zero_le_one (zero_le_one.trans (hden p h))))

/-- All cuts have the same sign, even when the suffix contains two. -/
theorem stopError_sign (b : ℕ) (cut : ℕ → ℕ → Prop) (qs : List ℕ) (a : Finset ℕ)
    (hp : ∀ q ∈ qs, q.Prime) : 0 ≤ (-1 : ℝ) ^ b * stopError b cut qs a := by
  induction qs generalizing a with
  | nil => simp [stopError]
  | cons q qs ih =>
    rw [stopError]
    split
    · rename_i h
      have e : (-1 : ℝ) ^ a.card = (-1 : ℝ) ^ b := by
        calc
          _ = (-1 : ℝ) ^ (a.card % 2 + 2 * (a.card / 2)) := by rw [Nat.mod_add_div]
          _ = _ := by rw [pow_add, pow_mul, h.1]; norm_num
      rw [← mul_assoc, d, e, ← mul_div_assoc]
      exact mul_nonneg (div_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _))
        (sub_nonneg.mpr (density_le_one _ hp))
    · have ht : ∀ p ∈ qs, p.Prime := fun p h => hp p (List.mem_cons_of_mem _ h)
      rw [mul_add]
      exact add_nonneg (ih a ht) (ih _ ht)

/-- The empty prefix has unit mass. -/
theorem root_error (b : ℕ) (cut : ℕ → ℕ → Prop) (qs : List ℕ)
    (hn : qs.Nodup) (hp : ∀ q ∈ qs, q.Prime) :
    V11.density (U08.trie b cut qs ∅) - Q11.density qs.toFinset =
      stopError b cut qs ∅ := by
  simpa only [show d ∅ = 1 by simp [d, modulus], one_mul] using
    density_error b cut qs ∅ hn hp (by simp) (by simp)

/-- Odd cuts give a lower bound on the Euler product. -/
theorem odd_lower (cut : ℕ → ℕ → Prop) (qs : List ℕ)
    (hn : qs.Nodup) (hp : ∀ q ∈ qs, q.Prime) :
    V11.density (U08.trie 1 cut qs ∅) ≤ Q11.density qs.toFinset := by
  have h := stopError_sign 1 cut qs ∅ hp
  rw [← root_error 1 cut qs hn hp] at h
  simpa [sub_nonpos] using h

/-- Even cuts give an upper bound, including a possible cut at the root. -/
theorem even_upper (cut : ℕ → ℕ → Prop) (qs : List ℕ)
    (hn : qs.Nodup) (hp : ∀ q ∈ qs, q.Prime) :
    Q11.density qs.toFinset ≤ V11.density (U08.trie 0 cut qs ∅) := by
  have h := stopError_sign 0 cut qs ∅ hp
  rw [← root_error 0 cut qs hn hp] at h
  simpa [sub_nonneg] using h

/-- The two pooled weights may use different depth-dependent thresholds. -/
theorem terms_bounds (N : ℕ) (D₁ D₂ : ℕ → ℕ) :
    V11.density (Stops.terms N 1 D₁) ≤ Q11.density (small N ordinary) ∧
    Q11.density (small N ordinary) ≤ V11.density (Stops.terms N 0 D₂) := by
  have hp : ∀ p ∈ (small N ordinary).toList, p.Prime := by simpa using is_prime N ordinary
  exact ⟨by simpa [Stops.terms] using
      odd_lower (fun k m => D₁ k ≤ m) _ (small N ordinary).nodup_toList hp,
    by simpa [Stops.terms] using
      even_upper (fun k m => D₂ k ≤ m) _ (small N ordinary).nodup_toList hp⟩

end Article169.Z01
