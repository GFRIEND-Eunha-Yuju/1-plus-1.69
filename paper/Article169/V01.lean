import Article169.Stops

/-! Product support for constant thresholds in the parity sieve. -/

namespace Article169.V01
open Sift

/-- Away from the stopping parity, at most one new factor has entered
since the last test. Repeated entries leave both prefix bounds unchanged. -/
private theorem prefix_support {b D Z : ℕ} (hb : b ≤ 1) (hZ : 1 ≤ Z)
    {qs : List ℕ} (hqs : ∀ q ∈ qs, q ≤ Z) {a t : Finset ℕ}
    (ha : modulus a ≤ D * Z ^ 2) (hoff : a.card % 2 ≠ b → modulus a ≤ D * Z)
    (ht : t ∈ U08.trie b (fun _ d => D ≤ d) qs a) :
    modulus t ≤ D * Z ^ 2 := by
  induction qs generalizing a with
  | nil =>
    rw [U08.trie, Finset.mem_singleton] at ht
    exact ht.symm ▸ ha
  | cons q qs ih =>
    have hq := hqs q List.mem_cons_self
    have htail : ∀ r ∈ qs, r ≤ Z := fun r hr => hqs r (List.mem_cons_of_mem _ hr)
    rw [U08.trie] at ht
    split at ht
    · rw [Finset.mem_singleton.mp ht]
      exact ha
    · rename_i hpass
      rcases Finset.mem_union.mp ht with ht | ht
      · exact ih htail ha hoff ht
      by_cases hmem : q ∈ a
      · rw [Finset.insert_eq_of_mem hmem] at ht
        exact ih htail ha hoff ht
      have htest (he : a.card % 2 = b) : modulus a ≤ D :=
        (lt_of_not_ge fun hd => hpass ⟨he, hd⟩).le
      have hprod : modulus (insert q a) = modulus a * q := by
        rw [mul_comm]
        exact Finset.prod_insert hmem
      refine ih htail ?_ ?_ ht
      · have hprev : modulus a ≤ D * Z := by
          by_cases he : a.card % 2 = b
          · exact (htest he).trans (Nat.le_mul_of_pos_right _ hZ)
          · exact hoff he
        rw [hprod, sq, ← mul_assoc]
        exact Nat.mul_le_mul hprev hq
      · intro hne
        rw [Finset.card_insert_of_notMem hmem] at hne
        rw [hprod]
        exact Nat.mul_le_mul (htest (by omega)) hq

/-- Starting from the empty prefix, either stopping parity costs at most
two factors of size at most `Z`. No primality or ordering is required. -/
theorem trie_support {b D Z : ℕ} (hb : b ≤ 1) (hD : 0 < D) (hZ : 1 ≤ Z)
    {qs : List ℕ} (hqs : ∀ q ∈ qs, q ≤ Z) {t : Finset ℕ}
    (ht : t ∈ U08.trie b (fun _ d => D ≤ d) qs ∅) :
    modulus t ≤ D * Z ^ 2 := by
  have hroot : modulus ∅ ≤ D * Z := by
    simpa [modulus] using (show 1 ≤ D * Z from Nat.mul_pos hD hZ)
  refine prefix_support hb hZ hqs ?_ (fun _ => hroot) ht
  rw [sq, ← mul_assoc]
  exact hroot.trans (Nat.le_mul_of_pos_right _ hZ)

/-- The empty product requires a bound of at least one even when `Z = 0`. -/
theorem trie_support_max {b D Z : ℕ} (hb : b ≤ 1) (hD : 0 < D)
    {qs : List ℕ} (hqs : ∀ q ∈ qs, q ≤ Z) {t : Finset ℕ}
    (ht : t ∈ U08.trie b (fun _ d => D ≤ d) qs ∅) :
    modulus t ≤ D * (max 1 Z) ^ 2 :=
  trie_support hb hD (le_max_left _ _) (fun q hq => (hqs q hq).trans (le_max_right _ _)) ht

/-- Support of the constant-threshold terms in the pooled sieve. -/
theorem terms_support {N b D Z : ℕ} (hb : b ≤ 1) (hD : 0 < D) (hZ : 1 ≤ Z)
    (hsmall : ∀ q ∈ small N ordinary, q ≤ Z) {t : Finset ℕ}
    (ht : t ∈ Stops.terms N b (fun _ => D)) :
    modulus t ≤ D * Z ^ 2 :=
  trie_support hb hD hZ (qs := (small N ordinary).toList) (by simpa using hsmall) ht

end Article169.V01
