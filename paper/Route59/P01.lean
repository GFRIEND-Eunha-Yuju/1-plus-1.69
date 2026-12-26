import Route59.Base59

/-! Split a squarefree complement into its unique first-band prime and the
increasing triple of remaining primes at rank four. -/
set_option autoImplicit false
namespace Article169.BP01
open Finset Anchor57 Base59
variable {N p j q : ℕ}

/-- Membership supplies both squarefreeness and a unique anchor at any active rank. -/
theorem active_data (hp : p ∈ active N j) :
    p < N ∧ Squarefree (N - p) ∧ (start N p).card = 1 := by
  classical
  obtain ⟨hr, ha⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨hv, hc⟩ := mem_inter.mp (mem_filter.mp (mem_filter.mp hr).1).1
  obtain ⟨_, hlt, _, _, hsf⟩ := Exceptions.conditions hc (mem_filter.mp hv).2
  exact ⟨hlt, hsf, ha⟩

/-- Removing the anchor reduces the rank by exactly one. -/
theorem rest_card (hp : p ∈ active N j) : (rest N p).card = j - 1 := by
  obtain ⟨hlt, hsf, ha⟩ := active_data hp
  have hc : (N - p).primeFactors.card = j :=
    (List.toFinset_card_of_nodup hsf.nodup_primeFactorsList).trans (mem_filter.mp hp).2
  rw [rest, card_sdiff_of_subset (BM19.start_subset hlt), hc, ha]

theorem prime_of_mem_rest (hq : q ∈ rest N p) : q.Prime :=
  Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1

/-- The product over the remaining distinct primes is the exact cofactor. -/
theorem active_anchor (hp : p ∈ active N j) :
    ∃ r : ℕ, start N p = {r} ∧ r.Prime ∧ N - p = r * ∏ q ∈ rest N p, q := by
  obtain ⟨hlt, hsf, ha⟩ := active_data hp
  obtain ⟨r, hr⟩ := card_eq_one.mp ha
  have hm := BM19.start_subset hlt (show r ∈ start N p by rw [hr]; exact mem_singleton_self r)
  refine ⟨r, hr, Nat.prime_of_mem_primeFactors hm, ?_⟩
  rw [rest, hr]
  exact (Nat.prod_primeFactors_of_squarefree hsf).symm.trans
    (prod_eq_mul_prod_sdiff_singleton_of_mem hm (fun a ↦ a))

/-- First order a pair and then insert the third element in its unique position. -/
theorem ordered_three {F : Finset ℕ} (hF : F.card = 3) :
    ∃ s t u : ℕ, F = {s, t, u} ∧ s < t ∧ t < u := by
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := card_eq_three.mp hF
  obtain ⟨x, y, hxy, hxc, hyc, h⟩ :
      ∃ x y : ℕ, x < y ∧ x ≠ c ∧ y ≠ c ∧ F = {x, y, c} := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hac, hbc, he⟩
    · exact ⟨b, a, h, hbc, hac, he.trans (Finset.insert_comm a b {c})⟩
  rcases lt_or_gt_of_ne hyc with h₁ | h₁
  · exact ⟨x, y, c, h, hxy, h₁⟩
  have h' : F = {x, c, y} := by rw [h, Finset.pair_comm y c]
  rcases lt_or_gt_of_ne hxc with h₂ | h₂
  · exact ⟨x, c, y, h', h₂, h₁⟩
  · exact ⟨c, x, y, h'.trans (Finset.insert_comm x c {y}), h₂, hxy⟩

/-- At rank four the unique anchor leaves three strictly increasing prime factors. -/
theorem ordered_factorization (hp : p ∈ Base59.active N 4) :
    ∃ r s t u : ℕ, Anchor57.start N p = {r} ∧ Base59.rest N p = {s, t, u} ∧
      s < t ∧ t < u ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧ u.Prime ∧ N - p = r * s * t * u := by
  obtain ⟨r, hr, pr, hprod⟩ := active_anchor hp
  obtain ⟨s, t, u, he, hst, htu⟩ := ordered_three (rest_card hp)
  refine ⟨r, s, t, u, hr, he, hst, htu, pr, prime_of_mem_rest (N := N) (p := p) ?_,
    prime_of_mem_rest (N := N) (p := p) ?_, prime_of_mem_rest (N := N) (p := p) ?_, ?_⟩
  · simp [he]
  · simp [he]
  · simp [he]
  · have hs : s ∉ ({t, u} : Finset ℕ) := by simp [hst.ne, (hst.trans htu).ne]
    rw [hprod, he, prod_insert hs, prod_pair htu.ne, Nat.mul_assoc, Nat.mul_assoc]

end Article169.BP01
