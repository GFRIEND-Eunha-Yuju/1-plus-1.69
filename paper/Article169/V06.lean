import Article169.Quadratic

/-! Exact counts of simultaneous quadratic hits over a full period. -/

set_option autoImplicit false
open scoped Classical

namespace Article169.V06
open Finset Sift Quadratic

/-- Reduction modulo two coprime factors pairs arbitrary sets of allowed residues. -/
theorem card_crt {a b : ℕ} (hc : a.Coprime b) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((range (a * b)).filter fun n => P (n % a) ∧ Q (n % b)).card =
      ((range a).filter P).card * ((range b).filter Q).card := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [← card_product]
  refine card_bij (fun n _ => (n % a, n % b)) ?_ ?_ ?_
  · intro n hn
    obtain ⟨_, hP, hQ⟩ := mem_filter.mp hn
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (Nat.pos_of_ne_zero ha)), hP⟩,
       mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (Nat.pos_of_ne_zero hb)), hQ⟩⟩
  · intro x hx y hy h
    have e : x ≡ y [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj h)
    exact e.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    obtain ⟨hx', hP⟩ := mem_filter.mp hx
    obtain ⟨hy', hQ⟩ := mem_filter.mp hy
    let z := Nat.chineseRemainder hc x y
    have ex : z.val % a = x :=
      Eq.trans z.property.1 (Nat.mod_eq_of_lt (mem_range.mp hx'))
    have ey : z.val % b = y :=
      Eq.trans z.property.2 (Nat.mod_eq_of_lt (mem_range.mp hy'))
    refine ⟨z.val, mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hc x y ha hb),
      ?_⟩, Prod.ext ex ey⟩
    rw [ex, ey]
    exact ⟨hP, hQ⟩

variable {N r p : ℕ} {s t : Finset ℕ}

/-- A hit depends only on the residue modulo the product. -/
theorem hit_congr {x y : ℕ} (h : x ≡ y [MOD modulus t]) :
    hit N r x t ↔ hit N r y t := by
  refine forall_congr' fun q => forall_congr' fun hq => ?_
  have hd : q ∣ modulus t := dvd_prod_of_mem (fun i => i) hq
  have e := (h.of_dvd hd).mul_left r
  exact or_congr (h.dvd_iff hd) ⟨e.symm.trans, e.trans⟩

/-- Coprime blocks of conditions contribute independently over their joint period. -/
theorem card_hit_union (N r : ℕ) (hd : Disjoint s t) (hc : (modulus s).Coprime (modulus t)) :
    ((range (modulus (s ∪ t))).filter fun n => hit N r n (s ∪ t)).card =
      ((range (modulus s)).filter fun n => hit N r n s).card *
      ((range (modulus t)).filter fun n => hit N r n t).card := by
  have hm : modulus (s ∪ t) = modulus s * modulus t := prod_union hd
  rw [hm, ← card_crt hc (fun n => hit N r n s) (fun n => hit N r n t)]
  apply congrArg Finset.card
  refine filter_congr fun n _ => ?_
  rw [hit_congr (Nat.mod_modEq n (modulus s)), hit_congr (Nat.mod_modEq n (modulus t))]
  simp only [hit, mem_union, or_imp, forall_and]

/-- At a prime dividing N the two classes coincide at zero. -/
theorem card_hit_singleton (N : ℕ) (hp : p.Prime) (hr : ¬ p ∣ r) :
    ((range p).filter fun n => hit N r n {p}).card = if p ∣ N then 1 else 2 := by
  by_cases hn : p ∣ N
  · rw [ite_eq_left hn]
    refine card_eq_one.mpr ⟨0, ?_⟩
    ext n
    rw [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hlt, h⟩
      have hd : p ∣ n := (h p (mem_singleton_self _)).elim id fun e =>
        (hp.dvd_mul.mp ((e.dvd_iff (dvd_refl p)).mpr hn)).resolve_left hr
      exact Nat.eq_zero_of_dvd_of_lt hd hlt
    · rintro rfl
      exact ⟨hp.pos, fun q _ => Or.inl (dvd_zero q)⟩
  · rw [ite_eq_right hn]
    simpa [hit] using U14.card_local_residues hp (mt hp.dvd_mul.mp (not_or.mpr ⟨hn, hr⟩))

/-- Exact number of simultaneous hits for distinct primes not dividing r. -/
theorem card_hit (N : ℕ) (hp : ∀ p ∈ t, Nat.Prime p) (hr : ∀ p ∈ t, ¬ p ∣ r) :
    ((range (modulus t)).filter fun n => hit N r n t).card =
      ∏ p ∈ t, if p ∣ N then 1 else 2 := by
  induction t using Finset.induction_on with
  | empty => simp [modulus, hit]
  | @insert p t hpt ih =>
    have hpp := hp p (mem_insert_self p t)
    have hpr := hr p (mem_insert_self p t)
    have hp' : ∀ q ∈ t, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have hr' : ∀ q ∈ t, ¬ q ∣ r := fun q hq => hr q (mem_insert_of_mem hq)
    have hm : modulus {p} = p := prod_singleton (fun q => q) p
    have hc : (modulus {p}).Coprime (modulus t) := by
      rw [hm]
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact (Nat.coprime_primes hpp (hp' q hq)).mpr (fun e => hpt (e.symm ▸ hq))
    rw [prod_insert hpt, ← singleton_union, card_hit_union N r (disjoint_singleton_left.mpr hpt) hc,
      hm, card_hit_singleton N hpp hpr, ih hp' hr']

/-- The primes allowed in a quadratic sieve row are all smaller than its prime r. -/
theorem card_hit_of_subset (N : ℕ) (hr : r.Prime) (ht : t ⊆ primes r) :
    ((range (modulus t)).filter fun n => hit N r n t).card =
      ∏ p ∈ t, if p ∣ N then 1 else 2 := by
  refine card_hit N (fun p hp => (mem_filter.mp (ht hp)).2) ?_
  intro p hp hd
  obtain ⟨hl, hpr⟩ := mem_filter.mp (ht hp)
  exact (mem_range.mp hl).ne ((Nat.prime_dvd_prime_iff_eq hpr hr).mp hd)

end Article169.V06
