import Article169.Basic

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace Article169.P01

theorem disjoint (b : ℝ) (m : ℕ) : ¬ (Fits b m ∧ Bad b m) := by
  rintro ⟨hfit, s, t, hs, ht, hst, hbad, hlt⟩
  rcases hfit with hp | ⟨r, q, hr, hq, hrq, hgood, hle⟩
  · rw [hbad] at hp
    exact Nat.not_prime_mul hs.ne_one ht.ne_one hp
  · have least {x y p : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x ≤ y)
        (hp : p.Prime) (hd : p ∣ x * y) : x ≤ p := by
      rcases hp.dvd_mul.mp hd with h | h
      · exact ((hx.dvd_iff_eq hp.ne_one).mp h).le
      · exact hxy.trans ((hy.dvd_iff_eq hp.ne_one).mp h).le
    have heq : r * q = s * t := hgood.symm.trans hbad
    have hrs : r = s := le_antisymm
      (least hr hq hrq hs (heq.symm ▸ dvd_mul_right s t))
      (least hs ht hst hr (heq ▸ dvd_mul_right r q))
    subst s
    have hqt : q = t := Nat.eq_of_mul_eq_mul_left hr.pos heq
    subst t
    exact (not_lt_of_ge hle) hlt

theorem split (b : ℝ) (N : ℕ) : D12 N = D b N + B b N := by
  have classify (m : ℕ) : Two m ↔ Fits b m ∨ Bad b m := by
    constructor
    · rintro (hp | ⟨r, q, hr, hq, ho, he⟩)
      · exact Or.inl (Or.inl hp)
      · rcases le_or_gt (r : ℝ) ((q : ℝ) ^ b) with h | h
        · exact Or.inl (Or.inr ⟨r, q, hr, hq, ho, he, h⟩)
        · exact Or.inr ⟨r, q, hr, hq, ho, he, h⟩
    · rintro ((hp | ⟨r, q, hr, hq, ho, he, _⟩) | ⟨r, q, hr, hq, ho, he, _⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨r, q, hr, hq, ho, he⟩
      · exact Or.inr ⟨r, q, hr, hq, ho, he⟩
  have hd : Disjoint ((primes N).filter fun p ↦ Fits b (N - p))
      ((primes N).filter fun p ↦ Bad b (N - p)) := by
    refine Finset.disjoint_left.mpr fun {p} hf hb ↦ disjoint b (N - p) ?_
    exact ⟨(Finset.mem_filter.mp hf).2, (Finset.mem_filter.mp hb).2⟩
  unfold D12 D B
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_union, classify, and_or_left]

end Article169.P01
