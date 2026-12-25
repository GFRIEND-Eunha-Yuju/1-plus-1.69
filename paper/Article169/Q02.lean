import Article169.Truncation
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.Q02

def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((primes N) ×ˢ (primes N)).filter fun x ↦
    x.1 ≤ x.2 ∧ x.1 * x.2 < N ∧ (N - x.1 * x.2).Prime ∧
    (x.2 : ℝ) ^ b170 < (x.1 : ℝ) ∧ 0.41175 * Real.log N < Real.log x.1

theorem exact_pairs (N : ℕ) : Sector.highB N = (pairs N).card := by
  let f : ℕ × ℕ → ℕ := fun x ↦ N - x.1 * x.2
  have himage : ((primes N).filter fun p ↦ Sector.high (N - p) N) = (pairs N).image f := by
    ext p
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hp, r, q, hr, hq, hle, he, hb, hl⟩
      obtain ⟨hpn, hpp⟩ := Finset.mem_filter.mp hp
      have hlt := Finset.mem_range.mp hpn
      have hpos := hpp.pos
      have hprod : r * q < N := by omega
      have hqn : q < N := lt_of_le_of_lt (Nat.le_mul_of_pos_left q hr.pos) hprod
      refine ⟨(r, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
        hle, hprod, ?_, hb, hl⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle.trans_lt hqn), hr⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqn, hq⟩
      · change (N - r * q).Prime
        rwa [← he, Nat.sub_sub_self hlt.le]
      · exact (show N - r * q = p by omega)
    · rintro ⟨⟨r, q⟩, hx, rfl⟩
      simp only [pairs, primes, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      obtain ⟨⟨⟨_, hr⟩, ⟨_, hq⟩⟩, hle, hprod, hp, hb, hl⟩ := hx
      have hpos : 0 < r * q := Nat.mul_pos hr.pos hq.pos
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.sub_lt
        (lt_of_le_of_lt (Nat.zero_le _) hprod) hpos), hp⟩,
        r, q, hr, hq, hle, Nat.sub_sub_self hprod.le, hb, hl⟩
  unfold Sector.highB
  rw [himage]
  apply Finset.card_image_of_injOn
  rintro ⟨r, q⟩ hx ⟨s, t⟩ hy he
  change (r, q) ∈ pairs N at hx
  change (s, t) ∈ pairs N at hy
  simp only [pairs, primes, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
  obtain ⟨⟨⟨_, hr⟩, ⟨_, hq⟩⟩, hrq, hxN, _⟩ := hx
  obtain ⟨⟨⟨_, hs⟩, ⟨_, ht⟩⟩, hst, hyN, _⟩ := hy
  change N - r * q = N - s * t at he
  have hprod : r * q = s * t := by omega
  have upper {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
      (hbc : b ≤ c) (hd : a ∣ b * c) : a ≤ c := by
    rcases ha.dvd_mul.mp hd with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq ha hb).mp h).le.trans hbc
    · exact ((Nat.prime_dvd_prime_iff_eq ha hc).mp h).le
  have hqt : q = t := le_antisymm
    (upper hq hs ht hst (hprod ▸ dvd_mul_left q r : q ∣ s * t))
    (upper ht hr hq hrq (hprod.symm ▸ dvd_mul_left t s : t ∣ r * q))
  subst t
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq.pos hprod) rfl

end Article169.Q02
