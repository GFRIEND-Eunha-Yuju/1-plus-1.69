import Article169.Pricing

/-! A two-form sieve majorant for the strict off-diagonal count. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.U13
open OffDiagonal

/-- No primality test on either form is used in this interval count. -/
def sifted (N r : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Ioc r (N / r)).filter fun q =>
    ∀ ℓ ∈ S, ¬ q ≡ 0 [MOD ℓ] ∧ ¬ r * q ≡ N [MOD ℓ]

/-- The second forbidden class coincides with zero precisely at divisors of N. -/
theorem second_class {N r ℓ : ℕ} (hr : r ∈ outer N) (hℓ : ℓ ∈ primes r) :
    ∃ a : ℕ, (∀ q : ℕ, r * q ≡ N [MOD ℓ] ↔ q ≡ a [MOD ℓ]) ∧
      (a ≡ 0 [MOD ℓ] ↔ ℓ ∣ N) := by
  obtain ⟨hl, hp⟩ := Finset.mem_filter.mp hℓ
  have hrp := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
  have hc := (Nat.coprime_primes hp hrp).mpr (Finset.mem_range.mp hl).ne
  obtain ⟨k, hk, hk'⟩ := Nat.chineseRemainder hc N 0
  obtain ⟨a, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hk'
  have ha (q : ℕ) : r * q ≡ N [MOD ℓ] ↔ q ≡ a [MOD ℓ] :=
    ⟨fun h => Nat.ModEq.cancel_left_of_coprime hc (h.trans hk.symm),
      fun h => (h.mul_left r).trans hk⟩
  refine ⟨a, ha, ?_⟩
  rw [Nat.ModEq.comm, ← ha 0, mul_zero, Nat.ModEq.comm, Nat.modEq_zero_iff_dvd]

/-- On a strict pair only the complementary prime itself can be struck out. -/
theorem mem_sifted_iff {N r q : ℕ} {S : Finset ℕ} (hr : r ∈ outer N)
    (hs : S ⊆ primes r) (hq : q ∈ Q16.Q N r) :
    q ∈ sifted N r S ↔ N - r * q ∉ S := by
  obtain ⟨hq', hrq, hlt, hp, _⟩ := Finset.mem_filter.mp hq
  have hpos := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.pos
  constructor
  · intro h hmem
    exact ((Finset.mem_filter.mp h).2 _ hmem).2
      ((Nat.modEq_iff_dvd' hlt.le).mpr (dvd_refl _))
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrq,
      (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; exact hlt.le)⟩, ?_⟩
    intro ℓ hℓ
    obtain ⟨hl, hpr⟩ := Finset.mem_filter.mp (hs hℓ)
    constructor
    · intro he
      exact ((Finset.mem_range.mp hl).trans hrq).ne
        ((Nat.prime_dvd_prime_iff_eq hpr (Finset.mem_filter.mp hq').2).mp
          (Nat.modEq_zero_iff_dvd.mp he))
    · intro he
      have eq := (Nat.prime_dvd_prime_iff_eq hpr hp).mp he.dvd'
      exact h (eq ▸ hℓ)

/-- A prime remainder below r forces the unique endpoint q = N / r. -/
theorem card_Q_le {N r : ℕ} {S : Finset ℕ} (hr : r ∈ outer N) (hs : S ⊆ primes r) :
    (Q16.Q N r).card ≤ (sifted N r S).card + if N % r ∈ S then 1 else 0 := by
  let E : Finset ℕ := if N % r ∈ S then {N / r} else ∅
  have sub : Q16.Q N r ⊆ sifted N r S ∪ E := by
    intro q hq
    by_cases hp : N - r * q ∈ S
    · have hlt := (Finset.mem_filter.mp hq).2.2.1
      have hsmall := Finset.mem_range.mp (Finset.mem_filter.mp (hs hp)).1
      have hm : N % r = N - r * q := by
        calc
          N % r = (N - r * q + r * q) % r := by rw [Nat.sub_add_cancel hlt.le]
          _ = N - r * q := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
      have hd := Nat.mod_add_div N r
      have he : q = N / r := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r)
        (show r * q = r * (N / r) by omega)
      apply Finset.mem_union_right
      unfold E
      rw [hm, ite_eq_left hp, Finset.mem_singleton]
      exact he
    · exact Finset.mem_union_left _ ((mem_sifted_iff hr hs hq).mpr hp)
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  by_cases h : N % r ∈ S <;> simp [E, h]

/-- Sieve primes are strictly below r and at most z. -/
def sievingPrimes (r z : ℕ) : Finset ℕ :=
  (primes r).filter fun ℓ => ℓ ≤ z

/-- With p above the cutoff the sieve loses no strict pair. -/
theorem card_large_le {N r : ℕ} (hr : r ∈ outer N) (z : ℕ) :
    ((Q16.Q N r).filter fun q => z < N - r * q).card ≤
      (sifted N r (sievingPrimes r z)).card := by
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hm, hz⟩ := Finset.mem_filter.mp hq
  apply (mem_sifted_iff hr (show sievingPrimes r z ⊆ primes r from Finset.filter_subset _ _) hm).mpr
  exact fun h => hz.not_ge (Finset.mem_filter.mp h).2

theorem card_Q_le_cutoff {N r : ℕ} (hr : r ∈ outer N) (z : ℕ) :
    (Q16.Q N r).card ≤ (sifted N r (sievingPrimes r z)).card +
      if (N % r).Prime ∧ N % r ≤ z then 1 else 0 := by
  have hpos := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.pos
  simpa only [sievingPrimes, primes, Finset.mem_filter, Finset.mem_range,
    Nat.mod_lt N hpos, true_and] using
    (card_Q_le hr (show sievingPrimes r z ⊆ primes r from Finset.filter_subset _ _))

/-- The analytic estimate for the sum of sifted counts remains a hypothesis. -/
theorem upper_of_sifted {N : ℕ} {e : ℝ} (z : ℕ → ℕ)
    (h : ((∑ r ∈ outer N, ((sifted N r (sievingPrimes r (z r))).card +
      if (N % r).Prime ∧ N % r ≤ z r then 1 else 0) : ℕ) : ℝ) ≤
        (Pricing.adjusted * Real.log (500000/349999) + e) * H N) :
    Pricing.Upper N e := by
  exact le_trans (Nat.cast_le.mpr (Finset.sum_le_sum fun r hr =>
    card_Q_le_cutoff hr (z r))) h

end Article169.U13
