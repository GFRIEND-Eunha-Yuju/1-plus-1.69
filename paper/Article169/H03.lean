import Article169.Weighted
import Article169.G02

/-! Divisor bounds for the grouped coefficients of the weighted sieve. -/

noncomputable section
set_option autoImplicit false
namespace Article169.H03
open Finset Sift Y15 Weighted

variable {N D q z b : ℕ} {w : Finset ℕ → ℝ}

/-- A supported prime set is recovered from its product, including the empty set. -/
theorem support_card (hq : 0 < q) (z D : ℕ) :
    ((family z D).filter fun s => modulus s ∣ q).card ≤ q.divisors.card := by
  have recover (s : Finset ℕ) (hs : s ∈ family z D) : (modulus s).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => all_prime hs hp
  apply card_le_card_of_injOn modulus
  · exact fun _ hs => Nat.mem_divisors.mpr ⟨(mem_filter.mp hs).2, hq.ne'⟩
  · intro s hs t ht he
    exact (recover s (mem_filter.mp hs).1).symm.trans
      ((congrArg Nat.primeFactors he).trans (recover t (mem_filter.mp ht).1))

private theorem sum_bound (hq : 0 < q) {B : ℝ} (hB : 0 ≤ B) {f : Finset ℕ → ℝ}
    (hz : ∀ s ∈ family z D, ¬ modulus s ∣ q → f s = 0)
    (hb : ∀ s ∈ family z D, |f s| ≤ B) :
    |∑ s ∈ family z D, f s| ≤ tau q * B := by
  let U := (family z D).filter fun s => modulus s ∣ q
  have hsub : U ⊆ family z D := filter_subset _ _
  rw [← sum_subset hsub (fun s hs hu => hz s hs fun hd => hu (mem_filter.mpr ⟨hs, hd⟩))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ U, B := sum_le_sum fun s hs => hb s (hsub hs)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (support_card hq z D)) hB

private def block (N q b : ℕ) : ℝ :=
  (if b = q then 18 else 0) -
    ∑ p ∈ primes (Thin.highStart N), if Nat.lcm p b = q then Band.tariff N p else 0

private theorem block_zero (N : ℕ) (hb : ¬ b ∣ q) : block N q b = 0 := by
  have hne (p : ℕ) : Nat.lcm p b ≠ q :=
    fun he => hb (Nat.lcm_dvd_iff.mp (dvd_of_eq he)).2
  simp [block, show b ≠ q from fun he => hb (dvd_of_eq he), hne]

/-- Reserve divisor one for the unmarked term. Every mark is a prime divisor of q. -/
private theorem block_bound (hq : 0 < q) (N b : ℕ) : |block N q b| ≤ 18 * tau q := by
  let P := (primes (Thin.highStart N)).filter fun p => Nat.lcm p b = q
  have hone : 1 ∉ P := fun h => Nat.not_prime_one (mem_filter.mp (mem_filter.mp h).1).2
  have hsub : insert 1 P ⊆ q.divisors := by
    intro p hp
    refine Nat.mem_divisors.mpr ⟨?_, hq.ne'⟩
    rcases mem_insert.mp hp with rfl | h
    · exact one_dvd _
    · exact (Nat.lcm_dvd_iff.mp (dvd_of_eq (mem_filter.mp h).2)).1
  have hc := card_le_card hsub
  rw [card_insert_of_notMem hone] at hc
  have hc' : (P.card : ℝ) + 1 ≤ tau q := by unfold tau; exact_mod_cast hc
  have hsum : |∑ p ∈ P, Band.tariff N p| ≤ (P.card : ℝ) * 18 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p _ => ?_
    obtain ⟨hl, hu⟩ := G02.tariff_bounds N p
    exact abs_le.mpr ⟨by linarith, hu⟩
  have hbase : |if b = q then (18 : ℝ) else 0| ≤ 18 := by split <;> norm_num
  rw [block, ← sum_filter]
  exact (abs_sub _ _).trans ((add_le_add hbase hsum).trans (by linarith only [hc']))

/-- The two support products and the optional prime mark each cost one divisor sum. -/
theorem coeff_le_strong (hq : 0 < q) (hw : ∀ s ∈ family (Cut.low N) D, |w s| ≤ 1) :
    |Weighted.coeff N D w q| ≤ 18 * tau q ^ 3 := by
  have htau : 0 ≤ tau q := Nat.cast_nonneg _
  change |∑ s ∈ family (Cut.low N) D, ∑ t ∈ family (Cut.low N) D,
    w s * w t * block N q (Nat.lcm (modulus s) (modulus t))| ≤ _
  rw [show 18 * tau q ^ 3 = tau q * (tau q * (18 * tau q)) by ring]
  refine sum_bound hq (by positivity) ?_ ?_
  · intro s _ hs
    refine sum_eq_zero fun t _ => ?_
    have hd : ¬ Nat.lcm (modulus s) (modulus t) ∣ q :=
      fun h => hs (Nat.lcm_dvd_iff.mp h).1
    rw [block_zero N hd, mul_zero]
  intro s hs
  refine sum_bound hq (by positivity) ?_ ?_
  · intro t _ ht
    have hd : ¬ Nat.lcm (modulus s) (modulus t) ∣ q :=
      fun h => ht (Nat.lcm_dvd_iff.mp h).2
    rw [block_zero N hd, mul_zero]
  intro t ht
  rw [abs_mul, abs_mul]
  have hw' : |w s| * |w t| ≤ 1 :=
    (mul_le_of_le_one_left (abs_nonneg _) (hw s hs)).trans (hw t ht)
  exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans (block_bound hq N _)

/-- Uniform coefficient bound for the weighted progression estimate. -/
theorem coeff_le (hq : 0 < q) (hw : ∀ s ∈ family (Cut.low N) D, |w s| ≤ 1) :
    |Weighted.coeff N D w q| ≤ 36 * tau q ^ 3 :=
  (coeff_le_strong hq hw).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))

end Article169.H03
