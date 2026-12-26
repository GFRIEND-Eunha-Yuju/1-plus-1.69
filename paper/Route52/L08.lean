import Article169

/-! Harmonic lower bounds for the one-residue Selberg denominator. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical

namespace Article169.L08
open Finset Real Sift G19 Z13 Y05

variable {N D z p : ℕ} {s t : Finset ℕ}

private def oddPart (n : ℕ) := n.primeFactors.erase 2
private def odds (p : ℕ) := a p / (1 - a p)
private def boost (s : Finset ℕ) := ∏ p ∈ s, (1 + odds p)

private theorem odds_eq (hp : 2 < p) : odds p = 1 / ((p : ℝ) - 2) := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  unfold odds a
  rw [show 1 - 1 / ((p : ℝ) - 1) = (p - 2) / ((p : ℝ) - 1) by field_simp; ring,
    div_div_div_cancel_right₀ h1.ne']

private theorem odds_pos (hp : 2 < p) : 0 < odds p := by
  rw [odds_eq hp]
  exact one_div_pos.mpr (sub_pos.mpr (by exact_mod_cast hp))

private theorem odd_spec {n : ℕ} (hp : p ∈ oddPart n) : p.Prime ∧ 2 < p := by
  have h := Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
  exact ⟨h, h.two_le.lt_of_ne (mem_erase.mp hp).1.symm⟩

private theorem boost_ge (hs : ∀ p ∈ s, 2 < p) : 1 ≤ boost s :=
  one_le_prod₀ fun p hp => le_add_of_nonneg_right (odds_pos (hs p hp)).le

/-- Allow arbitrary powers of a fixed finite set of primes. -/
private theorem smooth_bound (hs : ∀ p ∈ s, p.Prime)
    (ht : ∀ n ∈ t, n ∈ Nat.factoredNumbers s) :
    ∑ n ∈ t, (n : ℝ)⁻¹ ≤ ∏ p ∈ s, X02.factor p := by
  let f : ℕ →* ℝ :=
    { toFun := fun m => (m : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intros; simp [mul_comm] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hf s).2
  rw [filter_true_of_mem hs] at h
  rw [← sum_subtype_of_mem (fun n : ℕ => (n : ℝ)⁻¹) ht]
  exact sum_le_hasSum _ (fun n _ => by change 0 ≤ (n.val : ℝ)⁻¹; positivity) h

private theorem local_identity (hs : ∀ p ∈ s, 2 < p) :
    boost s * (modulus s : ℝ)⁻¹ * (∏ p ∈ insert 2 s, X02.factor p) = 2 * g a s := by
  have h2 : 2 ∉ s := fun h => (lt_irrefl 2) (hs 2 h)
  rw [prod_insert h2, show X02.factor 2 = 2 by norm_num [X02.factor], mul_left_comm]
  congr 1
  rw [boost, modulus, Nat.cast_prod, ← prod_inv_distrib, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  change (1 + odds p) * (p : ℝ)⁻¹ * X02.factor p = odds p
  have h : (2 : ℝ) < p := by exact_mod_cast hs p hp
  have h0 : 0 < (p : ℝ) := by linarith
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  have h2' : 0 < (p : ℝ) - 2 := by linarith
  rw [odds_eq (hs p hp), X02.factor, show 1 - (p : ℝ)⁻¹ = (p - 1) / (p : ℝ) by
    field_simp]
  field_simp
  ring

/-- Remove one copy of each odd prime. The remaining quotient may also contain twos. -/
private theorem fiber_le (hs : ∀ p ∈ s, p.Prime ∧ 2 < p)
    (ht : ∀ n ∈ t, 0 < n ∧ oddPart n = s) :
    ∑ n ∈ t, boost (oddPart n) * (n : ℝ)⁻¹ ≤ 2 * g a s := by
  let d := modulus s
  have hd (n : ℕ) (hn : n ∈ t) : d ∣ n := by
    apply (Q10.forall_dvd_iff_prod_dvd s n fun p hp => (hs p hp).1).mp
    intro p hp
    rw [← (ht n hn).2] at hp
    exact Nat.dvd_of_mem_primeFactors (mem_erase.mp hp).2
  have recover (n : ℕ) (hn : n ∈ t) : d * (n / d) = n := Nat.mul_div_cancel' (hd n hn)
  have inj : Set.InjOn (fun n => n / d) ↑t := by
    intro n hn m hm e
    exact (recover n hn).symm.trans ((congrArg (d * ·) e).trans (recover m hm))
  have hq : ∀ m ∈ t.image (fun n => n / d), m ∈ Nat.factoredNumbers (insert 2 s) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    apply Nat.mem_factoredNumbers_of_dvd _ (Nat.div_dvd_of_dvd (hd n hn))
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (ht n hn).1.ne'
    rw [← (ht n hn).2]
    intro p hp
    by_cases h : p = 2
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_erase.mpr ⟨h, hp⟩)
  have hp : ∀ p ∈ insert 2 s, Nat.Prime p := by
    intro p h
    rcases mem_insert.mp h with rfl | h
    · exact Nat.prime_two
    exact (hs p h).1
  have ho : ∀ p ∈ s, 2 < p := fun p h => (hs p h).2
  have hb := zero_le_one.trans (boost_ge ho)
  rw [← local_identity ho]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (smooth_bound hp hq) (by positivity))
  rw [sum_image inj, mul_sum]
  refine sum_le_sum fun n hn => le_of_eq ?_
  rw [(ht n hn).2, mul_assoc, ← mul_inv, ← Nat.cast_mul]
  change boost s * (n : ℝ)⁻¹ = boost s * ((d * (n / d) : ℕ) : ℝ)⁻¹
  rw [recover n hn]

/-- Separate the eligible part of each radical from the odd prime divisors of N. -/
private def key (N n : ℕ) :=
  ((oddPart n).filter (fun p => ¬p ∣ N), (oddPart n).filter (· ∣ N))

private theorem key_mem (hN : N ≠ 0) (hD : Cut.low N - 1 ≤ D)
    {n : ℕ} (hn : n ∈ Icc 1 (Cut.low N - 1)) :
    key N n ∈ support N D ×ˢ (X02.divisors N).powerset := by
  obtain ⟨hn0, hnz⟩ := mem_Icc.mp hn
  have hprime : (key N n).1 ⊆ primes (Cut.low N) := by
    intro p hp
    have hm := (mem_filter.mp hp).1
    have hle := Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (mem_erase.mp hm).2)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (odd_spec hm).1⟩
  have hdiv : modulus (key N n).1 ∣ n := by
    have hs : (key N n).1 ⊆ n.primeFactors := (filter_subset _ _).trans (erase_subset _ _)
    exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) hs) (Nat.prod_primeFactors_dvd n)
  have hle := (Nat.le_of_dvd hn0 hdiv).trans (hnz.trans hD)
  refine mem_product.mpr ⟨mem_filter.mpr ⟨Y15.mem_family.mpr ⟨hprime, hle⟩, ?_⟩,
    mem_powerset.mpr ?_⟩
  · exact fun p hp => mem_filter.mpr ⟨hprime hp, (mem_filter.mp hp).2⟩
  · intro p hp
    obtain ⟨h, hd⟩ := mem_filter.mp hp
    obtain ⟨hpr, ho⟩ := odd_spec h
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hd, hN⟩, ho⟩

private theorem split_le (he : Even N) (hs : s ∈ support N D)
    (ht : t ∈ (X02.divisors N).powerset) (z : ℕ) :
    (∑ n ∈ Icc 1 z with key N n = (s, t), boost (oddPart n) * (n : ℝ)⁻¹) ≤
      2 * g a s * g a t := by
  have h₁ (p : ℕ) (hp : p ∈ s) : p.Prime ∧ ¬p ∣ N := by
    obtain ⟨h, hd⟩ := mem_filter.mp ((mem_filter.mp hs).2 hp)
    exact ⟨(mem_filter.mp h).2, hd⟩
  have h₂ (p : ℕ) (hp : p ∈ t) := mem_powerset.mp ht hp
  have hdis : Disjoint s t := disjoint_left.mpr fun p h k =>
    (h₁ p h).2 (Nat.dvd_of_mem_primeFactors (mem_filter.mp (h₂ p k)).1)
  have ho : ∀ p ∈ s ∪ t, p.Prime ∧ 2 < p := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨hpr, hd⟩ := h₁ p h
      exact ⟨hpr, hpr.two_le.lt_of_ne fun e => hd (e ▸ even_iff_two_dvd.mp he)⟩
    exact ⟨X02.divisor_prime (h₂ p h), (mem_filter.mp (h₂ p h)).2⟩
  have hg : g a (s ∪ t) = g a s * g a t := prod_union hdis
  rw [mul_assoc, ← hg]
  apply fiber_le ho
  intro n hn
  obtain ⟨hi, hk⟩ := mem_filter.mp hn
  refine ⟨(mem_Icc.mp hi).1, ?_⟩
  have h := congrArg (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2) hk
  change (key N n).1 ∪ (key N n).2 = s ∪ t at h
  rw [← h]
  ext p
  simp only [key, mem_union, mem_filter]
  tauto

private theorem divisors_eq (N : ℕ) :
    (∑ s ∈ (X02.divisors N).powerset, g a s) =
      ∏ p ∈ X02.divisors N, ((p : ℝ) - 1) / (p - 2) := by
  unfold g
  rw [← prod_one_add]
  refine prod_congr rfl fun p hp => ?_
  have ho := (mem_filter.mp hp).2
  have h : (2 : ℝ) < p := by exact_mod_cast ho
  change 1 + odds p = _
  rw [odds_eq ho]
  have h2 : 0 < (p : ℝ) - 2 := by linarith
  field_simp
  ring

private theorem weighted_le (hN : N ≠ 0) (he : Even N) (hD : Cut.low N - 1 ≤ D) :
    (∑ n ∈ Icc 1 (Cut.low N - 1), boost (oddPart n) * (n : ℝ)⁻¹) ≤
      2 * G (support N D) * ∏ p ∈ X02.divisors N, ((p : ℝ) - 1) / (p - 2) := by
  rw [← sum_fiberwise_of_maps_to (fun _ hn => key_mem hN hD hn), sum_product, ← divisors_eq]
  unfold G mass
  rw [mul_assoc, sum_mul, mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [← mul_assoc, mul_sum]
  exact sum_le_sum fun t ht => split_le he hs ht _

private theorem harmonic_lower (z : ℕ) :
    log z ≤ ∑ n ∈ Icc 1 (z - 1), (n : ℝ)⁻¹ := by
  cases z with
  | zero => simp
  | succ n =>
    simpa only [Nat.succ_sub_one, Nat.cast_succ, harmonic_eq_sum_Icc, Rat.cast_sum,
      Rat.cast_inv, Rat.cast_natCast] using log_add_one_le_harmonic n

theorem harmonic_le (hN : N ≠ 0) (he : Even N) (hD : Cut.low N - 1 ≤ D) :
    (∑ n ∈ Icc 1 (Cut.low N - 1), (n : ℝ)⁻¹) ≤
      2 * G (support N D) * ∏ p ∈ X02.divisors N, ((p : ℝ) - 1) / (p - 2) :=
  by
    refine le_trans ?_ (weighted_le hN he hD)
    exact sum_le_sum fun n _ => le_mul_of_one_le_left (by positivity)
      (boost_ge fun _ hp => (odd_spec hp).2)

private theorem G_nonneg (he : Even N) (D : ℕ) : 0 ≤ G (support N D) := by
  refine sum_nonneg fun s hs => prod_nonneg fun p hp => ?_
  obtain ⟨h, hd⟩ := mem_filter.mp ((mem_filter.mp hs).2 hp)
  exact (odds_pos ((mem_filter.mp h).2.two_le.lt_of_ne
    (fun e => hd (e ▸ even_iff_two_dvd.mp he)))).le

/-- The singular series compensates for all odd primes omitted from the support. -/
theorem G_lower (he : Even N) (hD : Cut.low N - 1 ≤ D) :
    C2 / 2 * log (Cut.low N) ≤ CN N * G (support N D) := by
  by_cases hN : N = 0
  · rw [hN, show Cut.low 0 = 0 by
      simp [Cut.low, Cut.z, ordinary, Real.zero_rpow], Nat.cast_zero, log_zero, mul_zero]
    subst N
    exact mul_nonneg (by linarith only [Sector.cn 0]) (G_nonneg he D)
  have hc := (show (0 : ℝ) < C2 from lt_trans (by norm_num) P13.c2)
  have h := (harmonic_lower _).trans (harmonic_le hN he hD)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C2 / 2)).trans_eq ?_
  change _ = (C2 * ∏ p ∈ X02.divisors N, ((p : ℝ) - 1) / (p - 2)) * _
  ring

private theorem cn_two_pow (k : ℕ) : CN (2^k) = C2 := by
  by_cases hk : k = 0
  · simp [hk, CN]
  rw [CN, Nat.primeFactors_pow 2 hk, Nat.prime_two.primeFactors]
  rw [show ({2} : Finset ℕ).filter (fun p => 2 < p) = ∅ by decide, prod_empty, mul_one]

/-- At powers of two the harmonic comparison gives the coefficient one half. -/
theorem G_two_pow (k : ℕ) (hD : Cut.low (2^k) - 1 ≤ D) :
    (1/2 : ℝ) * log (Cut.low (2^k)) ≤ G (support (2^k) D) := by
  by_cases hk : k = 0
  · subst k
    have hz : Cut.low 1 = 1 := by simp [Cut.low, Cut.z]
    have he : early 1 = ∅ := by rw [early, hz]; decide
    rw [pow_zero, hz, Nat.cast_one, log_one, mul_zero]
    refine sum_nonneg fun s hs => ?_
    have hem := (mem_filter.mp hs).2
    rw [he, subset_empty] at hem
    simp [hem, g]
  have he : Even (2^k : ℕ) := even_iff_two_dvd.mpr (dvd_pow dvd_rfl hk)
  have h := G_lower he hD
  rw [cn_two_pow, div_eq_mul_one_div, mul_assoc] at h
  exact le_of_mul_le_mul_left h (lt_trans (by norm_num) P13.c2)

theorem G_two_pow_040 (k : ℕ) (hD : Cut.low (2^k) - 1 ≤ D) :
    (0.40 : ℝ) * log (Cut.low (2^k)) ≤ G (support (2^k) D) := by
  have h : 0 ≤ log (Cut.low (2^k)) := by
    have hz : 0 < Cut.low (2^k) := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
    exact log_nonneg (by exact_mod_cast (show 1 ≤ Cut.low (2^k) from hz))
  exact (mul_le_mul_of_nonneg_right (by norm_num : (0.40 : ℝ) ≤ 1/2) h).trans (G_two_pow k hD)

end Article169.L08
