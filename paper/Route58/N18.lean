import Route58.Base58

/-! Separation and the lower rank cutoff for positive boosted weights. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.BN18
open Finset Base58 Anchor57
variable {N p : ℕ}

/-- Positive boosted weight requires an actual first-band divisor. -/
theorem start_nonempty (hp : p ∈ hot N) : (start N p).Nonempty := by
  have h := (mem_filter.mp hp).2
  by_contra! he
  simp [BM19.boosted,he] at h

theorem prime_info (hp : p ∈ hot N) :
    p.Prime ∧ p < N ∧ Squarefree (N-p) := by
  obtain ⟨hv,hc⟩ := mem_inter.mp (mem_filter.mp hp).1
  obtain ⟨ha,hb,_,_,hs⟩ := Exceptions.conditions hc (mem_filter.mp hv).2
  exact ⟨ha,hb,hs⟩

theorem small_factor (hp : p ∈ hot N) :
    ∃ r ∈ (N-p).primeFactors, V04.size N r < 0.105 := by
  obtain ⟨r,hr⟩ := start_nonempty hp
  exact ⟨r,BM19.start_subset (prime_info hp).2.1 hr,(BM19.start_size hr).2⟩

/-- A single factor is necessarily the anchor. Two factors already contribute
at least twice the roughness bound to the logarithmic size. -/
theorem rank_iff (hp : p ∈ hot N) :
    2 ≤ (N-p).primeFactorsList.length ↔ 0.105 ≤ V04.size N (N-p) := by
  have h := (mem_filter.mp hp).1
  obtain ⟨hc,hs⟩ := BG19.clean_sizes h
  constructor
  · intro hl
    have hr := (mem_filter.mp (mem_inter.mp h).1).2
    have hsum : (∑ _ ∈ (N-p).primeFactors, (100:ℝ)/1149) ≤
        ∑ q ∈ (N-p).primeFactors, V04.size N q := sum_le_sum hr.2
    rw [sum_const,nsmul_eq_mul,hc,hs] at hsum
    have hl' : (2:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hl
    linarith only [hsum,hl']
  · intro hl
    obtain ⟨r,hr,hu⟩ := small_factor hp
    by_contra! he
    have eq : (N-p).primeFactors = {r} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hr) (by rw [card_singleton]; omega)).symm
    rw [eq,sum_singleton] at hs
    exact hu.not_ge (hs.symm ▸ hl)

theorem properties (hn : threshold ≤ N) (hp : p ∈ hot N) :
    p.Prime ∧ p < N ∧ Squarefree (N-p) ∧ 2 ≤ (N-p).primeFactorsList.length ∧
    ∃ r ∈ (N-p).primeFactors, V04.size N r < 0.105 := by
  obtain ⟨ha,hb,hs⟩ := prime_info hp
  have hl := Disjoint57.large hn (mem_filter.mp hp).1
  exact ⟨ha,hb,hs,(rank_iff hp).mpr (by linarith only [hl]),small_factor hp⟩

/-- The first-band divisor excludes the positive Richert score for every N. -/
theorem separate (N : ℕ) : Disjoint (Base57.candidates N) (Base58.hot N) := by
  refine disjoint_left.mpr fun p hp hh => ?_
  obtain ⟨r,hr,hu⟩ := small_factor hh
  linarith only [hu,(Richert57.properties hp).2.2.2.2.2 r hr]

/-- The lower rank assertion cannot hold for all even N. Here the entire
remainder is the first-band prime 3. -/
theorem rank_one_example : Even (65524 : ℕ) ∧ 65521 ∈ hot 65524 ∧
    (65524 - 65521 : ℕ).primeFactorsList.length = 1 := by
  generalize hn : (65524 : ℕ) = n
  generalize hp : (65521 : ℕ) = p
  have he : n-p = 3 := by omega
  have h3 : Nat.Prime 3 := by decide
  have hf : (n-p).primeFactors = {3} := by
    simp [he,Nat.primeFactors,Nat.primeFactorsList_prime h3]
  have hpr : p ∈ primes n :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [← hp]; norm_num⟩
  have hd : ¬ p ∣ n := by rw [← hn,← hp]; decide
  have hu : p ∈ Sift.pool n := mem_filter.mpr ⟨hpr,by omega,hd⟩
  have hl := Real.log_lt_log (by norm_num : (0:ℝ) < 3^10)
    (show (3:ℝ)^10 < n by rw [← hn]; norm_num)
  have hh := Real.log_lt_log (by rw [← hn]; norm_num : (0:ℝ) < n)
    (show (n:ℝ) < 3^11 by rw [← hn]; norm_num)
  rw [Real.log_pow,Nat.cast_ofNat] at hl hh
  have hl' : 2 < Real.log n := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)
    linarith only [hl,h,Real.log_two_gt_d9]
  have hpos : 0 < Real.log n := by linarith only [hl']
  have ha : 100/1149 ≤ V04.size n 3 := by
    rw [V04.size,le_div_iff₀ hpos,Nat.cast_ofNat]
    linarith only [hh,hpos]
  have hb : V04.size n 3 < 0.105 := by
    rw [V04.size,div_lt_iff₀ hpos,Nat.cast_ofNat]
    linarith only [hl,hpos]
  have hr : Tables.rough n (n-p) := by
    refine ⟨by omega,?_⟩
    rw [hf]
    exact fun q hq => (mem_singleton.mp hq).symm ▸ ha
  have ht : Sector.tiny n < ((n-p : ℕ):ℝ) := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
      (show (3:ℝ) ≤ 1 + Real.log n by linarith only [hl']) 12
    rw [Sector.tiny,he,Nat.cast_ofNat,div_lt_iff₀ (by positivity)]
    have hn' : (n:ℝ) = 65524 := by rw [← hn]; norm_num
    linarith only [hpow,hn']
  have hc : p ∈ Exceptions.clean n := by
    refine mem_sdiff.mpr ⟨hpr,?_⟩
    intro h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact ht.not_ge (mem_filter.mp h).2
      · exact (mem_filter.mp h).2.2 (he.symm ▸ h3.squarefree)
    · exact hd (Nat.dvd_of_mem_primeFactors h)
  have hz : Tables.level n 3 = 0 := by
    by_contra! h
    have hle := (V18.le_level_iff (N := n) (q := 3) (by decide : 1 ≤ 1)
      (by decide : 1 ≤ 24)).mp (by omega)
    change (((21:ℚ)/200:ℚ):ℝ) ≤ V04.size n 3 at hle
    norm_num at hle
    linarith only [hb,hle]
  have hs : 3 ∈ start n p := by
    rw [start,← J12a.band_hits (by decide : 0 < 16) hu hr,hf]
    exact mem_filter.mpr ⟨mem_singleton_self _,hz⟩
  refine ⟨by rw [← hn]; decide,mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨hu,hr⟩,hc⟩,?_⟩,
    by rw [he,Nat.primeFactorsList_prime h3]; rfl⟩
  rw [BM19.boosted,Base57.cost,hf,sum_singleton,BM19.start_pay hs]
  exact mul_pos (by exact_mod_cast card_pos.mpr ⟨3,hs⟩) (by linarith only [ha])

end Article169.BN18
