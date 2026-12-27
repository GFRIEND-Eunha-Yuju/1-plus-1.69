import Close88
import A88N05
import C86N16

/-! The basic Chen inequality and the ordered triple left by the one-third cut. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
open scoped Classical
namespace Article169.C89N03
open Finset
open V04 (size)
variable {N p : ℕ}

/-- Number of distinct prime factors below the one-third cut, summed over survivors. -/
def M (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N,
    (((N-p).primeFactors.filter fun q => size N q < 1/3).card : ℝ)

/-- Clean non-P₂ complements with fewer than two distinct small prime factors. -/
def T (N : ℕ) : Finset ℕ :=
  (Base57.clean N).filter fun p => ¬ Two (N-p) ∧
    ((N-p).primeFactors.filter fun q => size N q < 1/3).card < 2

open private Article169.C86N16.split_three Article169.C86N16.inc from C86N16

/-- On T there are exactly three distinct prime factors, exactly one below the cut. -/
theorem T_ranks (hn : threshold ≤ N) (hp : p ∈ T N) :
    (N-p).primeFactors.card = 3 ∧
    ((N-p).primeFactors.filter fun q => size N q < 1/3).card = 1 := by
  obtain ⟨hc, hnt, hsmall⟩ := mem_filter.mp hp
  obtain ⟨hv, hexc⟩ := mem_inter.mp hc
  have hr := (mem_filter.mp hv).2
  have hlive : p ∈ Angle.live N := mem_filter.mpr ⟨hexc, hr, hnt⟩
  obtain ⟨hcard, hsum⟩ := BG19.clean_sizes hc
  obtain ⟨hpr, hpn, _⟩ := Exceptions.conditions hexc hr
  let F := (N-p).primeFactors
  let B := F.filter fun q => size N q < 1/3
  have hsub : B ⊆ F := filter_subset _ _
  have hmin : 3 ≤ F.card := (Pricing.live_rank hn hlive).1.trans_eq hcard.symm
  have htotal : ∑ q ∈ F, size N q < 1 := by
    refine hsum.trans_lt ?_
    rw [size, div_lt_one (Real.log_pos (by exact_mod_cast (show 1 < N from above hn)))]
    exact Real.log_lt_log (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpn))
      (Nat.cast_lt.mpr (Nat.sub_lt (hpr.pos.trans hpn) hpr.pos))
  have hbig : (F \ B).card < 3 := by
    have h : (∑ _q ∈ F \ B, (1/3 : ℝ)) < 1 := by
      refine lt_of_le_of_lt (sum_le_sum (g := size N) ?_) ?_
      · intro q hq
        obtain ⟨hqF, hqB⟩ := mem_sdiff.mp hq
        exact le_of_not_gt fun hlt => hqB (mem_filter.mpr ⟨hqF, hlt⟩)
      · refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sdiff_subset ?_) htotal
        exact fun q hq _ => le_trans (by norm_num : (0:ℝ) ≤ 100/1149) (hr.2 q hq)
    rw [sum_const, nsmul_eq_mul] at h
    have h' : ((F \ B).card : ℝ) < 3 := by linarith only [h]
    exact_mod_cast h'
  have hadd := card_sdiff_add_card_eq_card hsub
  change B.card < 2 at hsmall
  change F.card = 3 ∧ B.card = 1
  omega

/-- Strict order puts the largest factor in the open band used for switching. -/
theorem T_factors (hn : threshold ≤ N) (hp : p ∈ T N) :
    ∃ r s t : ℕ, r * s * t = N-p ∧ r < s ∧ s < t ∧
      r ∈ primes N ∧ s ∈ primes N ∧ t ∈ primes N ∧
      100/1149 ≤ size N r ∧ size N r < 1/3 ∧ 1/3 ≤ size N s ∧
      t ∈ A88N05.abovePrimes N (1/3) := by
  obtain ⟨hcard, hsmall⟩ := T_ranks hn hp
  obtain ⟨r, s, t, hrs, hst, hF⟩ := Article169.C86N16.split_three hcard
  obtain ⟨hv, hexc⟩ := mem_inter.mp (mem_filter.mp hp).1
  have hrough := (mem_filter.mp hv).2
  obtain ⟨hp', hpn, _, _, hsq⟩ := Exceptions.conditions hexc hrough
  have hlt := Nat.sub_lt (hp'.pos.trans hpn) hp'.pos
  have inPrimes (q : ℕ) (hq : q ∈ (N-p).primeFactors) : q ∈ primes N := by
    obtain ⟨hq', hd, hnz⟩ := Nat.mem_primeFactors.mp hq
    exact mem_filter.mpr ⟨mem_range.mpr
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hd).trans_lt hlt), hq'⟩
  have hr : r ∈ (N-p).primeFactors := by simp [hF]
  have hs : s ∈ (N-p).primeFactors := by simp [hF]
  have ht : t ∈ (N-p).primeFactors := by simp [hF]
  have hprod : r * s * t = N-p := by
    simpa [hF, hrs.ne, hst.ne, (hrs.trans hst).ne, mul_assoc] using
      Nat.prod_primeFactors_of_squarefree hsq
  have hrs' := Article169.C86N16.inc hn (Nat.prime_of_mem_primeFactors hr).pos hrs
  have hst' := Article169.C86N16.inc hn (Nat.prime_of_mem_primeFactors hs).pos hst
  have hslo : 1/3 ≤ size N s := by
    by_contra! h
    exact hrs.ne (card_le_one_iff.mp hsmall.le
      (mem_filter.mpr ⟨hr, hrs'.trans h⟩) (mem_filter.mpr ⟨hs, h⟩))
  have htlo := hslo.trans_lt hst'
  have hrhi : size N r < 1/3 := by
    obtain ⟨q, hq⟩ := card_pos.mp (zero_lt_one.trans_eq hsmall.symm)
    obtain ⟨hq, hqlo⟩ := mem_filter.mp hq
    rw [hF, mem_insert, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hqlo
    · exact False.elim (hslo.not_gt hqlo)
    · exact False.elim (htlo.le.not_gt hqlo)
  refine ⟨r, s, t, hprod, hrs, hst, inPrimes r hr, inPrimes s hs, inPrimes t ht,
    hrough.2 r hr, hrhi, hslo, ?_⟩
  obtain ⟨htN, htpr⟩ := mem_filter.mp (inPrimes t ht)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp htN)), htpr, ?_⟩
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hlog := (lt_div_iff₀ (Real.log_pos hN)).mp htlo
  rw [← Real.log_rpow (zero_lt_one.trans hN)] at hlog
  exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _)
    (Nat.cast_pos.mpr htpr.pos)).mp hlog

/-- The same factorization with the rounded lower endpoint. -/
theorem T_structure (hn : threshold ≤ N) (hp : p ∈ T N) :
    ∃ r s t : ℕ, r * s * t = N-p ∧ r < s ∧ s < t ∧
      r ∈ primes N ∧ s ∈ primes N ∧ t ∈ primes N ∧
      0.0870322 ≤ size N r ∧ size N r < 1/3 ∧ 1/3 ≤ size N s ∧
      t ∈ A88N05.abovePrimes N (1/3) := by
  obtain ⟨r, s, t, hprod, hrs, hst, hr, hs, ht, hlo, hrest⟩ := T_factors hn hp
  exact ⟨r, s, t, hprod, hrs, hst, hr, hs, ht, le_trans (by norm_num) hlo, hrest⟩

/-- The small-factor sum and the triple correction pay two on every clean
survivor outside the prime and semiprime contribution. -/
theorem chen_clean (hn : threshold ≤ N) :
    2 * ((Base57.clean N).card : ℝ) ≤
      2 * (D12 N : ℝ) + M N + ((T N).card : ℝ) := by
  let f (p : ℕ) := ((N-p).primeFactors.filter fun q => size N q < 1/3).card
  have h : (∑ _p ∈ Base57.clean N, (2 : ℝ)) ≤
      ∑ p ∈ Base57.clean N, (2 * (if Two (N-p) then (1 : ℝ) else 0) +
        (f p : ℝ) + (if ¬ Two (N-p) ∧ f p < 2 then (1 : ℝ) else 0)) := by
    refine sum_le_sum fun p hp => ?_
    by_cases htwo : Two (N-p)
    · rw [ite_eq_left htwo, ite_eq_right (show ¬ (¬ Two (N-p) ∧ f p < 2) from fun h => h.1 htwo)]
      simp only [mul_one, add_zero]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [ite_eq_right htwo]
    by_cases hf : f p < 2
    · have ht : p ∈ T N := mem_filter.mpr ⟨hp, htwo, hf⟩
      have h1 : f p = 1 := (T_ranks hn ht).2
      rw [ite_eq_left (And.intro htwo hf), h1]
      norm_num
    rw [ite_eq_right (show ¬ (¬ Two (N-p) ∧ f p < 2) from fun h => hf h.2)]
    simp only [mul_zero, zero_add, add_zero]
    exact_mod_cast (le_of_not_gt hf)
  rw [sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ), sum_add_distrib,
    sum_add_distrib, ← mul_sum, sum_boole, sum_boole] at h
  have hd : (((Base57.clean N).filter fun p => Two (N-p)).card : ℝ) ≤ (D12 N : ℝ) := by
    apply Nat.cast_le.mpr
    refine card_le_card ?_
    intro p hp
    obtain ⟨hc, ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hc).2).1, ht⟩
  have hm : (∑ p ∈ Base57.clean N, (f p : ℝ)) ≤ M N :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) hm) le_rfl)

/-- The original exceptional-set bound gives the stronger error with exponent 107. -/
theorem chen_sharp (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card : ℝ) ≤
      2 * (D12 N : ℝ) + M N + ((T N).card : ℝ) + 2 * H N / 10^107 := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hrem : V20.survivors N \ Base57.clean N ⊆ Exceptions.removed N := by
    intro p hp
    obtain ⟨hv, hc⟩ := mem_sdiff.mp hp
    have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hv).1).1
    exact by_contra fun h => hc (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hpr, h⟩⟩)
  have herr : ((V20.survivors N \ Base57.clean N).card : ℝ) ≤ H N / 10^107 :=
    (Nat.cast_le.mpr (card_le_card hrem)).trans (Exceptions.removed_card hn)
  have hcard : ((V20.survivors N \ Base57.clean N).card : ℝ) +
      ((Base57.clean N).card : ℝ) = ((V20.survivors N).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  linarith only [hcard, herr, chen_clean hn]

/-- Basic Chen inequality in the even-number setting. The counting step itself
does not need parity, as shown in `chen_sharp`. -/
theorem chen (hn : threshold ≤ N) (he : Even N) :
    2 * ((V20.survivors N).card : ℝ) ≤
      2 * (D12 N : ℝ) + M N + ((T N).card : ℝ) + 2 * H N / 10^100 := by
  have _ := he
  linarith only [chen_sharp hn, P13.hpos (above hn)]

#print axioms T_ranks
#print axioms T_factors
#print axioms T_structure
#print axioms chen_clean
#print axioms chen_sharp
#print axioms chen

end Article169.C89N03
