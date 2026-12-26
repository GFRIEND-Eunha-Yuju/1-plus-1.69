import Route57.Base57

/-! For squarefree complements of rank three at most two marks are below
the Richert cutoff. Clipping individual payments therefore leaves just
one pair correction in the expansion of the positive part. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
open scoped Classical
namespace Article169.BG19
open Finset Sift Tables Base57
variable {N p q r s t : ℕ}

private theorem clean_facts (hp : p ∈ clean N) :
    p ∈ Exceptions.clean N ∧ rough N (N-p) :=
  ⟨(mem_inter.mp hp).2, (mem_filter.mp (mem_inter.mp hp).1).2⟩

private theorem trio_clean (hp : p ∈ trios N) : p ∈ clean N := by
  have h := (mem_filter.mp hp).1
  exact mem_inter.mpr ⟨F01.core_subset_survivors N (F01.live_subset_core N h),
    (mem_filter.mp h).1⟩

theorem clean_sizes (hp : p ∈ clean N) :
    (N-p).primeFactors.card = (N-p).primeFactorsList.length ∧
      ∑ q ∈ (N-p).primeFactors, V04.size N q = V04.size N (N-p) := by
  obtain ⟨hc,hr⟩ := clean_facts hp
  have hsq := (Exceptions.conditions hc hr).2.2.2.2
  refine ⟨List.toFinset_card_of_nodup hsq.nodup_primeFactorsList,?_⟩
  have hne : ∀ q ∈ (N-p).primeFactors, (q : ℝ) ≠ 0 := fun _ hq => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
  unfold V04.size
  rw [← sum_div, ← Real.log_prod hne, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]

/-- The exact logarithmic rank bound before replacing the complement size by one. -/
theorem cost_rank (hp : p ∈ clean N) :
    ((N-p).primeFactorsList.length : ℝ) * y - V04.size N (N-p) ≤ cost N p := by
  obtain ⟨hc,hs⟩ := clean_sizes hp
  rw [← hc, ← hs, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_right _ _

/-- The rank restriction follows already from a nonnegative score on clean points. -/
theorem clean_rank (hp : p ∈ clean N) (h : 0 ≤ score N p) :
    1 ≤ (N-p).primeFactorsList.length ∧ (N-p).primeFactorsList.length ≤ 3 := by
  obtain ⟨hc,hr⟩ := clean_facts hp
  obtain ⟨hpr,hN,_⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpr.pos.trans hN) hpr.pos
  have hs : V04.size N (N-p) < 1 := by
    rw [V04.size, div_lt_one (Real.log_pos (by exact_mod_cast hr.1.trans hm))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hr.1) (by exact_mod_cast hm)
  constructor
  · have he := Nat.prod_primeFactorsList (Nat.sub_ne_zero_of_lt hN)
    have hg := hr.1
    by_contra! hk
    have he' := List.length_eq_zero_iff.mp (show (N-p).primeFactorsList.length = 0 by omega)
    rw [he',List.prod_nil] at he
    omega
  · by_contra! hk
    have hk' : (4 : ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hk
    have hb := cost_rank hp
    unfold score at h
    unfold y at hb
    linarith only [hs,hk',hb,h]

theorem candidate_rank (hp : p ∈ candidates N) :
    1 ≤ (N-p).primeFactorsList.length ∧ (N-p).primeFactorsList.length ≤ 3 :=
  clean_rank (mem_filter.mp hp).1 (mem_filter.mp hp).2.2.le

theorem factor_floor (h : 0 < score N p) (hq : q ∈ (N-p).primeFactors) :
    0.1165 < V04.size N q := by
  have hb := single_le_sum (f := pay N) (fun _ _ => le_max_left _ _) hq
  have he : y - V04.size N q ≤ cost N p := (le_max_right _ _).trans hb
  unfold score at h
  unfold y at he
  linarith only [h,he]

theorem minFac_gt (hp : p ∈ candidates N) :
    (N:ℝ) ^ (0.1165:ℝ) < ((N-p).minFac : ℝ) := by
  obtain ⟨hc,_,hs⟩ := mem_filter.mp hp
  have hm := (clean_facts hc).2.1
  have hn : (1:ℝ) < N := by exact_mod_cast hm.trans_le (Nat.sub_le N p)
  have hpr := Nat.minFac_prime hm.ne'
  have h := factor_floor hs (Nat.mem_primeFactors.mpr
    ⟨hpr,Nat.minFac_dvd _,(zero_lt_one.trans hm).ne'⟩)
  rw [V04.size, lt_div_iff₀ (Real.log_pos hn), ← Real.log_rpow (zero_lt_one.trans hn)] at h
  exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hn) _)
    (by exact_mod_cast hpr.pos)).mp h

theorem rank_three (hn : threshold ≤ N) (hp : p ∈ candidates N)
    (hf : ¬ Fits b170 (N-p)) (hh : ¬ Sector.high (N-p) N) :
    (N-p).primeFactorsList.length = 3 ∧ p ∈ trios N := by
  obtain ⟨hc,hr⟩ := clean_facts (mem_filter.mp hp).1
  have hcore : p ∈ Thin.core N := mem_filter.mpr ⟨hc,hr,hh⟩
  have live : p ∈ Angle.live N :=
    mem_filter.mpr ⟨hc,hr,fun ht => hf ((CoreFits.two_iff hn hcore).mp ht)⟩
  have h := le_antisymm (candidate_rank hp).2 (Pricing.live_rank hn live).1
  exact ⟨h,mem_filter.mpr ⟨live,h⟩⟩

/-- Distinct prime divisors below the sixteenth edge. -/
def lowFactors (N p : ℕ) := (N-p).primeFactors.filter fun q => level N q < 16

theorem cost_low (N p : ℕ) : cost N p = ∑ q ∈ lowFactors N p, pay N q := by
  symm
  apply sum_filter_of_ne
  intro q _ h
  by_contra! hh
  have he : y ≤ V04.size N q := F04.level16_iff.mp hh
  exact h (max_eq_left (sub_nonpos.mpr he))

theorem two_low (hn : threshold ≤ N) (hp : p ∈ trios N) : (lowFactors N p).card ≤ 2 := by
  obtain ⟨hc,hs⟩ := clean_sizes (trio_clean hp)
  rw [(mem_filter.mp hp).2] at hc
  by_contra! h
  have he : lowFactors N p = (N-p).primeFactors :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hb : V04.size N (N-p) ≤ ∑ _q ∈ (N-p).primeFactors, (0.2945:ℝ) := by
    rw [← hs]
    refine sum_le_sum fun q hq => ?_
    rw [← he] at hq
    exact le_of_not_gt fun hh => (mem_filter.mp hq).2.not_ge (V20.level_ge hh.le)
  rw [sum_const, nsmul_eq_mul, hc] at hb
  norm_num at hb
  have hl := Z18.live_log_lower hn (mem_filter.mp hp).1
  unfold V04.size at hb
  linarith only [hb,hl]

/-- Saturate every individual deduction at the entire initial credit. -/
def clipped (N q : ℕ) := min (pay N q) 0.178
def refund (N : ℕ) (u : Finset ℕ) := max ((∑ q ∈ u, clipped N q) - 0.178) 0
def trioCount (N d : ℕ) : ℝ := ((trios N).filter fun p => d ∣ N-p).card

private theorem clipped_score (N : ℕ) (u : Finset ℕ) :
    max (0.178 - ∑ q ∈ u, pay N q) 0 = max (0.178 - ∑ q ∈ u, clipped N q) 0 := by
  by_cases h : ∀ q ∈ u, pay N q ≤ 0.178
  · rw [show ∑ q ∈ u, clipped N q = ∑ q ∈ u, pay N q from
      sum_congr rfl fun q hq => min_eq_left (h q hq)]
  push Not at h
  obtain ⟨q,hq,h⟩ := h
  have ha := single_le_sum (f := pay N) (fun _ _ => le_max_left _ _) hq
  have hb := single_le_sum (f := clipped N)
    (fun _ _ => le_min (le_max_left _ _) (by norm_num)) hq
  rw [clipped, min_eq_right h.le] at hb
  rw [max_eq_right (sub_nonpos.mpr (h.le.trans ha)), max_eq_right (sub_nonpos.mpr hb)]

private theorem two_mark (N : ℕ) (u : Finset ℕ) (hu : u.card ≤ 2) :
    max (0.178 - ∑ q ∈ u, pay N q) 0 =
      0.178 - (∑ q ∈ u, clipped N q) + ∑ v ∈ u.powersetCard 2, refund N v := by
  rw [clipped_score]
  rcases hu.eq_or_lt with h | h
  · have he : u.powersetCard 2 = {u} := by
      ext v
      rw [mem_powersetCard,mem_singleton]
      exact ⟨fun ⟨hv,he⟩ => eq_of_subset_of_card_le hv (by omega),
        fun he => he.symm ▸ ⟨Subset.rfl,h⟩⟩
    rw [he,sum_singleton,refund,max_def,max_def]
    split_ifs <;> linarith
  · rw [powersetCard_eq_empty.mpr h,sum_empty,add_zero]
    apply max_eq_left
    apply sub_nonneg.mpr
    have hb : (∑ q ∈ u, clipped N q) ≤ ∑ _q ∈ u, (0.178:ℝ) :=
      sum_le_sum fun _ _ => min_le_right _ _
    rw [sum_const,nsmul_eq_mul] at hb
    have hc : (u.card:ℝ) ≤ 1 := by exact_mod_cast (show u.card ≤ 1 by omega)
    linarith only [hc,hb]

private theorem late_prime (hq : q ∈ G19.late N) : q.Prime :=
  (F18.mem_late.mp (mem_filter.mp hq).1).1

theorem low_eq (hn : threshold ≤ N) (hp : p ∈ trios N) :
    lowFactors N p = (G19.late N).filter fun q => q ∣ N-p := by
  obtain ⟨hpool,hr⟩ := mem_filter.mp (mem_inter.mp (trio_clean hp)).1
  ext q
  rw [lowFactors,mem_filter,mem_filter]
  constructor
  · rintro ⟨hq,hl⟩
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact ⟨mem_filter.mpr ⟨(F09.level_iff_late hn hr hq).mp hl,
      F11.not_dvd_of_hit hpool hpr hd⟩,hd⟩
  · rintro ⟨hl,hd⟩
    have hq := Nat.mem_primeFactors.mpr ⟨late_prime hl,hd,(zero_lt_one.trans hr.1).ne'⟩
    exact ⟨hq,(F09.level_iff_late hn hr hq).mpr (mem_filter.mp hl).1⟩

private theorem pair_eq (N m : ℕ) :
    ((G19.late N).filter fun q => q ∣ m).powersetCard 2 =
      ((G19.late N).powersetCard 2).filter fun u => modulus u ∣ m := by
  ext u
  rw [mem_powersetCard,mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    have hl := hs.trans (filter_subset _ _)
    exact ⟨⟨hl,hc⟩,(Q10.forall_dvd_iff_prod_dvd u m (fun _ h => late_prime (hl h))).mp
      (fun _ h => (mem_filter.mp (hs h)).2)⟩
  · rintro ⟨⟨hs,hc⟩,hd⟩
    have he := (Q10.forall_dvd_iff_prod_dvd u m (fun _ h => late_prime (hs h))).mpr hd
    exact ⟨fun q h => mem_filter.mpr ⟨hs h,he q h⟩,hc⟩

theorem trio_price (hn : threshold ≤ N) (hp : p ∈ trios N) :
    max (score N p) 0 = 0.178 -
      (∑ q ∈ (G19.late N).filter (fun q => q ∣ N-p), clipped N q) +
      ∑ u ∈ ((G19.late N).powersetCard 2).filter (fun u => modulus u ∣ N-p), refund N u := by
  rw [score,cost_low,two_mark N _ (two_low hn hp),low_eq hn hp,pair_eq]

private theorem transpose {α : Type} (N : ℕ) (u : Finset α) (d : α → ℕ) (w : α → ℝ) :
    (∑ p ∈ trios N, ∑ q ∈ u.filter (fun q => d q ∣ N-p), w q) =
      ∑ q ∈ u, w q * trioCount N (d q) := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

/-- Exact signed expansion of the positive part into counts of rank-three
complements with zero, one or two prescribed prime divisors. -/
theorem due_expansion (hn : threshold ≤ N) :
    due N = 0.178 * ((trios N).card:ℝ) -
      (∑ q ∈ G19.late N, clipped N q * trioCount N q) +
      ∑ u ∈ (G19.late N).powersetCard 2, refund N u * trioCount N (modulus u) := by
  unfold due
  rw [sum_congr rfl (fun p hp => trio_price hn hp),sum_add_distrib,sum_sub_distrib,
    sum_const,nsmul_eq_mul,mul_comm,transpose N (G19.late N) (fun q => q) (clipped N),
    transpose N _ modulus (refund N)]

/-- The pair credit vanishes at and beyond the product cutoff. -/
theorem refund_support (hn : threshold ≤ N) {u : Finset ℕ}
    (hu : u ∈ (G19.late N).powersetCard 2) (h : refund N u ≠ 0) :
    V04.size N (modulus u) < 0.411 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have hb : (∑ q ∈ u, clipped N q) ≤ ∑ q ∈ u, (y - V04.size N q) := by
    refine sum_le_sum fun q hq => (min_le_left _ _).trans ?_
    have he := (F18.low_iff (above hn) (late_prime (hs hq))).mpr
      (F18.mem_late.mp (mem_filter.mp (hs hq)).1).2.2
    have ha : V04.size N q < y := lt_of_not_ge fun ha => he.not_ge (V20.level_ge ha)
    exact (max_eq_right (sub_nonneg.mpr ha.le)).le
  have hne : ∀ q ∈ u, (q : ℝ) ≠ 0 := fun _ hq => by
    exact_mod_cast (late_prime (hs hq)).ne_zero
  have he : 0.178 < ∑ q ∈ u, clipped N q :=
    lt_of_not_ge fun ha => h (max_eq_right (sub_nonpos.mpr ha))
  unfold V04.size at hb ⊢
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc,← sum_div,← Real.log_prod hne,← Nat.cast_prod] at hb
  rw [modulus,Nat.cast_prod]
  norm_num [y] at hb
  linarith only [he,hb]

theorem due_short (hn : threshold ≤ N) :
    due N = 0.178 * ((trios N).card:ℝ) -
      (∑ q ∈ G19.late N, clipped N q * trioCount N q) +
      ∑ u ∈ ((G19.late N).powersetCard 2).filter (fun u => V04.size N (modulus u) < 0.411),
        refund N u * trioCount N (modulus u) := by
  rw [due_expansion hn]
  congr 1
  symm
  exact sum_filter_of_ne fun _ hu h => refund_support hn hu (left_ne_zero_of_mul h)

/-- On an ordered triple the last prime is free. The two remaining primes
give the three possible regions, with the joint cutoff at 0.411. -/
theorem trio_regions (hn : threshold ≤ N) (hp : p ∈ trios N)
    (hf : (N-p).primeFactorsList = [r,s,t]) :
    cost N p = (if y ≤ V04.size N r then 0 else if y ≤ V04.size N s then
      y - V04.size N r else 0.589 - (V04.size N r + V04.size N s)) ∧
    max (score N p) 0 = (if y ≤ V04.size N r then 0.178 else if y ≤ V04.size N s then
      max (V04.size N r - 0.1165) 0 else max (V04.size N r + V04.size N s - 0.411) 0) := by
  obtain ⟨hc,hr⟩ := clean_facts (trio_clean hp)
  have hsq := (Exceptions.conditions hc hr).2.2.2.2
  have ho := ((Nat.primeFactorsList_sorted _).sortedLT_of_nodup hsq.nodup_primeFactorsList).pairwise
  rw [hf] at ho
  have hrs := (List.pairwise_cons.mp ho).1 s (by simp)
  have hst := (List.pairwise_cons.mp ho.tail).1 t (by simp)
  have hfac : (N-p).primeFactors = {r,s,t} := by
    ext a
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList,hf]
    simp
  have hm : ∀ a b : ℕ, a ∈ (N-p).primeFactors → a < b → V04.size N a ≤ V04.size N b := by
    intro a b ha hab
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors ha).pos)
        (by exact_mod_cast hab.le)) (Real.log_pos (by exact_mod_cast above hn)).le
  have h₁ := hm r s (by simp [hfac]) hrs
  have h₂ := hm s t (by simp [hfac]) hst
  have ht : y ≤ V04.size N t := by
    have h := (clean_sizes (trio_clean hp)).2
    rw [hfac,sum_insert (by simp [hrs.ne,(hrs.trans hst).ne]),sum_insert
      (by simp [hst.ne]),sum_singleton] at h
    have hl : 1 - 1 / 18384000 < V04.size N (N-p) :=
      Z18.live_log_lower hn (mem_filter.mp hp).1
    unfold y
    linarith only [h,h₁,h₂,hl]
  have he : cost N p = pay N r + pay N s := by
    rw [cost,hfac,sum_insert (by simp [hrs.ne,(hrs.trans hst).ne]),sum_insert
      (by simp [hst.ne]),sum_singleton,show pay N t = 0 from max_eq_left (sub_nonpos.mpr ht),
      add_zero]
  rw [score,he,pay,pay]
  split_ifs with ha hb
  · rw [max_eq_left (sub_nonpos.mpr ha),max_eq_left (sub_nonpos.mpr (ha.trans h₁))]
    norm_num
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge ha)),
      max_eq_left (sub_nonpos.mpr hb),add_zero]
    rw [show (0.178:ℝ) - (y - V04.size N r) = V04.size N r - 0.1165 by unfold y; ring]
    exact ⟨rfl,rfl⟩
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge ha)),
      max_eq_right (sub_nonneg.mpr (le_of_not_ge hb))]
    unfold y
    constructor
    · ring
    · congr 1
      ring

end Article169.BG19
