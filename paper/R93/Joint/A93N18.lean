import Pooled92
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A93N18
open Finset Real Sift
open B90N16 (spare fresh)
open A90N13 (badRows high leftover)
variable {N p : ℕ}

/-- Actual prime rows outside the clean count which pass the target exponent. -/
def direct (N : ℕ) := (spare N).filter fun p => Fits b170 (N-p)
def overlap (N : ℕ) := spare N ∩ badRows N

theorem direct_eq (N : ℕ) : direct N = spare N \ badRows N := by
  ext p
  rw [direct,mem_filter,mem_sdiff]
  constructor
  · rintro ⟨hs,hf⟩
    exact ⟨hs,fun hb => P01.disjoint _ _ ⟨hf,(mem_filter.mp hb).2⟩⟩
  rintro ⟨hs,hb⟩
  refine ⟨hs,?_⟩
  obtain ⟨hp,ht⟩ := mem_filter.mp (mem_sdiff.mp hs).1
  rcases ht with hm | ⟨r,q,hr,hq,h,e⟩
  · exact Or.inl hm
  exact Or.inr ⟨r,q,hr,hq,h,e,le_of_not_gt fun hbad =>
    hb (mem_filter.mpr ⟨hp,r,q,hr,hq,h,e,hbad⟩)⟩

theorem split (N : ℕ) : (direct N).card + (overlap N).card = (spare N).card := by
  rw [direct_eq,overlap,card_sdiff_add_card_inter]

theorem direct_le (N : ℕ) : (direct N).card ≤ D b170 N := by
  apply card_le_card
  intro p hp
  obtain ⟨hs,hf⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hs).1).1,hf⟩

/-- A bad product above the tiny cutoff has both factors larger than
N^0.41176. This also applies to a factor that divides N itself. -/
theorem large_factor (hn : threshold ≤ N) (hb : Bad b170 (N-p))
    (ht : Sector.tiny N < ((N-p:ℕ):ℝ)) {s : ℕ} (hs : s ∈ (N-p).primeFactors) :
    0.41176 * log N < log s := by
  obtain ⟨r,q,hr,hq,ho,e,hb⟩ := hb
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have h1 := log_lt_log (rpow_pos_of_pos hq0 b170) hb
  rw [log_rpow hq0,b170] at h1
  have h2 := (A90N02.tiny_log hn).2.trans_lt (log_lt_log (A90N02.tiny_log hn).1 ht)
  rw [e,Nat.cast_mul,log_mul hr0.ne' hq0.ne'] at h2
  have h3 : 0.41176 * log N < log r := by linarith only [h1,h2,Grid80.tall hn]
  rw [e,Nat.primeFactors_mul hr.ne_zero hq.ne_zero,hr.primeFactors,hq.primeFactors] at hs
  rcases mem_union.mp hs with h|h
  · rwa [mem_singleton.mp h]
  rw [mem_singleton.mp h]
  exact h3.trans_le (log_le_log hr0 (Nat.cast_le.mpr ho))

theorem overlap_eq (hn : threshold ≤ N) :
    overlap N = badRows N ∩ Exceptions.removed N := by
  ext p
  rw [overlap,mem_inter,mem_inter]
  constructor
  · rintro ⟨hs,hb⟩
    refine ⟨hb,?_⟩
    obtain ⟨hp,hbad⟩ := mem_filter.mp hb
    have hlt := mem_range.mp (mem_filter.mp hp).1
    by_contra he
    have ht : Sector.tiny N < ((N-p:ℕ):ℝ) := lt_of_not_ge fun h =>
      he (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)))
    have hd : ¬p ∣ N := fun h => he (mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,h,by omega⟩))
    have hm : 1 < N-p := by
      obtain ⟨r,q,hr,hq,_,e,_⟩ := hbad
      rw [e]
      exact one_lt_mul_of_lt_of_le hr.one_lt hq.one_lt.le
    apply (mem_sdiff.mp hs).2
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hm,hd⟩,hm,?_⟩,
      mem_sdiff.mpr ⟨hp,he⟩⟩
    intro s h
    apply (le_div_iff₀ (by linarith only [Grid80.tall hn] : 0 < log N)).mpr
    linarith only [large_factor hn hbad ht h,Grid80.tall hn]
  rintro ⟨hb,he⟩
  refine ⟨mem_sdiff.mpr ⟨?_,fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 he⟩,hb⟩
  obtain ⟨hp,r,q,hr,hq,h,e,_⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hp,Or.inr ⟨r,q,hr,hq,h,e⟩⟩

theorem overlap_bound (hn : threshold ≤ N) :
    ((overlap N).card:ℝ) ≤ H N / 10^107 := by
  rw [overlap_eq hn]
  exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (Exceptions.removed_card hn)

/-- Only large prime divisors of N can cause a non-tiny, non-square
exception. Their product divides N, so there are at most two. -/
def exceptionalDivisors (N : ℕ) :=
  N.primeFactors.filter fun p : ℕ => 0.41176 * log N < log p

theorem at_most_two (hn : threshold ≤ N) : (exceptionalDivisors N).card ≤ 2 := by
  let S := exceptionalDivisors N
  have hs : S ⊆ N.primeFactors := filter_subset _ _
  have hp (p : ℕ) (h : p ∈ S) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (hs h)).pos
  have hprod : (∏ p ∈ S, p) ∣ N :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd N)
  have h : (S.card:ℝ) * (0.41176 * log N) ≤ log N := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=fun p : ℕ => log p) fun p h => (mem_filter.mp h).2.le).trans ?_
    rw [← Real.log_prod (fun p h => (hp p h).ne')]
    apply log_le_log (prod_pos hp)
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd (zero_lt_one.trans (above hn)) hprod)
  change S.card ≤ 2
  by_contra! h3
  have hc : (3:ℝ) ≤ S.card := by exact_mod_cast h3
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  linarith only [h,hl,mul_le_mul_of_nonneg_right hc hl.le]

theorem cover (hn : threshold ≤ N) :
    overlap N ⊆ Q18.u N ∪ Q06.diagonal N ∪ exceptionalDivisors N := by
  rw [overlap_eq hn]
  intro p hp
  obtain ⟨hb,he⟩ := mem_inter.mp hp
  obtain ⟨hpr,hbad⟩ := mem_filter.mp hb
  by_cases ht : p ∈ Q18.u N
  · exact mem_union_left _ (mem_union_left _ ht)
  have ht' : Sector.tiny N < ((N-p:ℕ):ℝ) := lt_of_not_ge fun h =>
    ht (mem_filter.mpr ⟨hpr,h⟩)
  rcases mem_union.mp he with hx|hd
  · rcases mem_union.mp hx with h|hs
    · exact (ht h).elim
    obtain ⟨r,q,hr,hq,_,e,_⟩ := hbad
    have heq : r = q := by
      by_contra h
      apply (mem_filter.mp hs).2.2
      rw [e]
      exact (Nat.squarefree_mul ((Nat.coprime_primes hr hq).mpr h)).mpr
        ⟨hr.prime.squarefree,hq.prime.squarefree⟩
    subst q
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpr,r,hr,e⟩))
  have hp' := Nat.mem_primeFactors.mp hd
  have hlt := mem_range.mp (mem_filter.mp hpr).1
  have hm : p ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp'.1,Nat.dvd_sub hp'.2.1 (dvd_refl p),(Nat.sub_pos_of_lt hlt).ne'⟩
  exact mem_union_right _ (mem_filter.mpr ⟨hd,large_factor hn hbad ht' hm⟩)

theorem square_card (N : ℕ) : (Q06.diagonal N).card ≤ N.sqrt := by
  have hs : Q06.diagonal N ⊆ (Icc 1 N.sqrt).image (fun r => N-r*r) := by
    intro p hp
    obtain ⟨hp,r,hr,he⟩ := mem_filter.mp hp
    have hlt := mem_range.mp (mem_filter.mp hp).1
    have hu : r*r ≤ N := he ▸ Nat.sub_le N p
    exact mem_image.mpr ⟨r,mem_Icc.mpr ⟨hr.pos,Nat.le_sqrt.mpr hu⟩,
      by rw [← he,Nat.sub_sub_self hlt.le]⟩
  exact (card_le_card hs).trans (card_image_le.trans (by rw [Nat.card_Icc]; omega))

/-- Odd prime rows have distinct half-complements. Isolate p = 2. -/
theorem tiny_card (N : ℕ) :
    (Q18.u N).card ≤ ⌊Sector.tiny N⌋₊ / 2 + 2 := by
  let S := (Q18.u N).erase 2
  have h : S.card ≤ (range (⌊Sector.tiny N⌋₊ / 2 + 1)).card := by
    apply card_le_card_of_injOn (fun p => (N-p)/2)
    · intro p hp
      obtain ⟨_,h⟩ := mem_filter.mp (mem_erase.mp hp).2
      have hl := Nat.le_floor h
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hl))
    intro p hp q hq he
    obtain ⟨hp2,hp⟩ := mem_erase.mp hp
    obtain ⟨hq2,hq⟩ := mem_erase.mp hq
    obtain ⟨hl,hr⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨hu,hs⟩ := mem_filter.mp (mem_filter.mp hq).1
    have hp' := hr.eq_two_or_odd.resolve_left hp2
    have hq' := hs.eq_two_or_odd.resolve_left hq2
    have h1 := mem_range.mp hl
    have h2 := mem_range.mp hu
    change (N-p)/2 = (N-q)/2 at he
    omega
  rw [card_range] at h
  have hu := card_le_card (show Q18.u N ⊆ insert 2 S from by
    intro p hp
    by_cases h : p = 2
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h,hp⟩)))
  have hi := card_insert_le 2 S
  omega

theorem overlap_nat (hn : threshold ≤ N) :
    (overlap N).card ≤ ⌊Sector.tiny N⌋₊ / 2 + N.sqrt + 4 := by
  have h := card_le_card (cover hn)
  have h1 := card_union_le (Q18.u N) (Q06.diagonal N)
  have h2 := card_union_le (Q18.u N ∪ Q06.diagonal N) (exceptionalDivisors N)
  have h3 := at_most_two hn
  have h4 := square_card N
  have h5 := tiny_card N
  omega

/-- The square and divisor budget is negligible even against the tiny cutoff. -/
theorem small_tail (hn : threshold ≤ N) :
    (N.sqrt:ℝ) + 4 ≤ Sector.tiny N / 10000 := by
  have hN : 1 < N := above hn
  have hs : (1:ℝ) ≤ N.sqrt := Nat.one_le_cast.mpr (Nat.le_sqrt.mpr (by omega))
  have hp : (0:ℝ) < N.sqrt := by linarith only [hs]
  have hsq : (N.sqrt:ℝ) * N.sqrt ≤ N := by exact_mod_cast Nat.sqrt_le N
  have hl := log_le_log (mul_pos hp hp) hsq
  rw [log_mul hp.ne' hp.ne'] at hl
  have h : 50000 * (N.sqrt:ℝ) ≤ Sector.tiny N := by
    rw [← log_le_log_iff (by positivity) (A90N02.tiny_log hn).1,
      log_mul (by norm_num) hp.ne']
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 50000),
      hl,(A90N02.tiny_log hn).2,Grid80.tall hn]
  linarith only [h,hs]

theorem overlap_tiny (hn : threshold ≤ N) :
    ((overlap N).card:ℝ) ≤ 0.5001 * Sector.tiny N := by
  have h : 2 * (overlap N).card ≤ ⌊Sector.tiny N⌋₊ + 2 * (N.sqrt + 4) := by
    have := overlap_nat hn
    omega
  have hr : 2 * ((overlap N).card:ℝ) ≤ (⌊Sector.tiny N⌋₊:ℝ) + 2 * (N.sqrt + 4) := by
    exact_mod_cast h
  linarith only [hr,small_tail hn,Nat.floor_le (A90N02.tiny_log hn).1.le]

theorem tiny_scale (hn : threshold ≤ N) :
    0.5001 * Sector.tiny N ≤ 0.77 * H N / log N ^ 10 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  unfold Sector.tiny H
  rw [← mul_div_assoc,← mul_div_assoc,← div_mul_eq_div_div]
  have hpow : log N ^ 12 ≤ (1 + log N) ^ 12 :=
    pow_le_pow_left₀ hl.le (by linarith) _
  have hc : 0.5001 * (N:ℝ) ≤ 0.77 * (CN N * N) := by
    linarith only [mul_le_mul_of_nonneg_right (Sector.cn N).le
      (Nat.cast_nonneg (α:=ℝ) N),Nat.cast_nonneg (α:=ℝ) N]
  rw [show (12:ℕ) = 2 + 10 by rfl,pow_add] at hpow
  exact div_le_div₀ (by linarith only [hc,Nat.cast_nonneg (α:=ℝ) N]) hc (by positivity) hpow

theorem overlap_decay (hn : threshold ≤ N) :
    ((overlap N).card:ℝ) ≤ 0.77 * H N / log N ^ 10 :=
  (overlap_tiny hn).trans (tiny_scale hn)

theorem overlap_uniform (hn : threshold ≤ N) :
    ((overlap N).card:ℝ) ≤ 0.77 * H N / 10^400 := by
  refine (overlap_decay hn).trans ?_
  have hp := P13.hpos (above hn)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by simpa only [← pow_mul] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^40) (Grid80.tall hn) 10)

theorem direct_lower (hn : threshold ≤ N) :
    ((spare N).card:ℝ) - 0.77 * H N / log N ^ 10 ≤ ((direct N).card:ℝ) ∧
      (direct N).card ≤ D b170 N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (split N)
  rw [Nat.cast_add] at h
  exact ⟨by linarith only [h,overlap_decay hn],direct_le N⟩

theorem target_lower (hn : threshold ≤ N) :
    ((spare N).card:ℝ) - 0.77 * H N / 10^400 ≤ (D b170 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (split N)
  rw [Nat.cast_add] at h
  linarith only [h,overlap_uniform hn,Nat.cast_le (α:=ℝ) |>.mpr (direct_le N)]

/-- Binomial short interval estimate. The extra one puts the left endpoint
strictly below every prime in the interval. -/
def width (N : ℕ) := ⌊Sector.tiny N⌋₊ + 1

theorem width_le (hn : threshold ≤ N) : (width N:ℝ) ≤ 2 * Sector.tiny N ∧
    2 * width N ≤ N := by
  have h := small_tail hn
  have ht : (width N:ℝ) ≤ 2 * Sector.tiny N := by
    rw [width,Nat.cast_add,Nat.cast_one]
    linarith only [h,Nat.floor_le (A90N02.tiny_log hn).1.le,
      Nat.cast_nonneg (α:=ℝ) N.sqrt]
  refine ⟨ht,?_⟩
  have hp : 2 ≤ 1 + log N := by linarith only [Grid80.tall hn]
  have hx : 4 ≤ (1 + log N) ^ 12 :=
    (by norm_num : (4:ℝ) ≤ 2^12).trans (pow_le_pow_left₀ (by norm_num) hp 12)
  have hh : Sector.tiny N ≤ (N:ℝ) / 4 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hx
  exact_mod_cast (by linarith only [hh,ht] : (2:ℝ) * width N ≤ N)

theorem binom_lower (hn : threshold ≤ N) :
    ((Q18.u N).card:ℝ) * (log N / 2) ≤ log (N.choose (width N)) := by
  have hw := (width_le hn).2
  have hk : width N ≤ N := by omega
  have hp (p : ℕ) (h : p ∈ Q18.u N) :
      p.Prime ∧ p < N ∧ N - width N < p ∧ width N < p := by
    obtain ⟨hp,ht⟩ := mem_filter.mp h
    obtain ⟨hl,hr⟩ := mem_filter.mp hp
    have ht' : N-p < width N := Nat.lt_succ_of_le (Nat.le_floor ht)
    have hl' := mem_range.mp hl
    exact ⟨hr,hl',by omega,by omega⟩
  have hs : Q18.u N ⊆ (N.choose (width N)).primeFactors := by
    intro p h
    obtain ⟨hr,hlt,h1,h2⟩ := hp p h
    refine Nat.mem_primeFactors.mpr ⟨hr,?_,(Nat.choose_pos hk).ne'⟩
    have hd := Nat.dvd_factorial hr.pos hlt.le
    rw [← Nat.choose_mul_factorial_mul_factorial hk,hr.dvd_mul,hr.dvd_mul,
      hr.dvd_factorial,hr.dvd_factorial] at hd
    exact (hd.resolve_right h1.not_ge).resolve_right h2.not_ge
  have hprod := dvd_trans (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hs)
    (Nat.prod_primeFactors_dvd _)
  have hpos (p : ℕ) (h : p ∈ Q18.u N) : 0 < (p:ℝ) := Nat.cast_pos.mpr (hp p h).1.pos
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (g:=fun p : ℕ => log p) ?_).trans ?_
  · intro p h
    have hh := (hp p h).2.2.1
    have hh' : (N:ℝ) ≤ 2 * p := by exact_mod_cast (by omega : N ≤ 2*p)
    have hv := log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans (above hn))) hh'
    rw [log_mul (by norm_num) (hpos p h).ne'] at hv
    linarith only [hv,Grid80.tall hn,Real.log_two_lt_d9]
  rw [← Real.log_prod (fun p h => (hpos p h).ne')]
  apply log_le_log (prod_pos hpos)
  rw [← Nat.cast_prod]
  exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.choose_pos hk) hprod)

theorem binom_upper (hn : threshold ≤ N) :
    log (N.choose (width N)) ≤ Sector.tiny N + (width N:ℝ) * (12 * log (1+log N)) := by
  let k := width N
  let x := (1 + log N) ^ 12
  have hl : 0 < 1 + log N := by linarith only [Grid80.tall hn]
  have hx : 0 < x := pow_pos hl _
  have hk : k ≤ N := by have h := (width_le hn).2; unfold k; omega
  have h : (N.choose k:ℝ) ≤ exp (Sector.tiny N) * x ^ k := by
    refine (Nat.choose_le_pow_div k N).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Real.pow_div_factorial_le_exp _ (A90N02.tiny_log hn).1.le k) (pow_nonneg hx.le _))
    change (N:ℝ)^k / _ ≤ ((N:ℝ) / x)^k / _ * x^k
    rw [div_pow,div_mul_eq_mul_div,div_mul_cancel₀ _ (pow_pos hx _).ne']
  have hlog := log_le_log (Nat.cast_pos.mpr (Nat.choose_pos hk)) h
  rw [log_mul (exp_pos _).ne' (pow_pos hx _).ne',log_exp,log_pow] at hlog
  unfold x at hlog
  rw [log_pow] at hlog
  push_cast at hlog
  exact hlog

theorem short_interval (hn : threshold ≤ N) :
    ((Q18.u N).card:ℝ) * log N ≤ Sector.tiny N * (2 + 48 * log (1+log N)) := by
  have hh := mul_le_mul_of_nonneg_right (width_le hn).1
    (log_nonneg (show 1 ≤ 1 + log N by linarith only [Grid80.tall hn]))
  linarith only [binom_lower hn,binom_upper hn,hh]

theorem tail_log (hn : threshold ≤ N) :
    ((N.sqrt:ℝ) + 2) * log N ≤ Sector.tiny N := by
  have hN : 1 < N := above hn
  have hs : (1:ℝ) ≤ N.sqrt := Nat.one_le_cast.mpr (Nat.le_sqrt.mpr (by omega))
  have hp : (0:ℝ) < N.sqrt := by linarith only [hs]
  have hsq : (N.sqrt:ℝ) * N.sqrt ≤ N := by exact_mod_cast Nat.sqrt_le N
  have hl := log_le_log (mul_pos hp hp) hsq
  rw [log_mul hp.ne' hp.ne'] at hl
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  refine (mul_le_mul_of_nonneg_right (show (N.sqrt:ℝ)+2 ≤ 3 * N.sqrt by
    linarith only [hs]) hL.le).trans ?_
  rw [← log_le_log_iff (by positivity) (A90N02.tiny_log hn).1,
    log_mul (by positivity) hL.ne',log_mul (by norm_num) hp.ne']
  have hh := log_le_log hL (show log N ≤ 1 + log N by linarith)
  linarith only [hh,A90N02.small_log hn,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    hl,(A90N02.tiny_log hn).2,Grid80.tall hn]

theorem overlap_log (hn : threshold ≤ N) :
    ((overlap N).card:ℝ) * log N ≤ Sector.tiny N * (3 + 48 * log (1+log N)) := by
  have hn' : (overlap N).card ≤ (Q18.u N).card + (N.sqrt + 2) := by
    have h := card_le_card (cover hn)
    have h1 := card_union_le (Q18.u N) (Q06.diagonal N)
    have h2 := card_union_le (Q18.u N ∪ Q06.diagonal N) (exceptionalDivisors N)
    have h3 := at_most_two hn
    have h4 := square_card N
    omega
  have hr : ((overlap N).card:ℝ) ≤ (Q18.u N).card + ((N.sqrt:ℝ) + 2) := by exact_mod_cast hn'
  linarith only [mul_le_mul_of_nonneg_right hr (log_natCast_nonneg N),
    short_interval hn,tail_log hn]

theorem overlap_sharp (hn : threshold ≤ N) :
    ((overlap N).card:ℝ) ≤ 3.1 * H N / 10^436 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have h1 : 0 < 1 + log N := by positivity
  have hx := log_le_sub_one_of_pos (show 0 < (1 + log N) / 10^40 by positivity)
  rw [log_div h1.ne' (by positivity),log_pow] at hx
  push_cast at hx
  have h2 : 3 + 48 * log (1+log N) ≤ 2e-36 * log N := by
    linarith only [hx,Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have h3 : ((overlap N).card:ℝ) ≤ 2e-36 * Sector.tiny N := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [overlap_log hn,mul_le_mul_of_nonneg_left h2 (A90N02.tiny_log hn).1.le]
  have h4 : 0.5001 * Sector.tiny N ≤ 0.77 * H N / 10^400 := by
    refine (tiny_scale hn).trans ?_
    have hp := P13.hpos (above hn)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by simpa only [← pow_mul] using
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^40) (Grid80.tall hn) 10)
  linarith only [h3,h4,P13.hpos (above hn)]

theorem spare_credit (hn : threshold ≤ N) :
    ((spare N).card:ℝ) - 3.1 * H N / 10^436 ≤ ((direct N).card:ℝ) ∧
      (direct N).card ≤ D b170 N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (split N)
  rw [Nat.cast_add] at h
  exact ⟨by linarith only [h,overlap_sharp hn],direct_le N⟩

/-- Bad rows not already removed from spare. -/
def cleanBad (N : ℕ) := badRows N \ spare N

theorem bad_partition (N : ℕ) : (cleanBad N).card + (overlap N).card = B b170 N := by
  rw [cleanBad,overlap,inter_comm,card_sdiff_add_card_inter]
  rfl

/-- The entire direct subset is credited. Only the residual clean rows
compete with the moving-cut lower bound, and their contribution is clipped at zero. -/
theorem combined (hn : threshold ≤ N) (he : Even N) :
    ((direct N).card:ℝ) + max 0 (0.766485823662994572551 * H N + Best92.reserve N +
      B90N05.paid N A90N18.Y / 2 - (cleanBad N).card) ≤ (D b170 N:ℝ) := by
  rw [add_max,add_zero]
  refine max_le (Nat.cast_le.mpr (direct_le N)) ?_
  have hs := congrArg (Nat.cast (R:=ℝ)) (split N)
  have hb := congrArg (Nat.cast (R:=ℝ)) (bad_partition N)
  rw [Nat.cast_add] at hs hb
  linarith only [hs,hb,Margin92.balance hn he]

theorem signed_spare (hn : threshold ≤ N) (he : Even N) :
    ((spare N).card:ℝ) - 3.1 * H N / 10^436 +
      max 0 (0.766485823662994572551 * H N + Best92.reserve N +
        B90N05.paid N A90N18.Y / 2 - (cleanBad N).card) ≤ (D b170 N:ℝ) :=
  le_trans (add_le_add_left (spare_credit hn).1 _) (combined hn he)

#print axioms overlap_eq
#print axioms overlap_nat
#print axioms short_interval
#print axioms overlap_log
#print axioms overlap_sharp
#print axioms spare_credit
#print axioms combined
#print axioms signed_spare
end Article169.A93N18
