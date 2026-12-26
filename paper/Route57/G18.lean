import Route57.Base57
import Route56.E06

/-! Geometry and a shared upper sieve for positively weighted triples. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open scoped Classical

namespace Article169.BG18
open Finset Real Base57 V04
variable {N p r q s : ℕ}

theorem single_score (hr : r ∈ (N-p).primeFactors) :
    score N p ≤ size N r - 0.1165 := by
  have h : pay N r ≤ cost N p :=
    single_le_sum (f := pay N) (fun _ _ => le_max_left _ _) hr
  unfold score
  linarith only [h, show 0.2945 - size N r ≤ pay N r from le_max_right _ _]

theorem size_mul (N : ℕ) (hr : 0 < r) (hq : 0 < q) :
    size N (r*q) = size N r + size N q := by
  unfold size
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity), add_div]

theorem pair_score (hr : r ∈ (N-p).primeFactors) (hq : q ∈ (N-p).primeFactors)
    (hne : r ≠ q) : score N p ≤ size N (r*q) - 0.411 := by
  have hsub : ({r,q} : Finset ℕ) ⊆ (N-p).primeFactors :=
    insert_subset hr (singleton_subset_iff.mpr hq)
  have h : ∑ i ∈ ({r,q} : Finset ℕ), pay N i ≤ cost N p :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_left _ _
  rw [sum_pair hne] at h
  rw [score, size_mul N (Nat.prime_of_mem_primeFactors hr).pos (Nat.prime_of_mem_primeFactors hq).pos]
  linarith only [h, show 0.2945 - size N r ≤ pay N r from le_max_right _ _,
    show 0.2945 - size N q ≤ pay N q from le_max_right _ _]

theorem single_lower (h : 0 < score N p) (hr : r ∈ (N-p).primeFactors) :
    0.1165 < log r / log N := by
  change 0.1165 < size N r
  linarith only [h,single_score hr]

theorem pair_lower (h : 0 < score N p) (hr : r ∈ (N-p).primeFactors)
    (hq : q ∈ (N-p).primeFactors) (hne : r ≠ q) :
    0.411 < log (r*q : ℕ) / log N := by
  change 0.411 < size N (r*q)
  linarith only [h,pair_score hr hq hne]

private theorem data (hp : p ∈ trios N) :
    p.Prime ∧ p < N ∧ Squarefree (N-p) ∧ 1 < N-p := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨h,hpN,_,_,hs⟩ := Exceptions.conditions hc hr
  exact ⟨h,hpN,hs,hr.1⟩

theorem factor_card (hp : p ∈ trios N) : (N-p).primeFactors.card = 3 :=
  (List.toFinset_card_of_nodup (data hp).2.2.1.nodup_primeFactorsList).trans (mem_filter.mp hp).2

theorem size_lt_one (hp : p ∈ trios N) : size N (N-p) < 1 := by
  obtain ⟨h, hpN, _, hm⟩ := data hp
  have hn : 0 < log N := log_pos (by exact_mod_cast h.one_lt.trans hpN)
  rw [size, div_lt_one hn]
  exact log_lt_log (by exact_mod_cast zero_lt_one.trans hm)
    (by exact_mod_cast Nat.sub_lt (h.pos.trans hpN) h.pos)

/-- A specified pair determines the unique complementary prime. -/
theorem complement (hp : p ∈ trios N) (hr : r ∈ (N-p).primeFactors)
    (hq : q ∈ (N-p).primeFactors) (hne : r ≠ q) :
    ∃ s ∈ (N-p).primeFactors, s ≠ r ∧ s ≠ q ∧ r*q*s = N-p ∧
      size N (r*q) + size N s = size N (N-p) := by
  let F := (N-p).primeFactors
  have hq' : q ∈ F.erase r := mem_erase.mpr ⟨hne.symm,hq⟩
  have hc : ((F.erase r).erase q).card = 1 := by
    rw [card_erase_of_mem hq',card_erase_of_mem hr, factor_card hp]
  obtain ⟨s,he⟩ := card_eq_one.mp hc
  have hmem : s ∈ (F.erase r).erase q := he.symm ▸ mem_singleton_self _
  obtain ⟨hsq,h'⟩ := mem_erase.mp hmem
  obtain ⟨hsr,hs⟩ := mem_erase.mp h'
  have hm : r*q*s = N-p := by
    have hprod : (∏ i ∈ F, i) = N-p := Nat.prod_primeFactors_of_squarefree (data hp).2.2.1
    rw [← mul_prod_erase _ (fun i => i) hr, ← mul_prod_erase _ (fun i => i) hq',
      he,prod_singleton,← mul_assoc] at hprod
    exact hprod
  refine ⟨s,hs,hsr,hsq,hm,?_⟩
  rw [← size_mul N (Nat.mul_pos (Nat.prime_of_mem_primeFactors hr).pos
    (Nat.prime_of_mem_primeFactors hq).pos) (Nat.prime_of_mem_primeFactors hs).pos, hm]

/-- Every distinct pair obeys both strict bounds, whether or not it is charged. -/
theorem pair_bounds (hp : p ∈ trios N) (h : 0 < score N p)
    (hr : r ∈ (N-p).primeFactors) (hq : q ∈ (N-p).primeFactors) (hne : r ≠ q) :
    0.411 < size N (r*q) ∧ size N (r*q) < 0.8835 := by
  obtain ⟨s,hs,_,_,_,he⟩ := complement hp hr hq hne
  exact ⟨pair_lower h hr hq hne, by linarith only [he,size_lt_one hp,single_score hs,h]⟩

theorem single_bounds (hp : p ∈ trios N) (h : 0 < score N p)
    (hr : r ∈ (N-p).primeFactors) : 0.1165 < size N r ∧ size N r < 0.589 := by
  have hx : ((N-p).primeFactors.erase r).Nonempty := by
    rw [← card_pos,card_erase_of_mem hr,factor_card hp]
    decide
  obtain ⟨q,hq⟩ := hx
  obtain ⟨hqr,hq'⟩ := mem_erase.mp hq
  obtain ⟨s,hs,_,hsq,_,he⟩ := complement hp hr hq' hqr.symm
  have hu := pair_score hs hq' hsq
  rw [size_mul N (Nat.prime_of_mem_primeFactors hs).pos (Nat.prime_of_mem_primeFactors hq').pos] at hu
  rw [size_mul N (Nat.prime_of_mem_primeFactors hr).pos (Nat.prime_of_mem_primeFactors hq').pos] at he
  exact ⟨single_lower h hr, by linarith only [hu,he,size_lt_one hp,h]⟩

theorem product_lower (hp : p ∈ trios N) (h : 0 < score N p)
    (hr : r ∈ (N-p).primeFactors) (hq : q ∈ (N-p).primeFactors) (hne : r ≠ q) :
    (N:ℝ)^(0.411:ℝ) < (r:ℝ)*q := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast (data hp).1.one_lt.trans (data hp).2.1
  have hu := (lt_div_iff₀ (log_pos hn)).mp (pair_lower h hr hq hne)
  have hr' := (Nat.prime_of_mem_primeFactors hr).pos
  have hq' := (Nat.prime_of_mem_primeFactors hq).pos
  rw [Nat.cast_mul, ← log_rpow (zero_lt_one.trans hn)] at hu
  exact (log_lt_log_iff (by positivity) (by positivity)).mp hu

/-- Two charged primes leave a unique large prime in a strict interval. -/
theorem third_bounds (hn : threshold ≤ N) (hp : p ∈ trios N) (h : 0 < score N p)
    (hr : r ∈ (N-p).primeFactors) (hq : q ∈ (N-p).primeFactors) (hne : r ≠ q)
    (hr' : size N r < y) (hq' : size N q < y) :
    ∃ s ∈ (N-p).primeFactors, s ≠ r ∧ s ≠ q ∧ r*q*s = N-p ∧
      0.411 - 1/18384000 < size N s ∧ size N s < 0.589 - score N p ∧ size N s < 0.589 := by
  obtain ⟨s,hs,hsr,hsq,hm,he⟩ := complement hp hr hq hne
  refine ⟨s,hs,hsr,hsq,hm,?_,?_,?_⟩
  · have hlog : 1 - 1/18384000 < size N (N-p) :=
      Z18.live_log_lower hn (mem_filter.mp hp).1
    rw [size_mul N (Nat.prime_of_mem_primeFactors hr).pos (Nat.prime_of_mem_primeFactors hq).pos] at he
    unfold y at hr' hq'
    linarith only [he,hlog,hr',hq']
  · linarith only [pair_score hr hq hne,he,size_lt_one hp]
  · linarith only [pair_score hr hq hne,he,size_lt_one hp,h]

def low (N p : ℕ) := (N-p).primeFactors.filter fun r => size N r < y

theorem low_card (hn : threshold ≤ N) (hp : p ∈ trios N) : (low N p).card ≤ 2 := by
  have hlog : 1 - 1/18384000 < size N (N-p) := Z18.live_log_lower hn (mem_filter.mp hp).1
  by_contra! h
  have eq : low N p = (N-p).primeFactors :=
    eq_of_subset_of_card_le (filter_subset _ _) ((factor_card hp).trans_le h)
  have he : (∑ q ∈ (N-p).primeFactors, size N q) = size N (N-p) := by
    have hne : ∀ q ∈ (N-p).primeFactors, (q:ℝ) ≠ 0 := fun _ hq => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    unfold size
    rw [← sum_div, ← log_prod hne, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (data hp).2.2.1]
  have hu := sum_le_sum (s := (N-p).primeFactors) (f := size N) (g := fun _ => y)
    (fun q hq => (mem_filter.mp (show q ∈ low N p from eq.symm ▸ hq)).2.le)
  rw [he,sum_const,nsmul_eq_mul,factor_card hp,y] at hu
  norm_num at hu
  linarith only [hu,hlog]

theorem score_eq (N p : ℕ) :
    score N p = 0.178 + size N (Sift.modulus (low N p)) - y * (low N p).card := by
  have hne : ∀ q ∈ low N p, (q:ℝ) ≠ 0 := fun _ hq => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).ne_zero
  have h : cost N p = ∑ q ∈ low N p, (y - size N q) := by
    rw [low,sum_filter]
    refine sum_congr rfl fun q _ => ?_
    rw [pay]
    split
    · exact max_eq_right (by linarith)
    · exact max_eq_left (by linarith)
  rw [score,h,sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold size Sift.modulus
  rw [Nat.cast_prod, log_prod hne, sum_div]
  ring

/-- Charge only the zero, one and two low-factor cases. -/
def layer (N j : ℕ) := (trios N).filter fun p =>
  (low N p).card = j ∧ y * j - 0.178 < size N (Sift.modulus (low N p))

def bill (N j : ℕ) := ∑ p ∈ layer N j,
  (size N (Sift.modulus (low N p)) - (y * j - 0.178))

theorem due_split (hn : threshold ≤ N) : due N = bill N 0 + bill N 1 + bill N 2 := by
  have h (j : ℕ) : bill N j = ∑ p ∈ trios N,
      if (low N p).card = j then max (score N p) 0 else 0 := by
    rw [bill,layer,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    rw [score_eq]
    by_cases he : (low N p).card = j
    · rw [he,ite_eq_left rfl]
      simp only [true_and]
      split
      · rw [max_eq_left (by linarith)]
        ring
      · rw [max_eq_right (by linarith)]
    · simp [he]
  rw [h,h,h,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hb := low_card hn hp
  interval_cases (low N p).card <;> simp

/-- Each score level shares a single sifted set with the high semiprimes. -/
theorem shared (hn : threshold ≤ N) {c : ℝ} (hc : c ≤ 0.41175) :
    (((trios N).filter fun p => c - 0.1165 < score N p).card:ℝ) + Sector.highB N ≤
      restricted N c (fun _ => 1) 1 + H N / 10^100 := by
  let A := (trios N).filter fun p => c - 0.1165 < score N p
  have ha : A ⊆ K05.base N (Cut.z N c) := by
    intro p hp
    obtain ⟨ht,h⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨(mem_filter.mp (F01.core_subset_survivors N
      (F01.live_subset_core N (mem_filter.mp ht).1))).1,?_⟩
    intro q hq hd
    obtain ⟨hlt,hpr⟩ := mem_filter.mp hq
    have hq' := Nat.mem_primeFactors.mpr ⟨hpr,hd,(Nat.sub_pos_of_lt (data ht).2.1).ne'⟩
    have hpN : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from above hn)
    have hu : (q:ℝ) < (N:ℝ)^c := Nat.lt_ceil.mp (mem_range.mp hlt)
    have hl := log_lt_log (by exact_mod_cast hpr.pos) hu
    rw [log_rpow (zero_lt_one.trans hpN)] at hl
    have hu' : size N q < c := (div_lt_iff₀ (log_pos hpN)).mpr hl
    linarith only [hu',single_score hq',h]
  have hdis : Disjoint A (Cut.dead N) :=
    (Shared.apart N).mono_left ((filter_subset _ _).trans (filter_subset _ _))
  have hs := card_le_card (union_subset ha (BE06.dead_subset_base hn hc))
  rw [card_union_of_disjoint hdis] at hs
  refine (add_le_add le_rfl (R56.highB_le hn)).trans ?_
  rw [← add_assoc,← Nat.cast_add]
  refine add_le_add ((Nat.cast_le.mpr hs).trans ?_) le_rfl
  rw [K05.base, ← sum_boole, ← V04.sift_mark, Sift.expand _ _ _ (Sift.is_prime _ _)]
  refine sum_le_sum fun p _ => ?_
  simp only [V04.mark, one_dvd, ite_true, mul_one, Sift.indicator]
  split
  · rename_i h
    rw [ite_eq_left]
    intro q hq
    exact h q (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (S10.small_lt_z hn hq)),
      Sift.is_prime _ _ _ hq⟩)
  · split <;> norm_num

/-- A two-level upper bound. The larger scores require all factors to exceed
the upper cutoff. The high semiprimes receive the full weight in both layers. -/
theorem due_highB (hn : threshold ≤ N) {c : ℝ} (hlo : 0.1165 ≤ c) (hhi : c ≤ y) :
    due N + 0.178 * Sector.highB N ≤
      (c - 0.1165) * restricted N 0.1165 (fun _ => 1) 1 +
      (y - c) * restricted N c (fun _ => 1) 1 + 0.178 * (H N / 10^100) := by
  have h := sum_le_sum (s := trios N) (f := fun p => max (score N p) 0)
    (g := fun p => (if 0.1165 - 0.1165 < score N p then c - 0.1165 else 0) +
      (if c - 0.1165 < score N p then y - c else 0)) (by
      intro p _
      have hn' : 0 ≤ cost N p := sum_nonneg fun _ _ => le_max_left _ _
      have hmax : score N p ≤ 0.178 := sub_le_self _ hn'
      unfold y at hhi ⊢
      split_ifs <;> apply max_le <;> linarith)
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  have h1 := mul_le_mul_of_nonneg_left (shared hn (by norm_num : (0.1165:ℝ) ≤ 0.41175))
    (sub_nonneg.mpr hlo)
  have h2 := mul_le_mul_of_nonneg_left (shared hn (show c ≤ 0.41175 from
    hhi.trans (by norm_num [y]))) (sub_nonneg.mpr hhi)
  unfold due y at *
  linarith only [h,h1,h2]

theorem due_highB_numeric (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    due N + 0.178 * Sector.highB N ≤
      0.1334 * restricted N 0.1165 (fun _ => 1) 1 + 0.356917 * H N := by
  have h := due_highB hn (c := 0.2499) (by norm_num) (by norm_num [y])
  unfold y at h
  have herr : BL12.error N ≤ H N / 10^139 := Band55.small_error hn hb
  linarith only [h, BE06.restricted_le hn he, herr, P13.hpos (above hn)]


end Article169.BG18
