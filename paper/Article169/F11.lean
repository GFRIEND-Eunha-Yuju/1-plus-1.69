import Article169.Thin

/-! First losses and isolated late prime factors in the pooled sieve. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.F11
open Finset Sift Thin

variable {N z p q : ℕ} {s L : Finset ℕ}

def eligible (N : ℕ) (s : Finset ℕ) := s.filter (fun r => ¬ r ∣ N)

/-- Sift the progression p ≡ N modulo q by the primes in s. -/
def siftedAP (N q : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :=
  sumAP N s (fun p => if q ∣ N - p then w p else 0)

/-- The distinguished prime enters each ordinary progression modulus exactly once. -/
theorem siftedAP_expansion (N : ℕ) (w : ℕ → ℝ) (hq : q.Prime)
    (hs : ∀ r ∈ s, Nat.Prime r) (hne : q ∉ s) :
    siftedAP N q s w = ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * ap N w (q * modulus t) := by
  unfold siftedAP sumAP
  refine sum_congr rfl fun t ht => congrArg (_ * ·) ?_
  have sub := mem_powerset.mp ht
  have hc : q.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
    exact (Nat.coprime_primes hq (hs r (sub hr))).mpr (fun e => hne (e.symm ▸ sub hr))
  unfold ap
  refine sum_congr rfl fun p hp => ?_
  have hl := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hd : q * modulus t ∣ N - p ↔ q ∣ N - p ∧ modulus t ∣ N - p :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [← Q10.dvd_sub_iff_modEq hl.le, hd]
  by_cases h : modulus t ∣ N - p <;> simp [h]

/-- A complement in the pool cannot share a prime factor with N. -/
theorem not_dvd_of_hit (hp : p ∈ pool N) (hq : q.Prime) (hd : q ∣ N - p) : ¬ q ∣ N := by
  obtain ⟨h, _, hn⟩ := mem_filter.mp hp
  obtain ⟨hlt, hpr⟩ := mem_filter.mp h
  intro hqN
  have e := Q10.prime_eq_of_dvd_sub (mem_range.mp hlt).le hpr hq hqN hd
  exact hn (e.symm ▸ hqN)

/-- Only smaller primes sieve the loss at the first prime q. -/
theorem buchstab (N z : ℕ) :
    ((K05.base N z).card : ℝ) = (pool N).card -
      ∑ q ∈ eligible N (primes z),
        siftedAP N q ((eligible N (primes z)).filter (· < q)) (fun _ => 1) := by
  rw [← K05.sumAP_eq_base, U07.buchstab N ((primes z).filter (fun q => ¬ q ∣ N)) _ (fun _ h =>
    (mem_filter.mp (mem_filter.mp h).1).2), sum_const, nsmul_eq_mul, mul_one]
  rfl

theorem high_buchstab (N : ℕ) :
    ((K05.base N (highStart N)).card : ℝ) = (pool N).card -
      ∑ q ∈ eligible N (primes (highStart N)),
        U07.firstLoss N (eligible N (primes (highStart N))) (fun _ => 1) q :=
  buchstab N (highStart N)

/-- Count distinct prime factors in L after the preliminary sieve at z. -/
def oneHit (N z : ℕ) (L : Finset ℕ) :=
  (K05.base N z).filter fun p => ((N - p).primeFactors ∩ L).card = 1

def fiber (N : ℕ) (s : Finset ℕ) (q : ℕ) :=
  (pool N).filter fun p => q ∣ N - p ∧ ∀ r ∈ s.erase q, ¬ r ∣ N - p

theorem fibers_disjoint (N : ℕ) (sub : L ⊆ s) :
    (↑(eligible N L) : Set ℕ).PairwiseDisjoint (fiber N s) := by
  intro q _ r hr hne
  refine disjoint_left.mpr fun p hq h => ?_
  exact (mem_filter.mp hq).2.2 r (mem_erase.mpr ⟨hne.symm, sub (mem_filter.mp hr).1⟩)
    (mem_filter.mp h).2.1

/-- A power of the marked prime is allowed. All other hits are excluded. -/
theorem fiber_iff (hL : ∀ r ∈ L, Nat.Prime r) (hq : q ∈ L) (hz : q ∉ primes z) :
    p ∈ fiber N (primes z ∪ L) q ↔
      p ∈ K05.base N z ∧ (N - p).primeFactors ∩ L = {q} := by
  constructor
  · intro h
    obtain ⟨hp, hd, hrest⟩ := mem_filter.mp h
    have hm := (mem_filter.mp hp).2.1
    refine ⟨mem_filter.mpr ⟨hp, fun r hr => hrest r
      (mem_erase.mpr ⟨fun e => hz (e ▸ hr), mem_union_left _ hr⟩)⟩, ?_⟩
    ext r
    rw [mem_singleton]
    constructor
    · intro hr
      obtain ⟨hf, hl⟩ := mem_inter.mp hr
      exact by_contra fun hne => hrest r (mem_erase.mpr ⟨hne, mem_union_right _ hl⟩)
        (Nat.dvd_of_mem_primeFactors hf)
    · rintro rfl
      exact mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hL _ hq, hd, by omega⟩, hq⟩
  · rintro ⟨hb, he⟩
    obtain ⟨hp, hlow⟩ := mem_filter.mp hb
    have hm := (mem_filter.mp hp).2.1
    have hmem : q ∈ (N - p).primeFactors ∩ L := by simp [he]
    refine mem_filter.mpr ⟨hp, Nat.dvd_of_mem_primeFactors (mem_inter.mp hmem).1, ?_⟩
    intro r hr hd
    obtain ⟨hne, hu⟩ := mem_erase.mp hr
    rcases mem_union.mp hu with h | h
    · exact hlow r h hd
    have hf : r ∈ (N - p).primeFactors ∩ L :=
      mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hL r h, hd, by omega⟩, h⟩
    exact hne (mem_singleton.mp (he ▸ hf : r ∈ ({q} : Finset ℕ)))

theorem oneHit_union (N : ℕ) (hL : ∀ r ∈ L, Nat.Prime r) (hz : Disjoint L (primes z)) :
    oneHit N z L = (eligible N L).biUnion (fiber N (primes z ∪ L)) := by
  ext p
  rw [oneHit, mem_filter, mem_biUnion]
  constructor
  · rintro ⟨hb, hc⟩
    obtain ⟨q, he⟩ := card_eq_one.mp hc
    have hm : q ∈ (N - p).primeFactors ∩ L := by simp [he]
    obtain ⟨hf, hq⟩ := mem_inter.mp hm
    have hnd := not_dvd_of_hit (mem_filter.mp hb).1 (hL q hq) (Nat.dvd_of_mem_primeFactors hf)
    exact ⟨q, mem_filter.mpr ⟨hq, hnd⟩,
      (fiber_iff hL hq (disjoint_left.mp hz hq)).mpr ⟨hb, he⟩⟩
  · rintro ⟨q, h, hp⟩
    have hq := (mem_filter.mp h).1
    obtain ⟨hb, he⟩ := (fiber_iff hL hq (disjoint_left.mp hz hq)).mp hp
    exact ⟨hb, card_eq_one.mpr ⟨q, he⟩⟩

theorem fiber_sum (N q : ℕ) (w : ℕ → ℝ) (hs : ∀ r ∈ s, Nat.Prime r) :
    ∑ p ∈ fiber N s q, w p = siftedAP N q ((eligible N s).erase q) w := by
  rw [fiber, sum_filter, siftedAP, expand N ((eligible N s).erase q) _
    (fun r hr => hs r (mem_filter.mp (mem_erase.mp hr).2).1)]
  refine sum_congr rfl fun p hp => ?_
  have e : (∀ r ∈ (eligible N s).erase q, ¬ r ∣ N - p) ↔
      ∀ r ∈ s.erase q, ¬ r ∣ N - p := by
    constructor
    · intro h r hr hd
      obtain ⟨hne, hr'⟩ := mem_erase.mp hr
      exact h r (mem_erase.mpr ⟨hne, mem_filter.mpr
        ⟨hr', not_dvd_of_hit hp (hs r hr') hd⟩⟩) hd
    · intro h r hr
      obtain ⟨hne, hr'⟩ := mem_erase.mp hr
      exact h r (mem_erase.mpr ⟨hne, (mem_filter.mp hr').1⟩)
  simp only [indicator, e]
  by_cases hd : q ∣ N - p <;> simp [hd, ite_mul]

/-- Sum over the disjoint marked progressions, allowing arbitrary weights. -/
theorem oneHit_sum (N : ℕ) (w : ℕ → ℝ) (hL : ∀ r ∈ L, Nat.Prime r)
    (hz : Disjoint L (primes z)) :
    ∑ p ∈ oneHit N z L, w p = ∑ q ∈ eligible N L,
      siftedAP N q ((eligible N (primes z ∪ L)).erase q) w := by
  rw [oneHit_union N hL hz, sum_biUnion (fibers_disjoint N subset_union_right)]
  refine sum_congr rfl fun q _ => fiber_sum N q w ?_
  intro r hr
  exact (mem_union.mp hr).elim (fun h => (mem_filter.mp h).2) (hL r)

private theorem late_prime (N : ℕ) : ∀ r ∈ latePrimes N, Nat.Prime r :=
  fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2

private theorem apart (N : ℕ) : Disjoint (latePrimes N) (primes (Cut.low N)) :=
  disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2

theorem prime_split (hn : 0 < N) :
    primes (Cut.low N) ∪ latePrimes N = primes (highStart N) := by
  have hl : Cut.low N ≤ highStart N := Nat.ceil_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from hn) : (1 : ℝ) ≤ N)
      (by norm_num [ordinary] : ordinary ≤ 0.2945))
  apply union_sdiff_of_subset
  intro r hr
  obtain ⟨h, hp⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h).trans_le hl), hp⟩

/-- With no preliminary sieve, smaller factors are unrestricted. -/
theorem pool_one_hit (N : ℕ) :
    (((pool N).filter fun p => ((N - p).primeFactors ∩ latePrimes N).card = 1).card : ℝ) =
      ∑ q ∈ eligible N (latePrimes N),
        siftedAP N q ((eligible N (latePrimes N)).erase q) (fun _ => 1) := by
  have hz : primes 0 = ∅ := by simp [primes]
  have h := oneHit_sum (z := 0) N (fun _ => 1) (late_prime N) (by simp [hz])
  simpa [oneHit, K05.base, hz] using h

/-- On the ordinary base every prime below the high cutoff except q must be avoided. -/
theorem late_one_hit (hn : 0 < N) (w : ℕ → ℝ) :
    ∑ p ∈ oneHit N (Cut.low N) (latePrimes N), w p =
      ∑ q ∈ eligible N (latePrimes N),
        siftedAP N q ((eligible N (primes (highStart N))).erase q) w := by
  rw [oneHit_sum N w (late_prime N) (apart N), prime_split hn]

/-- A coefficient attached to the unique late prime factors out of the unit AP count. -/
theorem priced_late_one_hit (hn : 0 < N) (b : ℕ → ℝ) :
    (∑ p ∈ oneHit N (Cut.low N) (latePrimes N),
      ∑ q ∈ (N - p).primeFactors ∩ latePrimes N, b q) =
    ∑ q ∈ eligible N (latePrimes N),
      b q * siftedAP N q ((eligible N (primes (highStart N))).erase q) (fun _ => 1) := by
  rw [oneHit_union N (late_prime N) (apart N),
    sum_biUnion (fibers_disjoint N subset_union_right)]
  refine sum_congr rfl fun q h => ?_
  have hq := (mem_filter.mp h).1
  have hp : ∀ r ∈ primes (Cut.low N) ∪ latePrimes N, Nat.Prime r := by
    rw [prime_split hn]
    exact fun _ hr => (mem_filter.mp hr).2
  rw [← prime_split hn, ← fiber_sum N q (fun _ => 1) hp, mul_sum]
  refine sum_congr rfl fun p hmem => ?_
  have he := ((fiber_iff (late_prime N) hq (disjoint_left.mp (apart N) hq)).mp hmem).2
  rw [he, sum_singleton, mul_one]

theorem survivor_one_hit (hn : threshold ≤ N) :
    (((V20.survivors N).filter fun p =>
      ((N - p).primeFactors ∩ latePrimes N).card = 1).card : ℝ) =
      ∑ q ∈ eligible N (latePrimes N),
        siftedAP N q ((eligible N (primes (highStart N))).erase q) (fun _ => 1) := by
  rw [R55.survivors_eq hn]
  simpa only [oneHit, sum_const, nsmul_eq_mul, mul_one] using
    late_one_hit (zero_lt_one.trans (above hn)) (fun _ => 1)

/-- Zero late hits on the low base give exactly the high base. -/
theorem zero_hit (hn : 0 < N) :
    ((K05.base N (Cut.low N)).filter fun p =>
      ((N - p).primeFactors ∩ latePrimes N).card = 0) = K05.base N (highStart N) := by
  ext p
  rw [mem_filter, card_eq_zero]
  constructor
  · rintro ⟨hb, hzero⟩
    obtain ⟨hp, hlow⟩ := mem_filter.mp hb
    have hm := (mem_filter.mp hp).2.1
    refine mem_filter.mpr ⟨hp, fun r hr hd => ?_⟩
    rw [← prime_split hn] at hr
    rcases mem_union.mp hr with h | h
    · exact hlow r h hd
    have hmem : r ∈ (N - p).primeFactors ∩ latePrimes N :=
      mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨late_prime N r h, hd, by omega⟩, h⟩
    rw [hzero] at hmem
    exact notMem_empty _ hmem
  · intro h
    obtain ⟨hp, hall⟩ := mem_filter.mp h
    rw [← prime_split hn] at hall
    refine ⟨mem_filter.mpr ⟨hp, fun r hr => hall r (mem_union_left _ hr)⟩,
      eq_empty_iff_forall_notMem.mpr ?_⟩
    intro r hr
    obtain ⟨hf, hl⟩ := mem_inter.mp hr
    exact hall r (mem_union_right _ hl) (Nat.dvd_of_mem_primeFactors hf)

/-- Subtract each first loss once and restore precisely the isolated late hits. -/
theorem at_most_one_buchstab (hn : 0 < N) :
    (((K05.base N (Cut.low N)).filter fun p =>
      ((N - p).primeFactors ∩ latePrimes N).card ≤ 1).card : ℝ) =
      (pool N).card - (∑ q ∈ eligible N (primes (highStart N)),
        siftedAP N q ((eligible N (primes (highStart N))).filter (· < q)) (fun _ => 1)) +
      ∑ q ∈ eligible N (latePrimes N),
        siftedAP N q ((eligible N (primes (highStart N))).erase q) (fun _ => 1) := by
  let B := K05.base N (Cut.low N)
  let k := fun p : ℕ => ((N - p).primeFactors ∩ latePrimes N).card
  have split : B.filter (fun p => k p ≤ 1) =
      B.filter (fun p => k p = 0) ∪ B.filter (fun p => k p = 1) := by
    ext p
    simp only [mem_filter, mem_union, ← and_or_left]
    exact and_congr_right fun _ => by omega
  have hd : Disjoint (B.filter fun p => k p = 0) (B.filter fun p => k p = 1) := by
    refine disjoint_left.mpr fun p h0 h1 => ?_
    exact Nat.zero_ne_one ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2)
  change ((B.filter fun p => k p ≤ 1).card : ℝ) = _
  rw [split, card_union_of_disjoint hd, Nat.cast_add]
  unfold B k
  rw [zero_hit hn, buchstab N (highStart N)]
  congr 1
  simpa only [oneHit, sum_const, nsmul_eq_mul, mul_one] using late_one_hit hn (fun _ => 1)

end Article169.F11
