import Route58.Base58
import Route57.M11

/-! At rank three the boosted and fixed anchors select exactly the same
complements. The smaller of the two remaining primes detects a second anchor. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
open scoped Classical
namespace Article169.BN11
open Finset Sift Base57 Anchor57 Base58 V04
variable {N p r s q : ℕ}

/-- At least one of the three factors lies above the payment cutoff. -/
theorem cost_three (hn : threshold ≤ N) (hp : p ∈ Base57.clean N)
    (ht : (N-p).primeFactorsList.length = 3) : cost N p ≤ 2 * (y - ordinary) := by
  obtain ⟨hc,hs⟩ := BG19.clean_sizes hp
  rw [ht] at hc
  have hr := (mem_filter.mp (mem_inter.mp hp).1).2
  obtain ⟨q,hq,hu⟩ : ∃ q ∈ (N-p).primeFactors, y ≤ size N q := by
    by_contra! h
    have h1 := sum_le_sum (s:=(N-p).primeFactors) fun q hq => (h q hq).le
    rw [hs,sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat,y] at h1
    linarith only [h1,Disjoint57.large hn hp]
  rw [cost,← add_sum_erase _ (pay N) hq,
    show pay N q = 0 from max_eq_left (sub_nonpos.mpr hu),zero_add]
  calc
    _ ≤ ∑ _r ∈ (N-p).primeFactors.erase q, (y-ordinary) := by
      refine sum_le_sum fun r h => max_le (by norm_num [y,ordinary]) ?_
      exact sub_le_sub_left (hr.2 r (mem_of_mem_erase h)) _
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_erase_of_mem hq,hc]; norm_num

/-- Boosting changes the price but preserves the entire rank-three set. -/
theorem rank_three_eq (hn : threshold ≤ N) :
    ((removed N).filter fun p => (N-p).primeFactorsList.length = 3) = bad N 3 := by
  ext p
  constructor
  · intro h
    obtain ⟨hu,ht⟩ := mem_filter.mp h
    obtain ⟨hc,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
    have hp := (mem_filter.mp (mem_inter.mp hc).1).2.1
    have hne : (start N p).Nonempty := by
      by_contra! e
      simp [BM19.boosted,e] at hb
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hc,?_⟩,ht⟩
    refine sum_pos (fun r hr => ?_) hne
    rw [BM19.side_eq (by omega : p < N) hr,BM19.start_pay hr]
    have hx := cost_three hn hc ht
    unfold y ordinary at hx
    linarith only [hx,(BM19.start_size hr).2]
  · intro h
    obtain ⟨hu,ht⟩ := mem_filter.mp h
    obtain ⟨hc,hw⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨hc,hw.trans (BM19.survivor_gain hu).1⟩,ht.ge⟩,ht⟩

/-- For a chosen anchor, the second anchor is precisely the smaller side
prime when it lies below the shifted cutoff. -/
theorem anchors (hp : p ∈ bad N 3) (h : BM11.Split N p r s q) :
    start N p = if size N s < shifted then {r,s} else {r} := by
  obtain ⟨hv,hc⟩ := mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨hpool,hr⟩ := mem_filter.mp hv
  have hs : s ∈ start N p ↔ size N s < shifted := by
    have eq : start N p = (N-p).primeFactors.filter fun t => Tables.level N t = 0 :=
      (J12a.band_hits (by decide) hpool hr).symm
    have hm : s ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
      ⟨h.ps,by rw [h.prod]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
        (zero_lt_one.trans hr.1).ne'⟩
    rw [eq,mem_filter,and_iff_right hm,Q01.level_zero_iff]
    rfl
  have hsub : start N p ⊆ {r,s} := by
    intro t ht
    obtain ⟨hm,hd⟩ := mem_filter.mp ht
    have pr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    rw [h.prod] at hd
    rcases pr.dvd_mul.mp hd with d|d
    · rcases pr.dvd_mul.mp d with d|d
      · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pr h.pr).mp d))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr
          ((Nat.prime_dvd_prime_iff_eq pr h.ps).mp d)))
    · have e := (Nat.prime_dvd_prime_iff_eq pr h.pq).mp d
      subst t
      linarith only [h.large,(BM19.start_size ht).2]
  split
  · rename_i hl
    exact Subset.antisymm hsub (insert_subset h.anchor (singleton_subset_iff.mpr (hs.mpr hl)))
  · rename_i hl
    refine Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.mpr h.anchor)
    rcases mem_insert.mp (hsub ht) with e|e
    · exact mem_singleton.mpr e
    · exact False.elim (hl (hs.mp ((mem_singleton.mp e) ▸ ht)))

theorem one_iff (hp : p ∈ bad N 3) (h : BM11.Split N p r s q) :
    (start N p).card = 1 ↔ shifted ≤ size N s := by
  rw [anchors hp h]
  split
  · rename_i hs
    simp [card_pair h.rs,hs]
  · rename_i hs
    simp [le_of_not_gt hs]

/-- The exact boosted price per anchor. -/
def price (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  0.178 + size N x.1 - pay N x.2

theorem split_at (hn : threshold ≤ N) (hp : p ∈ removed N)
    (ht : (N-p).primeFactorsList.length = 3) (hr : r ∈ start N p) :
    ∃ s q : ℕ, BM11.Split N p r s q ∧
      (start N p = if size N s < shifted then {r,s} else {r}) ∧
      BM19.boosted N p = (if size N s < shifted then 2 else 1) * price N (r,s) := by
  have h : p ∈ bad N 3 := rank_three_eq hn ▸ (show p ∈
    (removed N).filter (fun t => (N-t).primeFactorsList.length = 3) from mem_filter.mpr ⟨hp,ht⟩)
  obtain ⟨s,q,H⟩ := BM11.split_at hn h hr
  have hl : p < N := by
    have := (mem_filter.mp (mem_inter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).2.1
    omega
  have hc : 0.4725 - cost N p = price N (r,s) := by
    have he := BM19.side_eq hl hr
    rw [H.side_eq,BM19.start_pay hr] at he
    change _ = 0.178 + size N r - pay N s
    linarith only [he]
  refine ⟨s,q,H,anchors h H,?_⟩
  rw [BM19.boosted,hc,anchors h H]
  split <;> simp [card_pair H.rs]

/-- A unique anchor enforces the shifted cutoff on both remaining primes.
The smaller one has exponent strictly below 0.45649. -/
theorem one_anchor (hn : threshold ≤ N) (hp : p ∈ removed N)
    (ht : (N-p).primeFactorsList.length = 3) (ho : (start N p).card = 1) :
    ∃ r s q : ℕ, BM11.Split N p r s q ∧ start N p = {r} ∧
      shifted ≤ size N s ∧ (r,s) ∈ BM11.region N shifted 0.45649 ∧
      BM19.boosted N p = price N (r,s) := by
  obtain ⟨r,hr⟩ := card_eq_one.mp ho
  obtain ⟨s,q,H,ha,hb⟩ := split_at hn hp ht (show r ∈ start N p by simp [hr])
  have hs : ¬ size N s < shifted := by
    intro hs
    rw [ha,ite_eq_left hs,card_pair H.rs] at ho
    omega
  rw [ite_eq_right hs,one_mul] at hb
  obtain ⟨hm,hd⟩ := mem_filter.mp H.mem
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  obtain ⟨hpr,hnd,_⟩ := V04.mem_band.mp hy
  exact ⟨r,s,q,H,hr,le_of_not_gt hs,mem_filter.mpr ⟨mem_product.mpr
    ⟨hx,V04.mem_band.mpr ⟨hpr,hnd,le_of_not_gt hs,H.upper⟩⟩,hd⟩,hb⟩

/-- Bound the rank-three part of the boosted bill by actual ordered sieve
pairs. Two distinct anchors give two ordered terms, as in the original bill. -/
theorem bill_three (hn : threshold ≤ N) :
    (∑ p ∈ removed N with (N-p).primeFactorsList.length = 3, BM19.boosted N p) ≤
      ∑ x ∈ BM11.region N ordinary 0.457, price N x * actual N x := by
  rw [rank_three_eq hn]
  have e (p : ℕ) (hp : p ∈ bad N 3) :
      BM19.boosted N p = ∑ r ∈ start N p, (0.178 + size N r - side N p r) := by
    have h := (mem_filter.mp (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).2.1
    exact BM19.boosted_eq (by omega)
  rw [sum_congr rfl e]
  refine BM11.transfer hn _ _ ?_ ?_
  · intro x hx
    obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hx).1
    have hl := (BM19.band_size hr).1
    have hu := (V04.mem_band.mp hs).2.2.1
    rw [price,pay,sub_nonneg,max_le_iff,y]
    unfold ordinary at hl hu
    constructor <;> linarith only [hl,hu]
  · intro p _ r s q h
    rw [h.side_eq]
    exact le_rfl

end Article169.BN11
