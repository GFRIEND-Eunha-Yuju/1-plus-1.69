import Route59.Base59

/-! Rank four with a single anchor. The least of the three remaining primes
selects one progression per complement. The two unused payments are retained
in the pointwise identity before enlarging the progression counts. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.BP04
open Finset Sift Anchor57 Base57 Base59 V04
variable {N p r s : ℕ} {x z : ℕ × ℕ}

/-- Only a pointwise decomposition is needed for the transfer. -/
abbrev Factors (N p : ℕ) : Prop :=
  ∃ r s t u : ℕ, start N p = {r} ∧ rest N p = {s,t,u} ∧ s < t ∧ t < u ∧
    r.Prime ∧ s.Prime ∧ t.Prime ∧ u.Prime ∧ N-p = r*s*t*u ∧
    shifted ≤ size N s ∧ size N s < 0.30433

private theorem active_hot (hp : p ∈ active N 4) : p ∈ Base58.hot N :=
  (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

private theorem rest_erase (hr : start N p = {r}) :
    rest N p = (N-p).primeFactors.erase r := by
  ext q
  simp only [rest,hr,mem_sdiff,mem_singleton,mem_erase,and_comm]

/-- The progression hit is recorded alongside the canonical choice of pair. -/
def Selected (N p : ℕ) (x : ℕ × ℕ) : Prop :=
  start N p = {x.1} ∧ x.2 ∈ rest N p ∧ (∀ q ∈ rest N p, x.2 ≤ q) ∧
    modulus {x.1,x.2} ∣ N-p

theorem Selected.unique (hx : Selected N p x) (hz : Selected N p z) : x = z :=
  Prod.ext (Finset.singleton_inj.mp (hx.1.symm.trans hz.1))
    (le_antisymm (hx.2.2.1 _ hz.2.1) (hz.2.2.1 _ hx.2.1))

theorem select_pair (hp : p ∈ active N 4) (h : Factors N p) :
    ∃ x ∈ BM11.region N shifted 0.30433, Selected N p x := by
  obtain ⟨r,s,t,u,hr,he,hst,htu,_,ps,_,_,hprod,hl,hu⟩ := h
  have ha : r ∈ start N p := by simp [hr]
  have hs : s ∈ rest N p := by simp [he]
  have hrs : r ≠ s := fun e => (mem_sdiff.mp hs).2 (e ▸ ha)
  have hd := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hs).1
  obtain ⟨hpool,hrough⟩ := mem_filter.mp (BN09.hot_subset N (active_hot hp))
  obtain ⟨pp,hpN,_⟩ := BN18.prime_info (active_hot hp)
  have hsN := (Nat.le_of_dvd (zero_lt_one.trans hrough.1) hd).trans_lt
    (Nat.sub_lt (pp.pos.trans hpN) pp.pos)
  refine ⟨(r,s),mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1,
    V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hsN,ps⟩,
      F11.not_dvd_of_hit hpool ps hd,hl,hu⟩⟩,hrs⟩,hr,hs,?_,?_⟩
  · intro q hq
    simp only [he,mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact le_rfl
    · exact hst.le
    · exact (hst.trans htu).le
  · change modulus {r,s} ∣ N-p
    rw [modulus,prod_pair hrs,hprod]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

def fiber (N : ℕ) (x : ℕ × ℕ) := (active N 4).filter fun p => Selected N p x

/-- The selected fibers partition the active set, even if several different
complements have the same pair. This holds for an arbitrary summand. -/
theorem partition (h : ∀ p ∈ active N 4, Factors N p) (f : ℕ → ℝ) :
    (∑ p ∈ active N 4, f p) =
      ∑ x ∈ BM11.region N shifted 0.30433, ∑ p ∈ fiber N x, f p := by
  simp only [fiber,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨x,hx,hs⟩ := select_pair hp (h p hp)
  rw [sum_eq_single_of_mem x hx,ite_eq_left hs]
  exact fun z _ hne => ite_eq_right (fun hz => hne (Selected.unique hz hs))

theorem fiber_le_actual (N : ℕ) (x : ℕ × ℕ) :
    ((fiber N x).card : ℝ) ≤ actual N x := by
  rw [actual,← Prime55.count_eq,S14.count]
  apply Nat.cast_le.mpr
  refine card_le_card fun p hp => ?_
  obtain ⟨ha,hs⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨BN09.hot_subset N (active_hot ha),hs.2.2.2⟩

/-- Charging only the least remaining prime drops exactly the other two debits. -/
theorem price_eq (hp : p ∈ fiber N x) :
    BM19.boosted N p + (∑ q ∈ (rest N p).erase x.2, pay N q) = BN11.price N x := by
  obtain ⟨ha,hs⟩ := mem_filter.mp hp
  rw [BM19.boosted_eq (BN18.prime_info (active_hot ha)).2.1,hs.1,sum_singleton,
    side,← rest_erase hs.1,← add_sum_erase _ (pay N) hs.2.1,BN11.price]
  ring

theorem price_nonneg (hx : x ∈ BM11.region N shifted 0.30433) :
    0 ≤ BN11.price N x := by
  obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hx).1
  have hl := (BM19.band_size hr).1
  have hu := (V04.mem_band.mp hs).2.2.1
  rw [BN11.price,pay,sub_nonneg,max_le_iff,y]
  unfold ordinary at hl
  unfold shifted at hu
  constructor <;> linarith only [hl,hu]

/-- First use only selected hits. No complement is charged for a second pair. -/
theorem restricted_transfer (h : ∀ p ∈ active N 4, Factors N p) :
    Single58.part N 4 ≤
      ∑ x ∈ BM11.region N shifted 0.30433, BN11.price N x * (fiber N x).card := by
  change (∑ p ∈ active N 4, BM19.boosted N p) ≤ _
  rw [partition h]
  refine sum_le_sum fun x _ => ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_left _ _)).trans
    (price_eq hp).le

/-- Enlarge each selected fiber to the ordinary sieve progression. -/
theorem transfer (h : ∀ p ∈ active N 4, Factors N p) :
    Single58.part N 4 ≤
      ∑ x ∈ BM11.region N shifted 0.30433, BN11.price N x * Anchor57.actual N x :=
  (restricted_transfer h).trans (sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (fiber_le_actual N x) (price_nonneg hx))

private theorem least_window (hp : p ∈ active N 4) (hr : start N p = {r})
    (hc : (rest N p).card = 3) (hs : s ∈ rest N p)
    (hmin : ∀ q ∈ rest N p, s ≤ q) :
    shifted ≤ size N s ∧ size N s < 0.30433 := by
  obtain ⟨hpool,hrough⟩ := mem_filter.mp (BN09.hot_subset N (active_hot hp))
  obtain ⟨hf,hout⟩ := mem_sdiff.mp hs
  constructor
  · refine le_of_not_gt fun h => hout ?_
    unfold start
    rw [← J12a.band_hits (by decide : 0 < 16) hpool hrough]
    exact mem_filter.mpr ⟨hf,(Q01.level_zero_iff N s).mpr h⟩
  · have hN := hrough.1.trans_le (Nat.sub_le N p)
    have htotal := BG02.sum_size hN (Nat.sub_le N p)
    have ha : r ∈ start N p := by simp [hr]
    have hm := BM19.start_subset (BN18.prime_info (active_hot hp)).2.1 ha
    have hl := (BM19.start_size ha).1
    have hs0 : (0:ℝ) < s := by exact_mod_cast (Nat.prime_of_mem_primeFactors hf).pos
    have hsum : (∑ _ ∈ rest N p, size N s) ≤ ∑ q ∈ rest N p, size N q := by
      refine sum_le_sum fun q hq => ?_
      exact div_le_div_of_nonneg_right (Real.log_le_log hs0 (by exact_mod_cast hmin q hq))
        (Real.log_natCast_nonneg N)
    rw [sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat,rest_erase hr] at hsum
    rw [← add_sum_erase _ (size N) hm] at htotal
    unfold ordinary at hl
    linarith only [htotal,hl,hsum]

/-- Squarefreeness leaves exactly three distinct primes after the anchor.
Their minimum lies in the required interval by the logarithmic budget. -/
theorem factors (hp : p ∈ active N 4) : Factors N p := by
  obtain ⟨ho,hfour⟩ := mem_filter.mp hp
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp ho).2
  obtain ⟨_,hpN,hsq⟩ := BN18.prime_info (active_hot hp)
  have hm := BM19.start_subset hpN (show r ∈ start N p by simp [hr])
  have hc : (rest N p).card = 3 := by
    rw [rest_erase hr,card_erase_of_mem hm,
      (BG19.clean_sizes (mem_filter.mp (active_hot hp)).1).1,hfour]
  have hne : (rest N p).Nonempty := card_pos.mp (by rw [hc]; decide)
  let s := (rest N p).min' hne
  have hs : s ∈ rest N p := min'_mem _ hne
  have hmin (q : ℕ) (hq : q ∈ rest N p) : s ≤ q := min'_le _ q hq
  have he : ((rest N p).erase s).card = 2 := by rw [card_erase_of_mem hs,hc]
  obtain ⟨t,u,htu,heq⟩ : ∃ t u, t < u ∧ (rest N p).erase s = {t,u} := by
    obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp he
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,heq⟩
    · exact ⟨b,a,h,heq.trans (pair_comm _ _)⟩
  obtain ⟨hts,ht⟩ := mem_erase.mp (show t ∈ (rest N p).erase s by simp [heq])
  have hu := mem_of_mem_erase (show u ∈ (rest N p).erase s by simp [heq])
  have prime (q : ℕ) (hq : q ∈ rest N p) := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
  refine ⟨r,s,t,u,hr,?_,lt_of_le_of_ne (hmin t ht) hts.symm,htu,
    Nat.prime_of_mem_primeFactors hm,prime s hs,prime t ht,prime u hu,?_,
    least_window hp hr hc hs hmin⟩
  · rw [← heq,insert_erase hs]
  · have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [← prod_erase_mul _ _ hm,← rest_erase hr,← prod_erase_mul _ _ hs,
      heq,prod_pair htu.ne] at hprod
    exact hprod.symm.trans (by ring)

/-- The transfer needs no threshold, parity, or distribution hypothesis. -/
theorem part_four (N : ℕ) :
    Single58.part N 4 ≤
      ∑ x ∈ BM11.region N shifted 0.30433, BN11.price N x * Anchor57.actual N x :=
  transfer fun _ hp => factors hp

end Article169.BP04
