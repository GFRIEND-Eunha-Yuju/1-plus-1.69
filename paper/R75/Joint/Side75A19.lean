import Sieve74

/-! Single-anchor credit. No contribution from multiple anchors enters the
new term. Prices are compared before summing over the actual pair panel. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.Side75A19
open Finset Base59 Anchor57 BM19 R70A04
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
open private Article169.R70A04.upper from R70A04
variable {N p r q : ℕ}

def cold (N : ℕ) := (single N).filter fun p ↦ boosted N p ≤ 0
def paid (N p : ℕ) := (rest N p).filter fun q ↦ V04.size N q < 0.2945

private theorem pool (hp : p ∈ single N) : p ∈ V20.survivors N :=
  (mem_inter.mp (mem_filter.mp hp).1).1

/-- The side payment is at most 0.1895, including on labels 1 and 2. -/
theorem fee_upper (hp : p ∈ single N) (hq : q ∈ rest N p) :
    Base57.pay N q ≤ if q ∈ paid N p then 0.1895 else 0 := by
  unfold Base57.pay Base57.y
  split
  next => exact max_le (by norm_num) (by linarith only [BQ18.side_floor hp hq])
  next h =>
    have hi := le_of_not_gt (fun ht ↦ h (mem_filter.mpr ⟨hq,ht⟩))
    exact max_le le_rfl (sub_nonpos.mpr hi)

theorem fee_price (hp : p ∈ single N) (hr : r ∈ start N p) (hq : q ∈ rest N p)
    {i : ℕ} (hi : i ≠ 0) :
    R66A11.fee N i r q ≤ (1137/589) * price N (r,q) := by
  have ha := (start_size hr).1
  unfold Sift.ordinary at ha
  rw [R66A11.fee,ite_eq_right hi,price,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by linarith only [ha])
  have hf := fee_upper hp hq
  split at hf
  next h =>
    have hl := (mem_filter.mp h).2
    unfold share R66A12.high
    rw [max_eq_left (sub_nonpos.mpr hl.le)]
    exact hf.trans (by norm_num)
  next => exact hf.trans (mul_nonneg (by norm_num) (le_max_left _ _))

private theorem payments (hp : p ∈ single N) :
    (∑ q ∈ rest N p, Base57.pay N q) ≤ (paid N p).card * (0.1895:ℝ) := by
  have h := sum_le_sum (s := rest N p) fun q hq ↦ fee_upper hp hq
  have he : (rest N p).filter (fun q ↦ q ∈ paid N p) = paid N p := by
    ext q
    simp [paid]
  rwa [← sum_filter,he,sum_const,nsmul_eq_mul] at h

theorem two (hp : p ∈ cold N) : 2 ≤ (paid N p).card := by
  obtain ⟨hs,hz⟩ := mem_filter.mp hp
  have hw := BQ18.side_weight hs
  change boosted N p + 0.2945 = 0.4725 + BN19.anchorSum N p -
    ∑ q ∈ rest N p, Base57.pay N q at hw
  by_contra! h
  have hk : ((paid N p).card:ℝ) ≤ 1 := by exact_mod_cast (show (paid N p).card ≤ 1 by omega)
  linarith only [payments hs,hw,hk,hz,(BQ18.anchor_range hs).1]

/-- Every positive side price occurs in the actual row, even at inactive ranks. -/
private theorem in_row (hp : p ∈ single N) (hr : start N p = {r}) :
    (∑ q ∈ rest N p, share N q) / (0.178 + BN19.anchorSum N p) ≤
      Article169.R66A12.row N p (price N) := by
  let T := (start N p ×ˢ rest N p).filter fun x => 0 < price N x
  have hits (x : ℕ × ℕ) (hx : x ∈ T) :
      x ∈ R66A12.panel N (price N) ∧ Sift.modulus {x.1,x.2} ∣ N-p := by
    rcases x with ⟨a,b⟩
    obtain ⟨hm,hpos⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    have hne : a ≠ b := fun e => (mem_sdiff.mp hb).2 (e ▸ ha)
    obtain ⟨hpool,hl⟩ := mem_filter.mp (pool hp)
    have hlt : p < N := by have := hl.1; omega
    have hpa := Nat.prime_of_mem_primeFactors (start_subset hlt ha)
    have hpb := BP01.prime_of_mem_rest hb
    have hdb := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hb).1
    have hbn : b < N := (Nat.le_of_dvd (zero_lt_one.trans hl.1) hdb).trans_lt
      (Nat.sub_lt (zero_lt_one.trans (hl.1.trans_le (Nat.sub_le N p)))
        (mem_filter.mp (mem_filter.mp hpool).1).2.pos)
    have hlo : Sift.shifted ≤ V04.size N b := by
      unfold Sift.shifted
      linarith only [BQ18.side_floor hp hb]
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_filter.mp ha).1,V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hbn,hpb⟩,
      F11.not_dvd_of_hit hpool hpb hdb,hlo,Article169.R70A04.upper N a b hpos⟩⟩,hne⟩,hpos⟩,?_⟩
    change Sift.modulus {a,b} ∣ N-p
    rw [Sift.modulus,prod_pair hne]
    exact ((Nat.coprime_primes hpa hpb).mpr hne).mul_dvd_of_dvd_of_dvd (mem_filter.mp ha).2 hdb
  calc
    _ = ∑ x ∈ start N p ×ˢ rest N p, price N x := by
      rw [BN19.anchorSum,sum_product,hr,sum_singleton,sum_singleton,sum_div]
      rfl
    _ ≤ ∑ x ∈ T, price N x := by
      unfold T
      rw [sum_filter]
      exact sum_le_sum fun x _ => by split <;> first | exact le_rfl | exact le_of_not_gt ‹_›
    _ = ∑ x ∈ T, if Sift.modulus {x.1,x.2} ∣ N-p then price N x else 0 :=
      sum_congr rfl fun x hx => (ite_eq_left (hits x hx).2).symm
    _ ≤ Article169.R66A12.row N p (price N) :=
      sum_le_sum_of_subset_of_nonneg (fun x hx => (hits x hx).1)
        (fun _ hx _ => ite_nonneg (mem_filter.mp hx).2.le le_rfl)

/-- Keep each paid side. If at least two sides are unpaid, the joint
logarithmic budget still recovers all but one full side at the worst cap. -/
def units (N p : ℕ) : ℝ := max ((paid N p).card : ℝ) (((rest N p).card : ℝ) - 1)
def credit (N : ℕ) : ℝ := (589/1698) * ∑ p ∈ cold N, units N p

private theorem shares (hp : p ∈ cold N) :
    (589/1698) * units N p * (0.178 + BN19.anchorSum N p) ≤
      ∑ q ∈ rest N p, share N q := by
  have hs := (mem_filter.mp hp).1
  have hu := (BQ18.anchor_range hs).2
  have hpaid : (paid N p).card * (0.2945/3:ℝ) ≤ ∑ q ∈ rest N p, share N q := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show paid N p ⊆ rest N p from filter_subset _ _) (fun _ _ _ ↦ le_max_left _ _))
    refine sum_le_sum fun q hq ↦ ?_
    rw [share,R66A12.high,max_eq_left (sub_nonpos.mpr (mem_filter.mp hq).2.le),sub_zero]
    exact le_max_right _ _
  unfold units
  by_cases h : (rest N p).card ≤ (paid N p).card + 1
  · have hh : ((rest N p).card:ℝ) ≤ (paid N p).card + 1 := by exact_mod_cast h
    rw [max_eq_left (by linarith only [hh] : ((rest N p).card:ℝ) - 1 ≤ (paid N p).card)]
    linarith only [hpaid,mul_le_mul_of_nonneg_left hu.le
      (Nat.cast_nonneg (α := ℝ) (paid N p).card)]
  have hm : ((paid N p).card:ℝ) + 2 ≤ (rest N p).card := by
    exact_mod_cast (show (paid N p).card + 2 ≤ (rest N p).card by omega)
  have hk : (4:ℝ) ≤ (rest N p).card := by
    have ht := two hp
    exact_mod_cast (show 4 ≤ (rest N p).card by omega)
  rw [max_eq_right (by linarith only [hm] : ((paid N p).card:ℝ) ≤ (rest N p).card - 1)]
  have hsum : (∑ _q ∈ rest N p, (0.2945/3+0.2945:ℝ)) ≤
      ∑ q ∈ rest N p, (share N q + Base57.pay N q + V04.size N q) := by
    refine sum_le_sum fun q _ ↦ ?_
    unfold share R66A12.high Base57.pay Base57.y
    rcases le_total (V04.size N q) 0.2945 with hq|hq
    · rw [max_eq_left (sub_nonpos.mpr hq),max_eq_right (sub_nonneg.mpr hq)]
      norm_num
      linarith
    · rw [max_eq_right (sub_nonneg.mpr hq),max_eq_left (sub_nonpos.mpr hq)]
      linarith only [le_max_right (0:ℝ) (0.2945/3 - (V04.size N q - 0.2945))]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at hsum
  obtain ⟨_,he,hl⟩ := BQ18.exponents hs
  have hx := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hu.le)
  linarith only [hsum,hx,he,hl,hu,hk,hm,payments hs]

private theorem single_row (hp : p ∈ cold N) :
    (589/1698) * units N p ≤ Article169.R66A12.row N p (price N) := by
  have hs := (mem_filter.mp hp).1
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hs).2
  exact le_trans ((le_div_iff₀ (by linarith only [(BQ18.anchor_range hs).1] :
    0 < 0.178 + BN19.anchorSum N p)).mpr (shares hp)) (in_row hs hr)

private theorem outside (hp : p ∈ cold N) : p ∈ V20.survivors N \ R66A13.both N := by
  refine mem_sdiff.mpr ⟨pool (mem_filter.mp hp).1,fun h ↦ ?_⟩
  have hz : p ∈ BQ19.positive N :=
    (mem_union.mp h).elim R64A06.active_positive R64A06.active_positive
  exact (mem_filter.mp hp).2.not_gt (mem_filter.mp hz).2

theorem saved (N : ℕ) : credit N ≤ Panel74.unused N := by
  rw [credit,mul_sum]
  exact (sum_le_sum fun _ hp ↦ single_row hp).trans
    (sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ outside hp)
      (fun _ _ _ ↦ Article169.R66A12.row_nonneg _ _ _))

theorem high_subset (N : ℕ) : BP19.high N ⊆ cold N := by
  intro p hp
  obtain ⟨hs,hk⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hs,le_of_not_gt fun hw ↦ ?_⟩
  have hu := (mem_filter.mp (BQ19.positive_subset N (mem_filter.mpr ⟨hs,hw⟩))).2
  omega

/-- Count two prices for each nonpositive singleton and one further price
for each factor above rank four. The high ranks form a subset of cold. -/
theorem rank_credit (N : ℕ) :
    (589/1698:ℝ) * (2 * (cold N).card +
      ∑ p ∈ BP19.high N, (((N-p).primeFactorsList.length:ℝ) - 4)) ≤ credit N := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 589/1698)
  have eq : BP19.high N = (cold N).filter fun p ↦ 5 ≤ (N-p).primeFactorsList.length := by
    ext p
    exact ⟨fun h ↦ mem_filter.mpr ⟨high_subset N h,(mem_filter.mp h).2⟩,
      fun h ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩⟩
  rw [eq,sum_filter,mul_comm,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  split
  · have h : ((rest N p).card:ℝ) + 1 = (N-p).primeFactorsList.length := by
      exact_mod_cast (BQ18.exponents (mem_filter.mp hp).1).1
    exact le_max_of_le_right (by linarith only [h])
  · rw [add_zero]
    exact le_max_of_le_left (by exact_mod_cast two hp)

open private Article169.Refund74.per_prime from Refund74

/-- Stack with the earlier refund only after checking disjointness pointwise. -/
theorem additive (N : ℕ) :
    credit N + (589/7641:ℝ) * Base60.missed N ≤ Panel74.unused N := by
  have sub : cold N ⊆ V20.survivors N := fun _ hp ↦ pool (mem_filter.mp hp).1
  have eq : cold N = (V20.survivors N).filter (fun p ↦ p ∈ cold N) := by
    ext p
    exact ⟨fun h ↦ mem_filter.mpr ⟨sub h,h⟩,fun h ↦ (mem_filter.mp h).2⟩
  have ht : V20.survivors N \ R66A13.both N =
      (V20.survivors N).filter (fun p ↦ p ∉ R66A13.both N) := by ext; simp
  rw [credit,eq,mul_sum,sum_filter,Base60.missed,mul_sum,← sum_add_distrib,
    Panel74.unused,ht,sum_filter]
  simp only [ite_not,Base60.a]
  refine sum_le_sum fun p hp ↦ ?_
  by_cases hc : p ∈ cold N
  · rw [ite_eq_left hc,ite_eq_right (mem_sdiff.mp (outside hc)).2,
      (mem_filter.mp (mem_filter.mp hc).1).2]
    simpa only [Nat.choose_eq_zero_of_lt (by decide : 1 < 2),
      Nat.cast_zero,zero_mul,mul_zero,add_zero] using single_row hc
  · rw [ite_eq_right hc,zero_add]
    exact Article169.Refund74.per_prime hp

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    credit N + 0.000946797650831 * H N - (589/2547) * Charge55.totalErr N ≤
      Panel74.unused N := by
  linarith only [additive N,R71A12.mixed_lower hn he,P13.hpos (above hn)]

theorem floor_count (hn : threshold ≤ N) (he : Even N) :
    0.618583939465748 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * Charge55.totalErr N -
      Reduction74.cost N + credit N < (D b170 N:ℝ) := by
  have hs : 0 ≤ Panel74.surplus N := sum_nonneg fun _ hp ↦ (surplus_pos hp).le
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  unfold Reduction74.cost
  linarith only [Sieve74.rank_floor hn he,Rank70.debit_le hn,
    Panel74.priced hn he,analytic hn he,hs]

open private Article169.R66A13.hits from R66A13

/-- The charge for early pairs actually used in the two active ranks. -/
def early (N : ℕ) := ∑ p ∈ R66A13.both N,
  ∑ r ∈ start N p, ∑ q ∈ Base60.off N p, price N (r,q)

private theorem active_of_hit (hn : threshold ≤ N) (hs : p ∈ single N)
    (hz : 0 < boosted N p) (hq : q ∈ Base60.off N p) : p ∈ R66A13.both N := by
  have hk := (mem_filter.mp (BQ19.positive_subset N (mem_filter.mpr ⟨hs,hz⟩))).2
  have hl : 3 ≤ (N-p).primeFactorsList.length := by
    by_contra! h
    have hw := BQ18.side_weight hs
    have hv := (Band59.price hn (mem_filter.mpr ⟨hs,h⟩)).1
    have hm := single_le_sum (f := fun t ↦ max 0 (0.2945 - V04.size N t))
      (fun _ _ ↦ le_max_left _ _) (BQ03.off_subset_rest (pool hs) hq)
    linarith only [hw,hv,hm,BQ03.off_size hq,(BQ18.anchor_range hs).2,
      le_max_right (0:ℝ) (0.2945 - V04.size N q)]
  have ho : p ∈ Single58.once N := by
    rw [BP13.once_eq]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,hl⟩,hz⟩
  apply mem_union.mpr
  rcases (show (N-p).primeFactorsList.length = 3 ∨
      (N-p).primeFactorsList.length = 4 by omega) with h|h
  · exact Or.inl (mem_filter.mpr ⟨ho,h⟩)
  · exact Or.inr (mem_filter.mpr ⟨ho,h⟩)

theorem split_early (hn : threshold ≤ N) :
    (589/1698:ℝ) * Base60.hitsOne N ≤ credit N + early N := by
  have hc : cold N = (single N).filter fun p ↦ p ∈ cold N := by
    ext p
    simp [cold]
  have ha : R66A13.both N = (single N).filter fun p ↦ p ∈ R66A13.both N := by
    ext p
    exact ⟨fun h ↦ mem_filter.mpr ⟨(mem_filter.mp (show p ∈ BQ19.positive N from
      (mem_union.mp h).elim R64A06.active_positive R64A06.active_positive)).1,h⟩,
      fun h ↦ (mem_filter.mp h).2⟩
  rw [Base60.hitsOne,mul_sum,credit,hc,mul_sum,sum_filter,early,ha,sum_filter,
    ← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [BQ01.card (pool hp)]
  by_cases h : p ∈ cold N
  · rw [ite_eq_left h,ite_eq_right (mem_sdiff.mp (outside h)).2,add_zero]
    refine mul_le_mul_of_nonneg_left (le_max_of_le_left (Nat.cast_le.mpr (card_le_card ?_)))
      (by norm_num)
    exact fun q hq ↦ mem_filter.mpr ⟨BQ03.off_subset_rest (pool hp) hq,
      (BQ03.off_size hq).trans (by norm_num)⟩
  rw [ite_eq_right h,zero_add]
  have hz : 0 < boosted N p := lt_of_not_ge fun hw ↦ h (mem_filter.mpr ⟨hp,hw⟩)
  split
  next =>
    obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hp).2
    have ha := start_size (show r ∈ start N p by simp [hr])
    unfold Sift.ordinary at ha
    rw [hr,sum_singleton,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq ↦ ?_
    rw [price,le_div_iff₀ (by linarith only [ha.1] : 0 < 0.178 + V04.size N r)]
    unfold share R66A12.high
    rw [max_eq_left (by linarith only [BQ03.off_size hq] : V04.size N q - 0.2945 ≤ 0)]
    exact le_max_of_le_right (by linarith only [ha.2])
  next hh =>
    have he : Base60.off N p = ∅ :=
      eq_empty_of_forall_notMem fun _ hq ↦ hh (active_of_hit hn hp hz hq)
    simp [he]

/-- An upper bound on early can now be substituted without any analytic
assumption on the cold rows or on the number of high ranks. -/
theorem from_early (hn : threshold ≤ N) (he : Even N) :
    (589/1698:ℝ) * (0.349504333776 * H N + BQ14.correction N -
      9 * Charge55.totalErr N - 22 * (H N / 10^150)) - early N ≤ credit N := by
  linarith only [split_early hn, Article169.R66A13.hits hn he]

/-- Each active row has at most one hit in the two early side bands. -/
theorem active_cap (hp : p ∈ R66A13.both N) : (Base60.off N p).card ≤ 1 := by
  have hz : p ∈ BQ19.positive N :=
    (mem_union.mp hp).elim R64A06.active_positive R64A06.active_positive
  obtain ⟨hs,hw⟩ := mem_filter.mp hz
  have h : (Base60.off N p).card * (0.16:ℝ) ≤
      ∑ q ∈ rest N p, max 0 (0.2945 - V04.size N q) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (BQ03.off_subset_rest (pool hs))
      (fun _ _ _ ↦ le_max_left _ _))
    exact sum_le_sum fun _ hq ↦ le_max_of_le_right (by linarith only [BQ03.off_size hq])
  by_contra! hh
  have hk : (2:ℝ) ≤ (Base60.off N p).card := by
    exact_mod_cast (show 2 ≤ (Base60.off N p).card by omega)
  linarith only [hk,h,hw,BQ18.side_weight hs,(BQ18.anchor_range hs).2]

theorem early_upper (N : ℕ) :
    early N ≤ (0.2945/3)/(0.178+100/1149) *
      (((R66A13.both N).filter fun p ↦ (Base60.off N p).Nonempty).card:ℝ) := by
  rw [early,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_le_sum fun p hp ↦ ?_
  have hz : p ∈ BQ19.positive N :=
    (mem_union.mp hp).elim R64A06.active_positive R64A06.active_positive
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp (mem_filter.mp hz).1).2
  have ha := (start_size (show r ∈ start N p by simp [hr])).1
  unfold Sift.ordinary at ha
  rw [hr,sum_singleton]
  split
  next h =>
    obtain ⟨q,hq⟩ := card_eq_one.mp (le_antisymm (active_cap hp) (card_pos.mpr h))
    rw [hq,sum_singleton,price]
    have hnum : share N q ≤ 0.2945/3 := max_le (by norm_num) (sub_le_self _ (le_max_left _ _))
    exact (div_le_div_of_nonneg_right hnum (by linarith only [ha] : 0 ≤ 0.178 + V04.size N r)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [ha]))
  next h => rw [not_nonempty_iff_eq_empty.mp h,sum_empty]

theorem unused_from_upper (hn : threshold ≤ N) (he : Even N) {U : ℝ} (hu : early N ≤ U) :
    (589/1698:ℝ) * (0.349504333776 * H N + BQ14.correction N -
      9 * Charge55.totalErr N - 22 * (H N / 10^150)) - U ≤ Panel74.unused N :=
  (sub_le_sub_left hu _).trans ((from_early hn he).trans (saved N))

#print axioms saved
#print axioms rank_credit
#print axioms additive
#print axioms floor_count
#print axioms early_upper
#print axioms unused_from_upper
end Article169.Side75A19
