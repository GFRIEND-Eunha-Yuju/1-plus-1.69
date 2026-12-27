import Close84
import Article169.F08
import Article169.Z08

/-! Additional disjoint short rows, exact restriction of the two prime
    charges to clean complements, and a smaller price for exceptions. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.A85N09
open Finset Sift Tables Charge55
open private Article169.Ledger77.high Article169.Ledger77.good Article169.Ledger77.rest
  Article169.Ledger77.row Article169.Ledger77.count Article169.Ledger77.upper from Ledger77
open Ledger77
variable {N p i : ℕ}

/-- A high-sector product cannot carry any low tag. -/
theorem high_nil (hn : threshold ≤ N) {m : ℕ} (hh : Sector.high m N) :
    V20.low N m = [] := by
  obtain ⟨r,q,hr,hq,hle,he,_,hl⟩ := hh
  apply V20.low_nil
  intro d hd
  obtain ⟨hdp,hdv,_⟩ := Nat.mem_primeFactors.mp hd
  rw [he] at hdv
  have hrd : r ≤ d := by
    rcases hdp.dvd_mul.mp hdv with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq hdp hr).mp h).symm.le
    · exact hle.trans ((Nat.prime_dvd_prime_iff_eq hdp hq).mp h).symm.le
  have hlg := Real.log_le_log (Nat.cast_pos.mpr hr.pos) (Nat.cast_le.mpr hrd)
  have hl0 : 0 < Real.log N := by linarith only [K15.huge hn]
  exact (le_div_iff₀ hl0).mpr (by linarith only [hl,hlg,hl0])

def late (N : ℕ) := (Base57.clean N).filter fun p ↦
  (N-p).primeFactorsList.length < 3 ∧ ∃ i : ℕ, 3 ≤ i ∧ V20.low N (N-p) = [i]

def rebate (N p : ℕ) : ℝ := 18 - V17.positive N (N-p)
def extra (N : ℕ) : ℝ := ∑ p ∈ late N, rebate N p

theorem price (hi : 3 ≤ i) (hi' : i < 16) :
    3.1698113 ≤ V20.debit i ∧ V20.debit i ≤ 12.1698113 := by
  interval_cases i <;> norm_num [V20.debit,V20.debits,List.getD]

theorem exact_rebate (hc : p ∈ Base57.clean N) (hi : 3 ≤ i)
    (ht : V20.low N (N-p) = [i]) :
    rebate N p = V20.debit i ∧ 3.1698113 ≤ rebate N p ∧ rebate N p ≤ 12.1698113 := by
  have hm : i ∈ V20.low N (N-p) := by rw [ht]; simp
  obtain ⟨hl,hu⟩ := price hi (of_decide_eq_true (List.mem_filter.mp hm).2)
  rw [rebate,V17.positive,F06.W_single (mem_filter.mp (mem_inter.mp hc).1).2 ht,
    max_eq_left (by linarith only [hu]),sub_sub_cancel]
  exact ⟨rfl,hl,hu⟩

theorem late_paid (hn : threshold ≤ N) (hp : p ∈ late N) :
    Fits b170 (N-p) ∧ p ∉ Band59.short N ∧ p ∉ A76N18.short N := by
  obtain ⟨hc,hlen,i,hi,ht⟩ := mem_filter.mp hp
  have htwo : Two (N-p) := by
    by_contra h
    have ha : p ∈ Angle.live N := mem_filter.mpr
      ⟨(mem_inter.mp hc).2,(mem_filter.mp (mem_inter.mp hc).1).2,h⟩
    exact hlen.not_ge (Pricing.live_rank hn ha).1
  have hu := (exact_rebate hc hi ht).2.2
  unfold rebate at hu
  refine ⟨?_,?_,?_⟩
  · by_contra hf
    have he := high_nil hn (BG05.obstruction hn hc htwo hf)
    rw [ht] at he
    cases he
  · intro ha
    linarith only [hu,Exchange77.anchor hn ha]
  · intro hb
    have hh := Exchange77.side hn hb
    split at hh <;> linarith only [hu,hh]

theorem extra_lower (N : ℕ) : 3.1698113 * (late N).card ≤ extra N := by
  calc
    _ = ∑ _p ∈ late N, (3.1698113:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hc,_,i,hi,ht⟩ := mem_filter.mp hp
      exact (exact_rebate hc hi ht).2.1

open Angle Bonferroni Pricing FiniteSieve in
theorem weight_bound {N p : ℕ} (hn : 4 ≤ N) (hp : p ∈ primes N) :
    |W N (N-p)| ≤ 468201.05514 := by
  have h : ∀ xs : List Row, (∀ r ∈ xs, r ∈ rows) →
      |account N (N-p) xs| ≤ 650 * ((xs.map Row.amp).sum:ℝ) := by
    intro xs
    induction xs with
    | nil => simp [Tables.account]
    | cons r rs ih =>
      intro hr
      have hx := Exceptions.bound_per_term hn r (hr r List.mem_cons_self) p hp
      have hk := ih (fun s hs => hr s (List.mem_cons_of_mem _ hs))
      have eq : account N (N-p) (r::rs) = (r.amp:ℝ)*term N (N-p) r +
          account N (N-p) rs := by simp [Tables.account]
      rw [eq,List.map_cons,List.sum_cons,Nat.cast_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r.amp)]
      linarith only [hk,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) r.amp)]
  have m := h rows fun _ hr => hr
  have a : (rows.map Row.amp).sum = 7203093156 := by decide +kernel
  rw [a] at m
  rw [raw,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 10^7)]
  norm_num only [Nat.cast_ofNat] at m
  linarith only [m]

/-- Rowwise removal before summing the off-diagonal upper bound. -/
def retained (N r : ℕ) := (Q16.Q N r).filter fun q ↦ N-r*q ∈ Base57.clean N
def missed (N r : ℕ) := (Q16.Q N r).filter fun q ↦ N-r*q ∉ Base57.clean N
def kept (N : ℕ) := ∑ r ∈ U15.rows N, (retained N r).card
def removed (N : ℕ) := ∑ r ∈ U15.rows N, (missed N r).card

theorem split_off (N : ℕ) : kept N + removed N = OffDiagonal.count N := by
  rw [kept,removed,← sum_add_distrib,U15.count_eq]
  exact sum_congr rfl fun r _ ↦ card_filter_add_card_filter_not _

def cleanPairs (N : ℕ) := ((Q02.pairs N).filter fun x ↦ x.1 < x.2).filter
    fun x ↦ N-x.1*x.2 ∈ Base57.clean N

theorem cleanPairs_card (N : ℕ) : (cleanPairs N).card = kept N := by
  have hr : kept N = ∑ r ∈ OffDiagonal.outer N, (retained N r).card := by
    refine sum_subset (filter_subset _ _) ?_
    intro r hr h
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ hq ↦
      h (mem_filter.mpr ⟨hr,U15.r_sq_lt (mem_filter.mp hq).1⟩))
  rw [hr,cleanPairs,Q02.pairs, filter_filter, filter_filter, card_filter,
    sum_product,OffDiagonal.outer,sum_filter]
  refine sum_congr rfl fun r _ ↦ ?_
  by_cases hl : 0.41175 * Real.log N < Real.log r
  · rw [ite_eq_left hl, retained, Q16.Q, filter_filter, card_filter]
    refine sum_congr rfl fun q _ ↦ ?_
    by_cases h : r < q
    · simp [h, h.le, hl]
    · simp [h]
  · simp [hl]

theorem clean_high (N : ℕ) :
    ((Base57.clean N).filter fun p ↦ Sector.high (N-p) N).card ≤ kept N := by
  let f := fun x : ℕ × ℕ ↦ N - x.1 * x.2
  refine le_trans ?_ (show ((cleanPairs N).image f).card ≤ kept N from
    card_image_le.trans (cleanPairs_card N).le)
  apply card_le_card
  intro p hp
  obtain ⟨hp,r,q,hr,hq,hle,he,hbad,hlog⟩ := mem_filter.mp hp
  obtain ⟨hsur,hc⟩ := mem_inter.mp hp
  obtain ⟨hpp,hpN,_,_,hsq⟩ := Exceptions.conditions hc (mem_filter.mp hsur).2
  rw [he] at hsq
  have hne := (Nat.coprime_primes hr hq).mp (Nat.coprime_of_squarefree_mul hsq)
  have hprod : r*q < N := he.symm.trans_lt (Nat.sub_lt (hpp.pos.trans hpN) hpp.pos)
  have hqn := (Nat.le_mul_of_pos_left q hr.pos).trans_lt hprod
  have hback : N - r*q = p := by rw [← he, Nat.sub_sub_self hpN.le]
  have hpair : (r,q) ∈ Q02.pairs N := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩, hle,hprod,?_,hbad,hlog⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (hle.trans_lt hqn), hr⟩
    · exact mem_filter.mpr ⟨mem_range.mpr hqn, hq⟩
    · exact hback.symm ▸ hpp
  exact mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr ⟨hpair,hle.lt_of_ne hne⟩,
    show N-r*q ∈ Base57.clean N by rw [hback]; exact hp⟩,hback⟩

def onChart (N : ℕ) := (Base57.clean N).filter fun p ↦ Fits b170 (N-p)
def away (N : ℕ) := ((primes N).filter fun p ↦ Fits b170 (N-p)) \ Base57.clean N
def highOn (N : ℕ) := (Base57.clean N).filter fun p ↦ Sector.high (N-p) N
def rare (N : ℕ) := V20.survivors N \ Base57.clean N
def rarePay (N : ℕ) := ∑ p ∈ rare N, V17.positive N (N-p)

theorem clean_pool (hc : p ∈ Base57.clean N) : p ∈ pool N :=
  (mem_filter.mp (mem_inter.mp hc).1).1

theorem split_good (N : ℕ) : (onChart N).card + (away N).card = D b170 N := by
  let g := (primes N).filter fun p ↦ Fits b170 (N-p)
  have sub : onChart N ⊆ g := by
    intro p hp
    obtain ⟨hc,hf⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp (clean_pool hc)).1,hf⟩
  have eq : away N = g \ onChart N := by
    ext p
    simp only [away,onChart,g,mem_sdiff,mem_filter]
    tauto
  rw [eq,add_comm,card_sdiff_add_card_eq_card sub]
  rfl

/-- The price of the unclassified rows is computed after clipping. -/
theorem rare_bound (hn : threshold ≤ N) :
    rarePay N ≤ 936402.11028 * (H N / 10^150) := by
  calc
    rarePay N ≤ ∑ _p ∈ rare N, (468201.05514:ℝ) := by
      apply sum_le_sum
      intro p hp
      have hp' : p ∈ pool N := (mem_filter.mp (mem_sdiff.mp hp).1).1
      exact max_le (le_trans (le_abs_self _) (weight_bound
        (tower_facts.2.1.trans hn) (mem_filter.mp hp').1)) (by norm_num)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hc : ((rare N).card:ℝ) ≤ 2 * (H N / 10^150) := BN09.exceptional_card hn
      linarith only [hc]

/-- Both the D-cap and the off-diagonal cap are restricted to clean rows.
    On late short rows even the former cap pays the full single debit. -/
theorem row_bound (hn : threshold ≤ N) (hp : p ∈ pool N) :
    V17.positive N (N-p) +
      14.8301887 * (if p ∈ Band59.short N then (1:ℝ) else 0) +
      13.245283 * (if p ∈ A76N18.short N then (1:ℝ) else 0) +
      0.7924528 * (if p ∈ lowerSide N then (1:ℝ) else 0) +
      (if p ∈ late N then rebate N p else 0) ≤
    (if p ∈ Angle.live N then V17.positive N (N-p) else 0) +
      18 * (if p ∈ onChart N then (1:ℝ) else 0) +
      18 * (if p ∈ highOn N then (1:ℝ) else 0) +
      (if p ∈ rare N then V17.positive N (N-p) else 0) := by
  have h1 : 0 ≤ (if p ∈ Angle.live N then V17.positive N (N-p) else 0) := by
    split
    · exact le_max_right _ _
    · exact le_rfl
  have h2 : 0 ≤ (if p ∈ highOn N then (1:ℝ) else 0) := by split <;> norm_num
  have h3 : 0 ≤ (if p ∈ rare N then V17.positive N (N-p) else 0) := by
    split
    · exact le_max_right _ _
    · exact le_rfl
  by_cases hlate : p ∈ late N
  · obtain ⟨hf,ha,hb⟩ := late_paid hn hlate
    have hg : p ∈ onChart N := mem_filter.mpr ⟨(mem_filter.mp hlate).1,hf⟩
    have hl : p ∉ lowerSide N := fun h ↦ hb (mem_filter.mp h).1
    rw [ite_eq_left hlate,ite_eq_right ha,ite_eq_right hb,ite_eq_right hl,ite_eq_left hg]
    unfold rebate
    linarith only [h1,h2,h3]
  rw [ite_eq_right hlate,add_zero]
  by_cases hc : p ∈ Base57.clean N
  · have hr : p ∉ rare N := fun h ↦ (mem_sdiff.mp h).2 hc
    have hg : p ∈ onChart N ↔ p ∈ Article169.Ledger77.good N := by
      simp [onChart,Article169.Ledger77.good,hc,(mem_filter.mp hp).1]
    have h := Article169.Ledger77.row hn hp
    have hr' : p ∉ Article169.Ledger77.rest N := hr
    rw [ite_eq_right hr',mul_zero,add_zero] at h
    rw [ite_eq_right hr,add_zero]
    simp only [hg]
    exact h
  have ha : p ∉ Band59.short N := fun h ↦ hc (mem_filter.mp (mem_filter.mp h).1).1
  have hb : p ∉ A76N18.short N := fun h ↦ hc (mem_inter.mp (mem_filter.mp h).1).2
  have hl : p ∉ lowerSide N := fun h ↦ hb (mem_filter.mp h).1
  have hg : p ∉ onChart N := fun h ↦ hc (mem_filter.mp h).1
  rw [ite_eq_right ha,ite_eq_right hb,ite_eq_right hl,ite_eq_right hg]
  by_cases hr : rough N (N-p)
  · have he : p ∈ rare N := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,hr⟩,hc⟩
    rw [ite_eq_left he]
    linarith only [h1,h2]
  have hw : V17.positive N (N-p) = 0 := by simp [V17.positive,W,hr]
  linarith only [hw,h1,h2,h3]

def gain (N : ℕ) : ℝ :=
  extra N + 18 * (removed N:ℝ) + 18 * (away N).card + 2 * (H N / 10^143) - rarePay N

theorem gain_lower (hn : threshold ≤ N) :
    3.1698113 * (late N).card + 18 * (removed N:ℝ) + 18 * (away N).card +
      19063597.88972 * (H N / 10^150) ≤ gain N := by
  unfold gain
  linarith only [extra_lower N,rare_bound hn]

theorem gain_pos (hn : threshold ≤ N) : 0 < gain N := by
  refine lt_of_lt_of_le ?_ (gain_lower hn)
  have hp := P13.hpos (above hn)
  positivity

theorem account (hn : threshold ≤ N) :
    Budget64.S N + Ledger77.refund N + gain N - Pool76.bill N - 2 * (H N / 10^143) ≤
      18 * (D b170 N : ℝ) := by
  have ha : Band59.short N ⊆ pool N := fun _ hp ↦
    clean_pool (mem_filter.mp (mem_filter.mp hp).1).1
  have hb : A76N18.short N ⊆ pool N := fun _ hp ↦
    clean_pool (mem_inter.mp (mem_filter.mp hp).1).2
  have hc : lowerSide N ⊆ pool N := (filter_subset _ _).trans hb
  have hd : late N ⊆ pool N := fun _ hp ↦ clean_pool (mem_filter.mp hp).1
  have he : rare N ⊆ pool N := fun _ hp ↦ (mem_filter.mp (mem_sdiff.mp hp).1).1
  have h := sum_le_sum (fun _ hp ↦ row_bound hn hp)
  simp only [sum_add_distrib,← mul_sum,Article169.Ledger77.count ha,
    Article169.Ledger77.count hb,Article169.Ledger77.count hc] at h
  have hl : (∑ p ∈ pool N, if p ∈ Angle.live N then V17.positive N (N-p) else 0) ≤
      ∑ p ∈ Angle.live N, V17.positive N (N-p) := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
      (fun _ _ _ ↦ le_max_right _ _)
  have hh := (Article169.Ledger77.upper (N:=N) (highOn N)).trans
    (Nat.cast_le.mpr (clean_high N))
  have hg := Article169.Ledger77.upper (N:=N) (onChart N)
  have hl' : (∑ p ∈ pool N, if p ∈ late N then rebate N p else 0) = extra N := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hd]; rfl
  have hr : (∑ p ∈ pool N, if p ∈ rare N then V17.positive N (N-p) else 0) = rarePay N := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr he]; rfl
  have hD : ((onChart N).card:ℝ) + (away N).card = D b170 N := by
    exact_mod_cast split_good N
  have hO : (kept N:ℝ) + removed N = OffDiagonal.count N := by
    exact_mod_cast split_off N
  unfold gain Ledger77.refund Pool76.bill Sharp54.bill
  linarith only [h,hl,hh,hg,hl',hr,hD,hO,A76N20.clipped_identity N,V17.total_eq hn]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    Close84.limit N + gain N < Close83.rowBill N +
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := Sieve84.signed hn he
  unfold Close84.limit Close83.rowBill
  unfold Sieve84.main at h
  linarith only [h,Article169.A85N09.account hn]

/-! Sieve form. The contribution from a single tag at level ≥ 3 is an
omitted-prime AP, less just the surviving triples and exceptional rows. -/
def tag (N p : ℕ) : Prop := ∃ i : ℕ, 3 ≤ i ∧ V20.low N (N-p) = [i]
def marksAP (N : ℕ) := (Z08.marked N).filter fun q ↦ 3 ≤ level N q
def apCredit (N : ℕ) := Z08.cost N (marksAP N)
def triples (N : ℕ) := (Thin.piece N 3 1).filter fun p ↦ tag N p
def triplePay (N : ℕ) := ∑ p ∈ triples N, Z08.f N p
def rareDebit (N : ℕ) := ∑ p ∈ rare N, if tag N p then Z08.f N p else 0

theorem ap_sum (N : ℕ) :
    apCredit N = ∑ p ∈ V20.survivors N, if tag N p then Z08.f N p else 0 := by
  unfold apCredit Z08.cost
  simp only [Z08.markedAP_eq,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm,V20.survivors,sum_filter]
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases h : ∃ q ∈ marksAP N, Z08.hit N p q
  · obtain ⟨q,hq,hh⟩ := h
    obtain ⟨hm,hi⟩ := mem_filter.mp hq
    have hq' := (mem_filter.mp hm).1
    have hr := (Z08.rough_iff_marked hp hq' hh).mpr hm
    have hl := (Z08.low_single_iff hp).mpr ⟨q,hq',hh,rfl⟩
    have ht : tag N p := ⟨level N q,hi,hl⟩
    rw [sum_eq_single_of_mem q hq,ite_eq_left hh,ite_eq_left hr,ite_eq_left ht,
      Z08.f_single hl]
    exact fun r hmem hne ↦ ite_eq_right fun h' ↦ hne
      (Z08.hit_unique hh (mem_filter.mp (mem_filter.mp hmem).1).1 h')
  rw [sum_eq_zero fun q hq ↦ ite_eq_right fun h' ↦ h ⟨q,hq,h'⟩]
  by_cases hr : rough N (N-p)
  · have ht : ¬tag N p := by
      rintro ⟨i,hi,hl⟩
      obtain ⟨q,hq,hh,rfl⟩ := (Z08.low_single_iff hp).mp hl
      exact h ⟨q,mem_filter.mpr ⟨(Z08.rough_iff_marked hp hq hh).mp hr,hi⟩,hh⟩
    rw [ite_eq_left hr,ite_eq_right ht]
  rw [ite_eq_right hr]

open private Article169.F07.not_two from Article169.F07

/-- The rank-four case would force a label ≤ 1. -/
theorem tag_triple (hn : threshold ≤ N) (hc : p ∈ Base57.clean N)
    (ht : tag N p) (hlen : 3 ≤ (N-p).primeFactorsList.length) : p ∈ triples N := by
  have hl : p ∈ Angle.live N := mem_filter.mpr ⟨(mem_inter.mp hc).2,
    (mem_filter.mp (mem_inter.mp hc).1).2,Article169.F07.not_two hlen⟩
  obtain ⟨i,hi,hs⟩ := ht
  have h1 : Thin.smallCount N p = 1 := by simp [Thin.smallCount,hs]
  have ha : p ∈ Thin.angles N := mem_filter.mpr ⟨hl,h1.le⟩
  have h3 : Thin.rank N p = 3 := by
    rcases F04.angles_cases hn ha with h|h|h
    · exact h.1
    · exact h.1
    · have hp : p ∈ Thin.piece N 4 1 := mem_filter.mpr ⟨ha,h⟩
      obtain ⟨j,hj,he⟩ := F08.low_label hp
      rw [hs] at he
      have he' : i = j := by simpa using he
      omega
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,h3,h1⟩,i,hi,hs⟩

theorem triple_clean (hp : p ∈ triples N) :
    p ∈ Base57.clean N ∧ p ∈ Angle.live N ∧ Thin.rank N p = 3 ∧ tag N p := by
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  obtain ⟨ha,hlen,_⟩ := mem_filter.mp hp
  have hl := (mem_filter.mp ha).1
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hl
  obtain ⟨hpp,hpN,hnd,_⟩ := Exceptions.conditions hc hr
  have hpool : p ∈ pool N := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hpN,hpp⟩,hr.1,hnd⟩
  exact ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨hpool,hr⟩,hc⟩,hl,hlen,ht⟩

theorem split_ap (hn : threshold ≤ N) :
    apCredit N = extra N + triplePay N + rareDebit N := by
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hs : late N ⊆ Base57.clean N := filter_subset _ _
  have ht : triples N ⊆ Base57.clean N := fun _ hp ↦ (triple_clean hp).1
  suffices (∑ p ∈ Base57.clean N, if tag N p then Z08.f N p else 0) = extra N + triplePay N by
    rw [ap_sum,rareDebit,rare,sum_sdiff_eq_sub sub,this,add_comm,sub_add_cancel]
  have h1 : extra N = ∑ p ∈ Base57.clean N, if p ∈ late N then rebate N p else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]; rfl
  have h2 : triplePay N = ∑ p ∈ Base57.clean N, if p ∈ triples N then Z08.f N p else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]; rfl
  rw [h1,h2,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases htag : tag N p
  · rw [ite_eq_left htag]
    by_cases hlen : (N-p).primeFactorsList.length < 3
    · have hl : p ∈ late N := mem_filter.mpr ⟨hp,hlen,htag⟩
      have hnt : p ∉ triples N := fun h ↦ hlen.not_ge (triple_clean h).2.2.1.ge
      obtain ⟨i,hi,hs⟩ := htag
      rw [ite_eq_left hl,ite_eq_right hnt,add_zero,Z08.f_single hs,(exact_rebate hp hi hs).1]
    have hl : p ∉ late N := fun h ↦ hlen (mem_filter.mp h).2.1
    rw [ite_eq_right hl,ite_eq_left (tag_triple hn hp htag (le_of_not_gt hlen)),zero_add]
  have hl : p ∉ late N := fun h ↦ htag (mem_filter.mp h).2.2
  have ht' : p ∉ triples N := fun h ↦ htag (mem_filter.mp h).2
  rw [ite_eq_right hl,ite_eq_right ht',ite_eq_right htag,zero_add]

/-- The exception allowance is shared: a tagged exception after restoring
its debit costs exactly 18; only an untagged row can cost more. -/
theorem rare_joint (hn : threshold ≤ N) :
    rarePay N + rareDebit N ≤ 936402.11028 * (H N / 10^150) := by
  rw [rarePay,rareDebit,← sum_add_distrib]
  refine le_trans (b := ∑ _p ∈ rare N, (468201.05514:ℝ)) (sum_le_sum ?_) ?_
  · intro p hp
    obtain ⟨hp',hr⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    by_cases ht : tag N p
    · rw [ite_eq_left ht]
      obtain ⟨i,_,hs⟩ := ht
      have hd := (V20.debit_bounds i).2
      rw [V17.positive,F06.W_single hr hs,max_eq_left (by linarith only [hd]),Z08.f_single hs]
      linarith only
    rw [ite_eq_right ht,add_zero]
    exact max_le (le_trans (le_abs_self _) (weight_bound
      (tower_facts.2.1.trans hn) (mem_filter.mp hp').1)) (by norm_num)
  rw [sum_const,nsmul_eq_mul]
  have hc : ((rare N).card:ℝ) ≤ 2 * (H N / 10^150) := BN09.exceptional_card hn
  linarith only [hc]

theorem via_ap (hn : threshold ≤ N) :
    apCredit N - triplePay N + 18 * (removed N:ℝ) + 18 * (away N).card +
      19063597.88972 * (H N / 10^150) ≤ gain N := by
  unfold gain
  linarith only [split_ap hn,rare_joint hn]

/-- Flatten precisely the tagged triples and leave the other angular
weights unchanged. -/
theorem flatten (N : ℕ) :
    (∑ p ∈ Angle.live N, V17.positive N (N-p)) + triplePay N =
    (∑ p ∈ Angle.live N \ triples N, V17.positive N (N-p)) + 18 * (triples N).card := by
  have sub : triples N ⊆ Angle.live N := fun _ hp ↦ (triple_clean hp).2.1
  have h : (∑ p ∈ triples N, V17.positive N (N-p)) + triplePay N =
      18 * (triples N).card := by
    rw [triplePay,← sum_add_distrib]
    refine Eq.trans (b := ∑ _p ∈ triples N, (18:ℝ)) (sum_congr rfl ?_) ?_
    · intro p hp
      obtain ⟨_,hl,_,i,_,hs⟩ := triple_clean hp
      have hd := (V20.debit_bounds i).2
      rw [V17.positive,F06.W_single (mem_filter.mp hl).2.1 hs,
        max_eq_left (by linarith only [hd]),Z08.f_single hs,sub_add_cancel]
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [sum_sdiff_eq_sub sub,← h]
  ring

def apBill (N : ℕ) : ℝ :=
  (∑ p ∈ Angle.live N \ triples N, V17.positive N (N-p)) +
    18 * (triples N).card + 18 * (kept N:ℝ) - J07a.credit N -
    A76N20.negative N - Ledger77.refund N - apCredit N

theorem apBill_eq (hn : threshold ≤ N) :
    apBill N = Close83.rowBill N - extra N - 18 * (removed N:ℝ) - rareDebit N := by
  have hO : (kept N:ℝ) + removed N = OffDiagonal.count N := by
    exact_mod_cast split_off N
  unfold apBill Close83.rowBill Pool76.bill Sharp54.bill
  linarith only [split_ap hn,hO,flatten N,V17.total_eq hn]

theorem ap_margin (hn : threshold ≤ N) (he : Even N) :
    Close84.limit N + 19063597.88972 * (H N / 10^150) < apBill N +
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hm := margin hn he
  unfold gain at hm
  linarith only [hm,apBill_eq hn,rare_joint hn,Nat.cast_nonneg (α:=ℝ) (away N).card]

/-! Below the ordinary cutoff the signed sieve has paid nothing.
    Sieve the cofactor only up to d² r < N and forbid r² separately.
    The leftover cofactor is 1 or a prime. -/
variable {r q : ℕ}
def guardSet (N r : ℕ) :=
  ((primes N).filter fun d ↦ ¬ d ∣ N ∧ r*d^2 < N).erase r

def belowHit (N p r : ℕ) : Prop :=
  r ∣ N-p ∧ ¬ r^2 ∣ N-p ∧ ∀ d ∈ guardSet N r, ¬ d ∣ N-p

def belowAP (N r : ℕ) : ℝ := sumAP N (guardSet N r)
  (fun p ↦ if r ∣ N-p ∧ ¬ r^2 ∣ N-p then 1 else 0)

def below (N : ℕ) := ∑ r ∈ small N ordinary, belowAP N r

theorem belowAP_eq (N r : ℕ) :
    belowAP N r = ∑ p ∈ pool N, if belowHit N p r then (1:ℝ) else 0 := by
  rw [belowAP,expand N (guardSet N r) _ fun d hd ↦
    (mem_filter.mp (mem_filter.mp (mem_erase.mp hd).2).1).2]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases h : ∀ d ∈ guardSet N r, ¬d ∣ N-p
  · rw [indicator,ite_eq_left h,one_mul]
    have e : belowHit N p r ↔ r ∣ N-p ∧ ¬r^2 ∣ N-p :=
      ⟨fun a ↦ ⟨a.1,a.2.1⟩,fun a ↦ ⟨a.1,a.2,h⟩⟩
    simp only [e]
  · rw [indicator,ite_eq_right h,zero_mul,ite_eq_right (show ¬belowHit N p r from fun a ↦ h a.2.2)]

private theorem below_small (hn : threshold ≤ N) (hr : r ∈ small N ordinary)
    (hq : q ∈ small N 0.2945) : r*q^2 < N := by
  have hN : 0 < Real.log N := by linarith only [K15.huge hn]
  have hr' := (div_lt_iff₀ hN).mp (mem_filter.mp hr).2.1
  have hq' := (div_lt_iff₀ hN).mp (mem_filter.mp hq).2.1
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr (is_prime _ _ _ hr).pos
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (is_prime _ _ _ hq).pos
  have hn0 : (0:ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have e : (r:ℝ)*q^2 < N := by
    apply (Real.log_lt_log_iff (by positivity) hn0).mp
    rw [Real.log_mul hp.ne' (pow_pos hq0 _).ne',Real.log_pow,Nat.cast_ofNat]
    unfold ordinary at hr'
    linarith only [hr',hq',hN]
  exact_mod_cast e

theorem below_single (hn : threshold ≤ N) (hr : r ∈ small N ordinary)
    (h : belowHit N p r) : Z08.hit N p r := by
  refine ⟨h.1,fun q hq ↦ h.2.2 q ?_⟩
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨(mem_filter.mp hq).1,
    (mem_filter.mp hq).2.2,below_small hn hr hq⟩⟩

private theorem small_sub (N : ℕ) : small N ordinary ⊆ small N 0.2945 := by
  intro r hr
  obtain ⟨hp,hl,hd⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hp,hl.trans (by norm_num [ordinary]),hd⟩

theorem below_cofactor (hp : p ∈ pool N) (hr : r ∈ small N ordinary)
    (h : belowHit N p r) :
    (N-p).Prime ∨ ∃ q : ℕ, q.Prime ∧ N-p = r*q ∧ N ≤ r*q^2 := by
  obtain ⟨hpp,hm,hnd⟩ := mem_filter.mp hp
  obtain ⟨hpr,hpp⟩ := mem_filter.mp hpp
  have hpN := mem_range.mp hpr
  have hmN := Nat.sub_lt (hpp.pos.trans hpN) hpp.pos
  have hrp := is_prime _ _ _ hr
  obtain ⟨q,he⟩ := h.1
  by_cases hq : q = 1
  · left
    rw [he,hq,mul_one]
    exact hrp
  have hpos : 0 < q := Nat.pos_of_ne_zero fun hz ↦ by simp [he,hz] at hm
  have large : ∀ d : ℕ, d.Prime → d ∣ q → N ≤ r*d^2 := by
    intro d hd hdq
    have hdv : d ∣ N-p := he.symm ▸ dvd_mul_of_dvd_right hdq r
    have hne : d ≠ r := by
      rintro rfl
      exact h.2.1 (by rw [he,sq]; exact Nat.mul_dvd_mul_left _ hdq)
    have hdn : ¬d ∣ N := fun hdn ↦ hnd
      ((Q10.prime_eq_of_dvd_sub hpN.le hpp hd hdn hdv).symm ▸ hdn)
    have hdN := (Nat.le_of_dvd (zero_lt_one.trans hm) hdv).trans_lt hmN
    by_contra! hs
    exact h.2.2 d (mem_erase.mpr ⟨hne,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hdN,hd⟩,hdn,hs⟩⟩) hdv
  have hqp : q.Prime := by
    by_contra hcomp
    have hu := large q.minFac (Nat.minFac_prime hq) (Nat.minFac_dvd q)
    have hsq := Nat.mul_le_mul_left r (Nat.minFac_sq_le_self hpos hcomp)
    exact hmN.not_ge (he.symm ▸ hu.trans hsq)
  exact Or.inr ⟨q,hqp,he,large q hqp (dvd_refl _)⟩

theorem below_away (hn : threshold ≤ N) (hp : p ∈ pool N)
    (hr : r ∈ small N ordinary) (h : belowHit N p r) : p ∈ away N := by
  have hrp := is_prime _ _ _ hr
  obtain ⟨hpp,hm,hnd⟩ := mem_filter.mp hp
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpp,?_⟩,?_⟩
  · rcases below_cofactor hp hr h with hprime|⟨q,hq,he,hb⟩
    · exact Or.inl hprime
    have hl : 0 < Real.log N := by linarith only [K15.huge hn]
    have h1 : (0:ℝ) < r := Nat.cast_pos.mpr hrp.pos
    have h2 : (0:ℝ) < q := Nat.cast_pos.mpr hq.pos
    have hN : (0:ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans (hm.trans_le (Nat.sub_le _ _)))
    have hr' := (div_lt_iff₀ hl).mp (mem_filter.mp hr).2.1
    unfold ordinary at hr'
    have hb' := Real.log_le_log hN (Nat.cast_le (α:=ℝ) |>.mpr hb)
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul h1.ne' (pow_pos h2 _).ne',
      Real.log_pow,Nat.cast_ofNat] at hb'
    have hrq : (r:ℝ) ≤ q := (Real.log_le_log_iff h1 h2).mp (by linarith only [hr',hb',hl])
    refine Or.inr ⟨r,q,hrp,hq,by exact_mod_cast hrq,he,?_⟩
    apply (Real.log_le_log_iff h1 (Real.rpow_pos_of_pos h2 _)).mp
    rw [Real.log_rpow h2,b170]
    linarith only [hr',hb',hl]
  · intro hc
    have hv := (mem_filter.mp (mem_inter.mp hc).1).2
    exact (mem_filter.mp hr).2.1.not_ge (hv.2 r
      (Nat.mem_primeFactors.mpr ⟨hrp,h.1,(zero_lt_one.trans hm).ne'⟩))

/-- No double counting across small prime divisors. -/
theorem below_count (hn : threshold ≤ N) :
    below N = (((pool N).filter fun p ↦ ∃ r ∈ small N ordinary, belowHit N p r).card:ℝ) := by
  unfold below
  simp only [belowAP_eq]
  rw [sum_comm,← sum_boole]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases he : ∃ r ∈ small N ordinary, belowHit N p r
  · rw [ite_eq_left he]
    obtain ⟨r,hr,hh⟩ := he
    rw [sum_eq_single_of_mem r hr,ite_eq_left hh]
    exact fun q hq hne ↦ ite_eq_right fun h ↦ hne
      (Z08.hit_unique (below_single hn hr hh) (small_sub N hq) (below_single hn hq h))
  rw [ite_eq_right he]
  exact sum_eq_zero fun q hq ↦ ite_eq_right fun h ↦ he ⟨q,hq,h⟩

theorem below_bounds (hn : threshold ≤ N) : 0 ≤ below N ∧ below N ≤ (away N).card := by
  rw [below_count hn]
  refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_le_card ?_)⟩
  intro p hp
  obtain ⟨hp,r,hr,h⟩ := mem_filter.mp hp
  exact below_away hn hp hr h

/-- Only ordinary unweighted prime progressions appear, with a difference
    of moduli rD and r²D enforcing the valuation-one constraint. -/
theorem below_expansion (hr : r ∈ small N ordinary) :
    belowAP N r = ∑ t ∈ (guardSet N r).powerset, (-1:ℝ)^t.card *
      (ap N (fun _ ↦ 1) (r * modulus t) - ap N (fun _ ↦ 1) (r^2 * modulus t)) := by
  unfold belowAP sumAP
  refine sum_congr rfl fun t ht ↦ congrArg (_ * ·) ?_
  have hs := mem_powerset.mp ht
  have hc : r.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun d hd ↦ ?_
    obtain ⟨hne,hd'⟩ := mem_erase.mp (hs hd)
    exact (Nat.coprime_primes (is_prime _ _ _ hr)
      (mem_filter.mp (mem_filter.mp hd').1).2).mpr hne.symm
  have hc2 : (r^2).Coprime (modulus t) := hc.pow_left _
  unfold ap
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have hl := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hmul {k : ℕ} (h : k.Coprime (modulus t)) :
      k * modulus t ∣ N-p ↔ modulus t ∣ N-p ∧ k ∣ N-p :=
    ⟨fun h' ↦ ⟨dvd_trans (dvd_mul_left _ _) h',dvd_trans (dvd_mul_right _ _) h'⟩,
      fun h' ↦ h.mul_dvd_of_dvd_of_dvd h'.2 h'.1⟩
  simp only [← Q10.dvd_sub_iff_modEq hl.le,hmul hc,hmul hc2]
  by_cases hd : r^2 ∣ N-p
  · have hd' : r ∣ N-p := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd
    simp [hd,hd']
  by_cases hd' : r ∣ N-p <;> simp [hd,hd']

/-- The extra credit here requires no additional rank-two
    or Fits test and charges rank-three overlaps exactly once. -/
def bill (N : ℕ) := apBill N - 18 * below N

theorem bill_le (hn : threshold ≤ N) :
    bill N + 3.1698113 * (late N).card + 18 * (removed N:ℝ) + 18 * below N ≤
      Close83.rowBill N := by
  have hd : 0 ≤ rareDebit N := by
    apply sum_nonneg
    intro p _
    split
    · exact Z08.f_nonneg N p
    · exact le_rfl
  rw [bill,apBill_eq hn]
  linarith only [hd,extra_lower N]

theorem final_margin (hn : threshold ≤ N) (he : Even N) :
    Close84.limit N + 19063597.88972 * (H N / 10^150) < bill N +
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hm := margin hn he
  unfold gain at hm
  unfold bill
  linarith only [hm,apBill_eq hn,rare_joint hn,(below_bounds hn).2]

/-! A second, fully compensated sieve. Flatten ALL singleton rows before
sieving. No singleton AP estimate, short-row input, or early-band refund
is used on the right. -/
def flat (N p : ℕ) : ℝ := V17.positive N (N-p) + Z08.f N p

theorem flat_cases (hr : rough N (N-p)) :
    flat N p = 18 ∨ flat N p = V17.positive N (N-p) := by
  match h : V20.low N (N-p) with
  | [] => right; simp [flat,Z08.f,h]
  | [i] =>
    left
    have hd := (V20.debit_bounds i).2
    rw [flat,V17.positive,F06.W_single hr h,
      max_eq_left (by linarith only [hd]),Z08.f_single h,sub_add_cancel]
  | _ :: _ :: _ => right; simp [flat,Z08.f,h]

theorem flat_nonneg (N p : ℕ) : 0 ≤ flat N p :=
  add_nonneg (le_max_right _ _) (Z08.f_nonneg N p)

theorem flat_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    flat N p ≤ (if p ∈ Angle.live N then flat N p else 0) +
      18 * (if p ∈ onChart N then (1:ℝ) else 0) +
      18 * (if p ∈ highOn N then (1:ℝ) else 0) +
      468201.05514 * (if p ∈ rare N then (1:ℝ) else 0) := by
  have hr := (mem_filter.mp hp).2
  have h0 : 0 ≤ (if p ∈ Angle.live N then flat N p else 0) := by
    split
    · exact flat_nonneg N p
    · exact le_rfl
  have h1 : 0 ≤ (if p ∈ onChart N then (1:ℝ) else 0) := by split <;> norm_num
  have h2 : 0 ≤ (if p ∈ highOn N then (1:ℝ) else 0) := by split <;> norm_num
  have h3 : 0 ≤ (if p ∈ rare N then (1:ℝ) else 0) := by split <;> norm_num
  by_cases hc : p ∈ Base57.clean N
  · by_cases ht : Two (N-p)
    · have hu : flat N p ≤ 18 := by
        rcases flat_cases hr with h|h
        · exact h.le
        rw [h]
        exact max_le (Tables.cap _ _ ht) (by norm_num)
      by_cases hf : Fits b170 (N-p)
      · have hg : p ∈ onChart N := mem_filter.mpr ⟨hc,hf⟩
        rw [ite_eq_left hg]
        linarith only [h0,h2,h3,hu]
      have hh : p ∈ highOn N := mem_filter.mpr ⟨hc,BG05.obstruction hn hc ht hf⟩
      rw [ite_eq_left hh]
      linarith only [h0,h1,h3,hu]
    have hl : p ∈ Angle.live N := mem_filter.mpr ⟨(mem_inter.mp hc).2,hr,ht⟩
    rw [ite_eq_left hl]
    linarith only [h1,h2,h3]
  have he : p ∈ rare N := mem_sdiff.mpr ⟨hp,hc⟩
  have hu : flat N p ≤ 468201.05514 := by
    rcases flat_cases hr with h|h
    · rw [h]; norm_num
    rw [h]
    exact max_le (le_trans (le_abs_self _) (weight_bound (tower_facts.2.1.trans hn)
      (mem_filter.mp (mem_filter.mp hp).1).1)) (by norm_num)
  rw [ite_eq_left he]
  linarith only [h0,h1,h2,hu]

theorem flat_total (N : ℕ) :
    (∑ p ∈ V20.survivors N, flat N p) =
      sumAP N (small N ordinary) (Z08.compensated N) + J07a.credit N + A76N20.negative N := by
  have h : (∑ p ∈ V20.survivors N, V17.positive N (N-p)) =
      ∑ p ∈ pool N, V17.positive N (N-p) := by
    rw [V20.survivors,sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases hr : rough N (N-p)
    · rw [ite_eq_left hr]
    simp [hr,V17.positive,W]
  have he := A76N20.clipped_identity N
  rw [Budget64.S,Z08.signed_eq,← Z08.singleCost_eq, Z08.singleCost_eq_f] at he
  simp only [flat,sum_add_distrib]
  linarith only [h,he]

def flatBill (N : ℕ) := (∑ p ∈ Angle.live N, flat N p) + 18 * (kept N:ℝ) -
    J07a.credit N - A76N20.negative N - 18 * below N

theorem flat_account (hn : threshold ≤ N) :
    sumAP N (small N ordinary) (Z08.compensated N) - flatBill N -
      936402.11028 * (H N / 10^150) ≤ 18 * (D b170 N:ℝ) := by
  have h := sum_le_sum (fun _ hp ↦ flat_row hn hp)
  have hu (s : Finset ℕ) :
      (∑ p ∈ V20.survivors N, if p ∈ s then (1:ℝ) else 0) ≤ s.card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card fun _ hp ↦ (mem_filter.mp hp).2)
  simp only [sum_add_distrib,← mul_sum,flat_total] at h
  have hl : (∑ p ∈ V20.survivors N, if p ∈ Angle.live N then flat N p else 0) ≤
      ∑ p ∈ Angle.live N, flat N p := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
      (fun p _ _ ↦ flat_nonneg N p)
  have hh := (hu (highOn N)).trans (Nat.cast_le.mpr (clean_high N))
  have hr := (hu (rare N)).trans (BN09.exceptional_card hn)
  have hD : ((onChart N).card:ℝ) + (away N).card = D b170 N := by
    exact_mod_cast split_good N
  unfold flatBill
  linarith only [h,hl,hu (onChart N),hh,hr,hD,(below_bounds hn).2]

#print axioms row_bound
#print axioms gain_pos
#print axioms margin
#print axioms rare_joint
#print axioms flat_row
#print axioms below_expansion
#print axioms below_count
#print axioms split_ap
#print axioms gain_lower
#print axioms bill_le
#print axioms final_margin
#print axioms flat_account
end Article169.A85N09
