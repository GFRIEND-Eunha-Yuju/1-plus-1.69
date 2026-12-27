import Route60.Pool60

/-! Restore just the two off-anchor early bands before truncating the signed sum. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24576
open scoped Classical

namespace Article169.R64A11
open Finset Filter Base59 Base60 BM19 Anchor57
open private Article169.BQ19.account Article169.BQ19.repeated Article169.BQ19.on_pool
  Article169.BQ19.exchange_one Article169.BQ19.exchange_two from Route60.Q19
open private Article169.BP07.price Article169.BP07.exchange from Route59.P07
variable {N p : ℕ}

def restored (N p : ℕ) : ℝ :=
  boosted N p + 0.16 * (b N p : ℝ) + ∑ q ∈ off N p, (0.1345 - V04.size N q)

/-- Only keep long complements that are positive after restoring the actual payments. -/
def paid (N : ℕ) := (Shift59.long N).filter fun p ↦ 0 < restored N p

def light (N : ℕ) := (paid N).filter fun p ↦ b N p ≤ 1

private theorem survivor (hp : p ∈ Base59.single N) : p ∈ V20.survivors N :=
  (mem_inter.mp (mem_filter.mp hp).1).1

theorem restored_eq (hp : p ∈ Base59.single N) :
    restored N p = boosted N p + ∑ q ∈ off N p, Base57.pay N q := by
  rw [restored, add_assoc, BQ01.card (survivor hp), mul_comm (0.16 : ℝ),
    ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine congrArg (boosted N p + ·) (sum_congr rfl fun q hq ↦ ?_)
  have hu := BQ03.off_size hq
  unfold Base57.pay Base57.y
  rw [max_eq_right (by linarith only [hu])]
  ring

private theorem ceiling (hp : p ∈ Base59.single N) :
    restored N p ≤ 0.277455 + ∑ r ∈ start N p, BQ19.premium N r := by
  have hsub := sum_le_sum_of_subset_of_nonneg (f := Base57.pay N)
    (BQ03.off_subset_rest (survivor hp)) (fun _ _ _ ↦ le_max_left _ _)
  have hx := BQ02.point hp
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hp).2
  rw [hr,sum_singleton] at hx
  rw [restored_eq hp,hr,sum_singleton]
  have hu : V04.size N r - 0.099455 ≤ BQ19.premium N r := le_max_right _ _
  linarith only [hx,hsub,hu]

/-- Retain the ordered-pair premium cancellation even at newly positive points. -/
private theorem row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (if p ∈ Base59.single N then restored N p else 0) +
      (if p ∈ Article169.BQ19.repeated N then boosted N p else 0) +
      (∑ x ∈ (start N p).offDiag, BQ19.premium N x.1) ≤
    (if p ∈ Band59.short N then (0.277455 : ℝ) else 0) +
      (if p ∈ paid N then (0.277455 : ℝ) else 0) +
      (∑ r ∈ start N p, BQ19.premium N r) +
      ∑ x ∈ (start N p).offDiag, Article169.BP07.price N x := by
  by_cases hs : p ∈ Base59.single N
  · have hk := (mem_filter.mp hs).2
    have hnot : p ∉ Article169.BQ19.repeated N := fun h ↦ by
      have := (mem_filter.mp h).2
      omega
    obtain ⟨r,hr⟩ := card_eq_one.mp hk
    have hem : (start N p).offDiag = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hx
      rw [hr,mem_singleton] at ha hb
      exact hab (ha.trans hb.symm)
    simp only [ite_eq_left hs, ite_eq_right hnot, hem, sum_empty, add_zero]
    by_cases hl : (N-p).primeFactorsList.length < 3
    · simp only [Band59.short,paid,Shift59.long,mem_filter,hs,hl,not_le.mpr hl,
        true_and,false_and,ite_true,ite_false,add_zero]
      exact ceiling hs
    simp only [Band59.short,paid,Shift59.long,mem_filter,hs,hl,le_of_not_gt hl,
      true_and,ite_false,zero_add]
    split
    · exact ceiling hs
    exact (le_of_not_gt ‹¬ 0 < restored N p›).trans (by
      have : 0 ≤ ∑ r ∈ start N p, BQ19.premium N r :=
        sum_nonneg fun _ _ ↦ le_max_left _ _
      simpa only [zero_add] using this)
  have hpos : p ∉ BQ19.positive N := fun h ↦ hs (mem_filter.mp h).1
  have hshort : p ∉ Band59.short N := fun h ↦ hs (mem_filter.mp h).1
  have hpaid : p ∉ paid N := fun h ↦ hs (mem_filter.mp (mem_filter.mp h).1).1
  simpa only [ite_eq_right hpos,ite_eq_right hs,ite_eq_right hshort,ite_eq_right hpaid,
    zero_add] using Article169.BQ19.account hn hp

theorem ledger (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    pureMass N + 0.16 * hitsOne N + Side60.centre N + multi N ≤
      0.277455 * (((Band59.short N).card : ℝ) + ((paid N).card : ℝ)) +
        0.038862829203 * H N := by
  have hs : Base59.single N ⊆ V20.survivors N := fun _ hp ↦ survivor hp
  have ht : Article169.BQ19.repeated N ⊆ V20.survivors N :=
    fun _ hp ↦ (mem_inter.mp (mem_filter.mp hp).1).1
  have hu : Band59.short N ⊆ V20.survivors N := fun _ hp ↦ hs (mem_filter.mp hp).1
  have hv : paid N ⊆ V20.survivors N :=
    fun _ hp ↦ hs (mem_filter.mp (mem_filter.mp hp).1).1
  have h := sum_le_sum (s := V20.survivors N) fun _ hp ↦ row hn hp
  simp only [sum_add_distrib] at h
  rw [← Article169.BQ19.on_pool hs (restored N), ← Article169.BQ19.on_pool ht (boosted N),
    ← Article169.BQ19.exchange_two, ← Article169.BQ19.on_pool hu (fun _ ↦ 0.277455),
    ← Article169.BQ19.on_pool hv (fun _ ↦ 0.277455), sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← Article169.BQ19.exchange_one,
    ← Article169.BP07.exchange] at h
  unfold Article169.BP07.price Article169.BQ19.repeated restored at h
  simp only [sum_add_distrib, ← mul_sum] at h
  unfold pureMass hitsOne Side60.centre multi
  linarith only [h,BQ19.premium_net hn he hb,BP05.weighted_strong hn he hb]

private theorem multiplicity (N : ℕ) :
    2 * ((Direct60.marked N).card : ℝ) ≤ hitsOne N + ((Direct60.once N).card : ℝ) := by
  rw [Direct60.marked, Direct60.once, hitsOne, ← sum_boole, ← sum_boole, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  by_cases h : 0 < b N p
  · rw [ite_eq_left h]
    by_cases h1 : b N p = 1
    · norm_num [h1]
    rw [ite_eq_right h1, add_zero, mul_one]
    exact_mod_cast (show 2 ≤ b N p by omega)
  simp [show b N p = 0 by omega]

private theorem remove_multiple (N : ℕ) :
    ((paid N).card : ℝ) + ((Direct60.once N).card : ℝ) ≤
      ((light N).card : ℝ) + ((Direct60.marked N).card : ℝ) := by
  have hs : Direct60.once N ⊆ Direct60.marked N := by
    intro p hp
    obtain ⟨hm,hb⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hm, by omega⟩
  have hu : paid N ⊆ light N ∪ (Direct60.marked N \ Direct60.once N) := by
    intro p hp
    by_cases h : b N p ≤ 1
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    have hm := (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hm,by omega⟩,
      fun ho ↦ h (mem_filter.mp ho).2.le⟩)
  have hc := (card_le_card hu).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hs] at hc
  have := card_le_card hs
  exact_mod_cast (show (paid N).card + (Direct60.once N).card ≤
    (light N).card + (Direct60.marked N).card by omega)

private theorem budget (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hf : (D b170 N : ℝ) ≤ (3439258 : ℝ) / 10^12 * H N) :
    0.16403860933646 * H N + 0.16 * hitsOne N < 0.277455 * ((paid N).card : ℝ) := by
  have hs : ((Band59.short N).card : ℝ) ≤ (D b170 N : ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  linarith only [ledger hn he hb,BP09.clean hn,BQ15.bonus hn he hb,Direct60.centre N,
    Direct60.first_floor hn he hb,hs,hf,P13.hpos (above hn)]

/-- Multiple hits are removed in full. Each marked point still earns 0.042545,
and each exactly-once point earns another 0.117455. -/
theorem light_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hf : (D b170 N : ℝ) ≤ (3439258 : ℝ) / 10^12 * H N) :
    0.6530682113362 * H N < ((light N).card : ℝ) := by
  obtain ⟨hm,ho⟩ := Direct60.distinct hn he hb
  linarith only [budget hn he hb hf,remove_multiple N,multiplicity N,hm,ho,P13.hpos (above hn)]

theorem paid_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hf : (D b170 N : ℝ) ≤ (3439258 : ℝ) / 10^12 * H N) :
    0.7927746940532 * H N < ((paid N).card : ℝ) := by
  linarith only [budget hn he hb hf,Direct60.off_weight hn he hb,P13.hpos (above hn)]

/-- Zero hits force active rank three or four. With one hit the payment is at most
0.2945, so the shifted weight is positive and the rank is at most five. -/
theorem light_support (hn : threshold ≤ N) (hp : p ∈ light N) :
    p ∈ Shift59.long N ∧
    ((b N p = 0 ∧ p ∈ Base59.active N 3 ∪ Base59.active N 4) ∨
     (p ∈ Direct60.once N ∧ p ∈ Shift59.retained N ∧
       (N-p).primeFactorsList.length ∈ Icc 3 5)) := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hw⟩ := mem_filter.mp ha
  obtain ⟨hs,hk⟩ := mem_filter.mp hl
  refine ⟨hl,?_⟩
  rw [restored_eq hs] at hw
  have hc := BQ01.card (survivor hs)
  rcases (show b N p = 0 ∨ b N p = 1 by omega) with h | h
  · have hem := card_eq_zero.mp (hc.symm.trans h)
    rw [hem,sum_empty,add_zero] at hw
    have ho : p ∈ Single58.once N := by
      rw [BP13.once_eq]
      exact mem_filter.mpr ⟨hl,hw⟩
    refine Or.inl ⟨h,?_⟩
    rcases Single58.ranks hn ho with h3 | h4
    · exact mem_union_left _ (mem_filter.mpr ⟨ho,h3⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ho,h4⟩)
  obtain ⟨q,hq⟩ := card_eq_one.mp (hc.symm.trans h)
  have hmem : q ∈ off N p := by simp [hq]
  have hpr := Nat.prime_of_mem_primeFactors
    (mem_sdiff.mp (BQ03.off_subset_rest (survivor hs) hmem)).1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hpr.one_le
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hsize : 0 ≤ V04.size N q :=
    div_nonneg (Real.log_nonneg hq1) (Real.log_nonneg hn1)
  have hpay : Base57.pay N q ≤ 0.2945 :=
    max_le (by norm_num) (sub_le_self _ hsize)
  rw [hq,sum_singleton] at hw
  have hr : p ∈ Shift59.retained N := mem_filter.mpr ⟨hs,by linarith only [hpay,hw]⟩
  exact Or.inr ⟨mem_filter.mpr ⟨hs,h⟩,hr,mem_Icc.mpr ⟨hk,(Shift59.rank hn hr).2⟩⟩

/-- The zero-hit part consists only of active primes of rank three or four. -/
def unmarked (N : ℕ) :=
  (Base59.active N 3 ∪ Base59.active N 4).filter fun p ↦ b N p = 0

private theorem hits_upper (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    hitsOne N < 0.90874805960422 * H N := by
  have h : hitsOne N ≤ Base60.mixed N := by
    have hs : Base59.single N ⊆ V20.survivors N := fun _ hp ↦ survivor hp
    unfold Base60.mixed
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by positivity)
    unfold hitsOne
    refine sum_le_sum fun p hp ↦ ?_
    rw [a,(mem_filter.mp hp).2,Nat.cast_one,one_mul]
  linarith only [h,(BQ07.bounds hn he hb).2,BQ16.sidePairs hn he,Band55.small_error hn hb,
    P13.hpos (above hn)]

theorem unmarked_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hf : (D b170 N : ℝ) ≤ (3439258 : ℝ) / 10^12 * H N) :
    0.2065257645227 * H N < ((unmarked N).card : ℝ) := by
  have hs : light N ⊆ unmarked N ∪ Direct60.once N := by
    intro p hp
    rcases (light_support hn hp).2 with ⟨hz,ha⟩ | ⟨ho,_⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,hz⟩)
    · exact mem_union_right _ ho
  have hc : ((light N).card : ℝ) ≤ ((unmarked N).card : ℝ) + ((Direct60.once N).card : ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hm : ((Direct60.marked N).card : ℝ) ≤ hitsOne N := by
    rw [Direct60.marked,← sum_boole,hitsOne]
    refine sum_le_sum fun p _ ↦ ?_
    split
    · exact_mod_cast (show 1 ≤ b N p by omega)
    exact Nat.cast_nonneg _
  linarith only [hc,hm,budget hn he hb hf,remove_multiple N,hits_upper hn he hb,
    P13.hpos (above hn)]

/-- Total long support, with the improved band integral and the ordered block cost. -/
theorem long_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hf : (D b170 N : ℝ) ≤ (3439258 : ℝ) / 10^12 * H N) :
    1.9263185334238 * H N < ((Shift59.long N).card : ℝ) := by
  have hs : (V20.survivors N).filter (fun p ↦ (start N p).card = 1) ⊆
      Base59.single N ∪ (V20.survivors N \ Base57.clean N) := by
    intro p hp
    obtain ⟨hm,hk⟩ := mem_filter.mp hp
    by_cases hc : p ∈ Base57.clean N
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,hk⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hm,hc⟩)
  have hi := (BN07.isolate N).trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _)))
  rw [Nat.cast_add] at hi
  have hc : ((Band59.short N).card : ℝ) + ((Shift59.long N).card : ℝ) =
      ((Base59.single N).card : ℝ) := by
    rw [← Nat.cast_add]
    unfold Band59.short Shift59.long
    simp only [← not_lt]
    exact_mod_cast card_filter_add_card_filter_not (s := Base59.single N)
      (fun p ↦ (N-p).primeFactorsList.length < 3)
  have hshort : ((Band59.short N).card : ℝ) ≤ (D b170 N : ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  have hu : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [hi,hc,hshort,hf,hu,BN09.exceptional_card hn,BQ15.band hn he hb,
    BN07.block_upper hn he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- A sufficient count estimate involving only existing rank and marking sets.
The two summands are disjoint because the second requires exactly one hit. -/
theorem count_of_rank_bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : (((Base59.active N 3 ∪ Base59.active N 4) \ Direct60.marked N).card : ℝ) +
      (((Direct60.once N ∩ Shift59.retained N).filter fun p ↦
        (N-p).primeFactorsList.length ∈ Icc 3 5).card : ℝ) ≤ 0.6530682113362 * H N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  by_contra! hf
  apply (light_lower hn he hb hf).not_ge
  refine le_trans ?_ h
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p hp
  rcases (light_support hn hp).2 with ⟨hz,ha⟩ | ⟨ho,hr,hk⟩
  · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,fun hm ↦
      (Nat.ne_of_gt (mem_filter.mp hm).2) hz⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨ho,hr⟩,hk⟩)

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (D b170 N : ℝ) ≤ (3439258 : ℝ) / 10^12 * H N →
    1.9263185334238 * H N < ((Shift59.long N).card : ℝ) ∧
    0.7927746940532 * H N < ((paid N).card : ℝ) ∧
    0.6530682113362 * H N < ((light N).card : ℝ) ∧
    0.2065257645227 * H N < ((unmarked N).card : ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he hf
  exact ⟨long_lower hn he hb hf,paid_lower hn he hb hf,light_lower hn he hb hf,
    unmarked_lower hn he hb hf⟩

#print axioms ledger
#print axioms light_support
#print axioms light_lower
#print axioms paid_lower
#print axioms unmarked_lower
#print axioms long_lower
#print axioms count_of_rank_bound
#print axioms eventual

end Article169.R64A11
