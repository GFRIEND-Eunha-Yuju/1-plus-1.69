import Count75

/-! Recover two different losses in the row budget: the signed-to-positive
projection on the entire pool, and the upper envelope on ranks 5 to 7.
The second recovery is made before bounding the sum of the envelope. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A76N20
open Finset Filter Sift Tables Angle Pricing Charge55
open private Article169.Next75A10.point from Next75A10
open private Article169.BQ12.incl from Route60.Q12
variable {N : ℕ}

def uncredited (N p : ℕ) : ℝ :=
  max (-W N (N-p)) 0 - J07a.rebate N (N-p)

def negative (N : ℕ) := ∑ p ∈ pool N, uncredited N p

theorem negative_nonneg (N : ℕ) : 0 ≤ negative N := by
  refine sum_nonneg fun p hp => sub_nonneg.mpr (J07a.rebate_le ?_)
  obtain ⟨hpN,hp'⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact Nat.sub_lt (hp'.pos.trans (mem_range.mp hpN)) hp'.pos

theorem clipped_identity (N : ℕ) :
    Budget64.S N + J07a.credit N + negative N =
      ∑ p ∈ pool N, V17.positive N (N-p) := by
  rw [Budget64.S, Joint.on_pool, J07a.credit, negative, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold uncredited V17.positive
  rcases le_total (W N (N-p)) 0 with h|h
  · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h]
    ring
  · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h]
    ring

/-- Improved budget expressed entirely on live rows and the unused pool.
This equality does not refer to D or to a count of short complements. -/
theorem signed_bill (hn : threshold ≤ N) :
    Sharp54.bill N - negative N =
      (∑ p ∈ live N, W N (N-p)) + 18 * (OffDiagonal.count N:ℝ) -
        ∑ p ∈ pool N \ live N, max (-W N (N-p)) 0 := by
  have hs : live N ⊆ pool N := by
    intro p hp
    obtain ⟨hc,hr,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hr.1,(Exceptions.conditions hc hr).2.2.1⟩
  have h : (∑ p ∈ live N, V17.positive N (N-p)) =
      (∑ p ∈ live N, W N (N-p)) + ∑ p ∈ live N, max (-W N (N-p)) 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold V17.positive
    rcases le_total (W N (N-p)) 0 with h|h
    · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,add_neg_cancel]
    · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h,add_zero]
  rw [Sharp54.bill,V17.total_eq hn,h,negative,J07a.credit,sum_sdiff_eq_sub hs]
  simp only [uncredited,sum_sub_distrib]
  ring

theorem account (hn : threshold ≤ N) :
    Budget64.S N - Sharp54.bill N + negative N - 181 * H N / 10^100 ≤
      18 * (D b170 N : ℝ) := by
  have hx : Budget64.S N + J07a.credit N + negative N ≤
      ∑ p ∈ primes N, max (W N (N-p)) 0 := by
    rw [clipped_identity]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)
  have h := signed_to_count N (fun m => max (W N m) 0) (fun m hm =>
    max_le (Tables.cap N m hm) (by norm_num))
  simp only [signed,loss,max_assoc,max_self] at h
  unfold Sharp54.bill
  have ht := V17.total_bound hn
  unfold loss at ht
  linarith only [hx,h,ht,(OffDiagonal.sandwich hn).2]

def envelope (N : ℕ) :=
  ∑ p ∈ Next75A10.rows N, (Next75A10.due N p -
    (V17.positive N (N-p) + Next75A10.bonus N p))

theorem envelope_nonneg (N : ℕ) : 0 ≤ envelope N :=
  sum_nonneg fun _ hp => sub_nonneg.mpr (Article169.Next75A10.point hp)

/-- Retain the difference on the charged rows. It is disjoint from
Next75A10.unused and is measured after Next75A10.refund. -/
theorem envelope_identity (hn : threshold ≤ N) :
    Top.total N - Next75A10.low N + Next75A10.credits N + envelope N =
      (∑ p ∈ V20.survivors N, Next75A10.due N p) +
      ((∑ i ∈ range 19, Top.feeAP N i) + R70A11.refund N) := by
  have hs : Next75A10.rows N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  have hh : (∑ i ∈ Ico 5 8, reduced N (charge N) i) +
      Next75A10.refund N + envelope N =
        ∑ p ∈ Next75A10.rows N, Next75A10.due N p := by
    unfold reduced
    rw [sum_fiberwise_eq_sum_filter (live N) (Ico 5 8) (fun p => (N-p).primeFactorsList.length)
      (fun p => max (W N (N-p) - pay (charge N) (N-p)) 0)]
    change (∑ p ∈ Next75A10.rows N, U20.residual N (N-p)) + _ + _ = _
    rw [Next75A10.refund,envelope,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← add_assoc,V17.residual_add_min]
    ring
  rw [Top.total,← hv,← sum_Ico_consecutive _ (by decide : 3 ≤ (5:ℕ)) (by decide : 5 ≤ (8:ℕ)),
    Next75A10.credits,Next75A10.unused,sum_sdiff_eq_sub hs,Next75A10.low]
  linarith only [hh]

theorem improved (hn : threshold ≤ N) (he : Even N) :
    41.21265658718690195540 * H N + Pool75.correction N -
      (142.535878900000351520237 + 903.698112) * totalErr N -
      Count75.low N + negative N + envelope N < 18 * (D b170 N:ℝ) := by
  have h := account hn
  unfold Sharp54.bill at h
  unfold Count75.low Count75.chart
  linarith only [Pool75.explicit_sieve hn he,h,envelope_identity hn,
    Next75A10.budget hn he,R70A11.all_fees hn he,Side75A09.chart_paid hn,P13.hpos (above hn)]

/-- A uniformly negative, identifiable block on rank four. Its estimate
uses only the low word and the number of distinct prime factors. -/
def block15 (N : ℕ) := (V20.survivors N).filter fun p =>
  (N-p).primeFactors.card = 4 ∧
    ∃ i ∈ List.range 10, ∃ j ∈ List.range 10, i ≤ j ∧ V20.low N (N-p) = [i,j,15]

set_option maxHeartbeats 80000000 in
private theorem block_check :
    ∀ i ∈ List.range 10, ∀ j ∈ List.range 10, i ≤ j →
      Pattern.score [i,j,15] ≤ -31698112 := by decide +kernel

theorem block_credit (N : ℕ) : 3.1698112 * ((block15 N).card : ℝ) ≤ negative N := by
  have sub : block15 N ⊆ pool N := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have h (p : ℕ) (hp : p ∈ block15 N) : 3.1698112 ≤ uncredited N p := by
    obtain ⟨hv,hk,i,hi,j,hj,hle,hl⟩ := mem_filter.mp hp
    have hr := (mem_filter.mp hv).2
    have he := block_check i hi j hj hle
    rw [Pattern.score_eq] at he
    have hr' : (units [i,j,15]:ℝ) ≤ -31698112 := by exact_mod_cast he
    rw [uncredited,J07a.rebate,ite_eq_left hr,hk,W,ite_eq_left hr,V20.units_low,hl]
    norm_num
    linarith only [hr']
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg sub ?_)
  intro p hp _
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact sub_nonneg.mpr (J07a.rebate_le (Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos))

theorem signed_count (hn : threshold ≤ N) (he : Even N) :
    65.04547779206312064896 * H N + Pool75.correction N -
      142.535878900000351520237 * totalErr N -
      ((∑ p ∈ live N, W N (N-p)) + 18 * (OffDiagonal.count N:ℝ)) < 18 * (D b170 N:ℝ) := by
  have h : 0 ≤ ∑ p ∈ pool N \ live N, max (-W N (N-p)) 0 :=
    sum_nonneg fun _ _ => le_max_right _ _
  linarith only [account hn,signed_bill hn,Pool75.explicit_sieve hn he,h,P13.hpos (above hn)]

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N →
    Count75.low N - negative N - envelope N +
      (142.535878900000351520237 + 903.698112) * totalErr N ≤
      41.21259468054290195540 * H N + Pool75.correction N) : Statement312 := by
  intro N he hn
  linarith only [improved hn he,h N he hn]

#print axioms clipped_identity
#print axioms signed_bill
#print axioms account
#print axioms envelope_identity
#print axioms improved
#print axioms block_credit
#print axioms signed_count
#print axioms printed
end Article169.A76N20
