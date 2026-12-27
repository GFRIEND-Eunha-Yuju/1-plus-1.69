import Pair77

/-! A signed charge for the empty labels. Each hit pays 28/18 of the
R76 debit. Subtract ten units of the normalized R77 score after the pair
fee. The residual cost is confined to rows missing a specific prime band. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A78N10
open Finset Sift Charge55 Real
open B76N10 (debit window wt)
open A76N10 (emptyRows)
open A77N10 (windowErr)
open private Article169.B76N10.rows Article169.B76N10.facts from B76N10
variable {N p q : ℕ}

private theorem empty_sub (_hn : threshold ≤ N) :
    emptyRows N ⊆ V20.survivors N := by
  intro p hp
  exact F01.core_subset_survivors N (F01.live_subset_core N
    (mem_filter.mp (mem_filter.mp hp).1).1)

theorem debit_nonneg (N p : ℕ) : 0 ≤ debit N p :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ hq ↦
    sub_nonneg.mpr (Article169.B76N10.facts (mem_filter.mp hq).1).2.2.2.le)

theorem debit_empty (hp : p ∈ emptyRows N) : 18 ≤ debit N p := by
  rw [B76N10.empty_eq] at hp
  unfold debit
  linarith only [Article169.B76N10.rows hp]

private theorem debit_total (N : ℕ) :
    (∑ p ∈ V20.survivors N, debit N p) = (18/0.10805) * B76N10.major N := by
  unfold debit
  rw [← mul_sum]
  congr 1
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

def signed (N p : ℕ) := (28/18) * debit N p -
  (5000/89) * (Unified77.term N p - Pair77.fee N p)

theorem signed_empty (hn : threshold ≤ N) (hp : p ∈ emptyRows N) :
    18 ≤ signed N p := by
  have hf : 0 ≤ Pair77.fee N p := by unfold Pair77.fee; positivity
  unfold signed
  linarith only [debit_empty hp,Unified77.cap hn (empty_sub hn hp),hf]

def delta (N : ℕ) := Base58.triples N - Next75A17.cap N

theorem delta_le (hn : threshold ≤ N) (he : Even N) :
    delta N ≤ 1.00000000000001 * (totalErr N - windowErr N) := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold delta
  linarith only [(le_max_right _ _).trans h,h',hs,hp,A77N10.joint_error hn he,
    A77N10.partition N,R70A12.marked_le N]

theorem signed_total (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, signed N p) ≤
      -(1.0014006176072 * H N) - 53.339727759668 * (H N / log N) +
        138.34269663 * totalErr N + 19.39657566 * windowErr N + 10 * delta N := by
  unfold signed delta Next75A17.cap
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,debit_total]
  have h := Surplus77.lower hn he
  unfold Unified77.total at h
  have h' := Pair77.upper hn he
  unfold Pair77.spent at h'
  have hp := P13.hpos (above hn)
  linarith only [h,h',A77N10.budget hn he,Triples74.scale hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N),Band55.total_nonneg N,A77N10.window_nonneg N]

/-- The negative part must be charged separately. The signed sum by itself
does not bound the number of unlabelled triples. -/
def compensation (N : ℕ) :=
  ∑ p ∈ V20.survivors N, max 0 (-signed N p)

theorem raw_empty (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ emptyRows N, U20.residual N (N-p)) + 1.0014006176072 * H N +
      53.339727759668 * (H N / log N) ≤ compensation N + 157.73927230 * totalErr N := by
  have h : (∑ p ∈ emptyRows N, U20.residual N (N-p)) ≤
      ∑ p ∈ V20.survivors N, (signed N p + max 0 (-signed N p)) := by
    refine le_trans (b := ∑ p ∈ emptyRows N, (signed N p + max 0 (-signed N p)))
      (sum_le_sum fun p hp ↦ ?_) (sum_le_sum_of_subset_of_nonneg (empty_sub hn) ?_)
    · rw [A76N10.empty_price hp]
      exact (signed_empty hn hp).trans (le_add_of_nonneg_right (le_max_left _ _))
    · intro p _ _
      exact neg_le_iff_add_nonneg'.mp (le_max_right _ _)
  rw [sum_add_distrib] at h
  unfold compensation
  linarith only [h,signed_total hn he,delta_le hn he,A77N10.window_le N,
    Band55.total_nonneg N,A77N10.window_nonneg N]

/-- After all degree-one and degree-two exceptions are removed, only
the positive Pair77 rows can require a residual charge. -/
def liveWeight (N p : ℕ) : ℝ :=
  if p ∈ Pair77.rows N then Pair77.weight N p else 0

def flow (N p : ℕ) : ℝ := (28/18) * debit N p - (5000/89) * liveWeight N p

def unpaid (N : ℕ) := (V20.survivors N).filter fun p ↦ flow N p < 0

def gap (N : ℕ) := ∑ p ∈ unpaid N, -flow N p

def credit (N : ℕ) :=
  (∑ p ∈ V20.survivors N \ emptyRows N, max (flow N p) 0) +
  ∑ p ∈ emptyRows N, (flow N p - 18)

private theorem weight_cap (hn : threshold ≤ N) (p : ℕ) : liveWeight N p ≤ 0.178 := by
  unfold liveWeight
  split
  · rename_i hp
    have hf := (mem_filter.mp hp).1
    have he : 0 ≤ Pair77.fee N p := by unfold Pair77.fee; positivity
    unfold Pair77.weight
    exact (sub_le_self _ he).trans (Support77.price hn hf).1
  · norm_num

theorem pay_empty (hn : threshold ≤ N) (hp : p ∈ emptyRows N) :
    18 ≤ flow N p := by
  unfold flow
  linarith only [debit_empty hp,weight_cap hn p]

theorem credit_nonneg (hn : threshold ≤ N) : 0 ≤ credit N :=
  add_nonneg (sum_nonneg fun _ _ ↦ le_max_right _ _)
    (sum_nonneg fun _ hp ↦ sub_nonneg.mpr (pay_empty hn hp))

theorem gap_nonneg (N : ℕ) : 0 ≤ gap N :=
  sum_nonneg fun _ hp ↦ neg_nonneg.mpr (mem_filter.mp hp).2.le

theorem unpaid_subset (hn : threshold ≤ N) :
    unpaid N ⊆ Pair77.rows N \ emptyRows N := by
  intro p hp
  have h := (mem_filter.mp hp).2
  refine mem_sdiff.mpr ⟨?_,fun hc ↦ by linarith only [h,pay_empty hn hc]⟩
  by_contra hx
  rw [flow,liveWeight,ite_eq_right hx] at h
  linarith only [h,debit_nonneg N p]

theorem flow_balance (hn : threshold ≤ N) :
    18 * ((emptyRows N).card : ℝ) + credit N - gap N =
      (∑ p ∈ V20.survivors N, signed N p) +
        (5000/89) * (Unified77.total N - Unified77.expense N - Pair77.rebate N) := by
  have hs : Pair77.rows N ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (Support77.clean hn (mem_filter.mp hp).1)).1
  have ht : (∑ p ∈ V20.survivors N, liveWeight N p) = Pair77.charge N := by
    unfold liveWeight Pair77.charge
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  have hg : (∑ p ∈ V20.survivors N, max (flow N p) 0) =
      (∑ p ∈ V20.survivors N, flow N p) + gap N := by
    rw [gap,unpaid,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    split
    · rename_i h; rw [max_eq_right h.le,add_neg_cancel]
    · rename_i h; rw [max_eq_left (le_of_not_gt h),add_zero]
  have hc : 18 * ((emptyRows N).card:ℝ) + credit N =
      ∑ p ∈ V20.survivors N, max (flow N p) 0 := by
    have h : (∑ p ∈ emptyRows N, max (flow N p) 0) = ∑ p ∈ emptyRows N, flow N p :=
      sum_congr rfl fun p hp ↦ max_eq_left (by linarith only [pay_empty hn hp])
    rw [credit,← sum_sdiff (empty_sub hn),h,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  rw [hc,hg,add_sub_cancel_right]
  unfold signed flow
  simp only [sum_sub_distrib,← mul_sum,ht]
  have h := Pair77.separate hn
  unfold Pair77.spent at h
  unfold Unified77.total
  linarith only [h]

/-- Explicit cost of the no-low-label rows after the signed transfer.
Only a positive shortfall on the new support needs another payment. -/
theorem transfer (hn : threshold ≤ N) (he : Even N) :
    18 * ((emptyRows N).card : ℝ) + credit N + 10 * (Band59.short N).card +
      (5000/89) * Pair77.rebate N + 1.001400617607 * H N +
      53.339727759668 * (H N / log N) ≤
      10 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ)) + gap N +
      138.34269663 * totalErr N + 19.39657566 * windowErr N + 10 * delta N := by
  linarith only [flow_balance hn,signed_total hn he,Unified77.book hn,P13.hpos (above hn)]

theorem empty_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ emptyRows N, U20.residual N (N-p)) + credit N +
      10 * (Band59.short N).card + (5000/89) * Pair77.rebate N ≤
      -(1.001400617607 * H N) - 53.339727759668 * (H N / log N) +
      10 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ)) + gap N +
      157.73927230 * totalErr N := by
  rw [sum_congr rfl (fun p hp ↦ A76N10.empty_price (N := N) (p := p) hp),
      sum_const,nsmul_eq_mul]
  linarith only [transfer hn he,delta_le hn he,A77N10.window_le N,
    Band55.total_nonneg N,A77N10.window_nonneg N]

/-- The old refund has already been used in Sieve76.marked. Return it
exactly once before taking the new row-level residual. -/
def account (N : ℕ) := Sieve76.marked N + B76N10.refund N + gap N +
  10 * (OffDiagonal.count N:ℝ) - credit N - 10 * (Band59.short N).card -
  (5000/89) * Pair77.rebate N

def saving (N : ℕ) :=
  118.404003283789 * (H N / log N) + 5.3207547 * Third58.refund N +
  28.8436751 * Next75A17.pairErr N + 25.6738637 * B76N17.singleErr N +
  31.107476740000405040524 * windowErr N +
  22.504052400000405040524 * (totalErr N - R70A12.markedErr N)

theorem saving_nonneg (hn : threshold ≤ N) : 0 ≤ saving N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold saving
  linarith only [hf,hp,hs,A77N10.window_nonneg N,R70A12.marked_le N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The same inputs as Sieve77.marked. The 28 on the right includes
the ten representation units in the transfer. -/
theorem marked (hn : threshold ≤ N) (he : Even N) :
    53.170828176017411390827 * H N - 209.436574030001 * totalErr N -
      account N + Ledger77.refund N + saving N < 28 * (D b170 N:ℝ) := by
  have h := A77N06.bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  have ht := Ledger77.account hn
  unfold Pool76.bill at ht
  unfold account saving Sieve76.marked
  have hp := P13.hpos (above hn)
  linarith only [Sieve77.joint hn he,transfer hn he,delta_le hn he,ht,h,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N),Band55.total_nonneg N,
    A77N10.window_nonneg N]

/-- At fixed denominator the better of the R77 account and the signed
transfer is always available. -/
def extra (N : ℕ) :=
  (18/28) * (53.170828176017411390827 * H N - 209.436574030001 * totalErr N -
      account N + Ledger77.refund N + saving N) -
  (19.538732314960411390827 * H N - 61.093877400000585040524 * totalErr N -
      Sieve76.marked N + Ledger77.refund N + A77N10.bonus N)

theorem marked_best (hn : threshold ≤ N) (he : Even N) :
    19.538732314960411390827 * H N - 61.093877400000585040524 * totalErr N -
      Sieve76.marked N + Ledger77.refund N + A77N10.bonus N + max 0 (extra N) <
      18 * (D b170 N:ℝ) := by
  rw [add_max,add_zero]
  refine max_lt (Sieve77.marked hn he) ?_
  unfold extra
  linarith only [marked hn he]

open Tables BQ16

private theorem hit (hp : p ∈ V20.survivors N) (hq : q ∈ (N-p).primeFactors)
    (hl : 0.2945 ≤ V04.size N q) (hu : V04.size N q < 0.36935) :
    q ∈ (window N).filter (fun q ↦ q ∣ N-p) := by
  obtain ⟨hs,hr⟩ := mem_filter.mp hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hlt : N-p < N := Nat.sub_lt (Nat.zero_lt_of_lt
    (mem_range.mp (mem_filter.mp (mem_filter.mp hs).1).1)) (mem_filter.mp (mem_filter.mp hs).1).2.pos
  exact mem_filter.mpr ⟨V04.mem_band.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hr.1) hd).trans_lt hlt),hpr⟩,
    F11.not_dvd_of_hit hs hpr hd,hl,hu⟩,hd⟩

/-- A single prime in this strip already pays the entire live fee. -/
theorem forbidden_band (hn : threshold ≤ N) (hp : p ∈ unpaid N)
    (hq : q ∈ (N-p).primeFactors) (hl : 0.2945 ≤ V04.size N q) :
    0.33076071428571428 < V04.size N q := by
  by_contra! h
  obtain ⟨hs,hu⟩ := mem_filter.mp hp
  have hw := hit hs hq hl (by linarith only [h])
  have hh := single_le_sum (f := wt N)
    (fun _ ht ↦ sub_nonneg.mpr (Article169.B76N10.facts (mem_filter.mp ht).1).2.2.2.le) hw
  unfold flow debit at hu
  unfold wt at hh hu
  linarith only [hh,hu,h,weight_cap hn p]

/-- The exact price paid by the low primes is 0.07485 per label plus
the Base57 deficit. This retains the deficit when a row has just one label. -/
private theorem cover (hn : threshold ≤ N) (hp : p ∈ unpaid N) :
    0.36935 * ((N-p).primeFactorsList.length:ℝ) - 1 <
      0.07485 * (Thin.smallCount N p:ℝ) + Base57.cost N p +
        (0.10805/18) * debit N p := by
  have ha := (mem_sdiff.mp (unpaid_subset hn hp)).1
  have hc := Support77.clean hn (mem_filter.mp ha).1
  have hs := (mem_inter.mp hc).1
  have hr := (mem_filter.mp hs).2
  obtain ⟨hp',hlt,_⟩ := Exceptions.conditions (mem_inter.mp hc).2 hr
  have hm := Nat.sub_lt (hp'.pos.trans hlt) hp'.pos
  have hb : V04.size N (N-p) < 1 := by
    rw [V04.size,div_lt_one (log_pos (by exact_mod_cast hr.1.trans hm))]
    exact log_lt_log (by exact_mod_cast zero_lt_one.trans hr.1) (by exact_mod_cast hm)
  obtain ⟨hk,hsum⟩ := BG19.clean_sizes hc
  let T := (N-p).primeFactors
  let C := (window N).filter fun q ↦ q ∣ N-p
  have h : (∑ q ∈ T, wt N q) ≤
      (∑ q ∈ T, if level N q < 16 then (0.07485:ℝ) else 0) +
      (∑ q ∈ T, Base57.pay N q) + ∑ q ∈ C, wt N q := by
    have he : (∑ q ∈ T, if q ∈ C then wt N q else 0) ≤ ∑ q ∈ C, wt N q := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hq ↦ (mem_filter.mp hq).2)
        (fun _ ht _ ↦ sub_nonneg.mpr (Article169.B76N10.facts (mem_filter.mp ht).1).2.2.2.le)
    refine le_trans ?_ (add_le_add le_rfl he)
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun q hq ↦ ?_
    have hpos : 0 ≤ Base57.pay N q := le_max_left _ _
    by_cases hw : q ∈ C
    · rw [ite_eq_left hw]
      exact le_add_of_nonneg_left (add_nonneg (by split <;> norm_num) hpos)
    rw [ite_eq_right hw,add_zero]
    by_cases hl : level N q < 16
    · rw [ite_eq_left hl]
      unfold wt Base57.pay Base57.y
      linarith only [le_max_right (0:ℝ) (0.2945 - V04.size N q)]
    rw [ite_eq_right hl,zero_add]
    exact le_trans (sub_nonpos.mpr (le_of_not_gt fun hu ↦
      hw (hit hs hq (F04.level16_iff.mp (le_of_not_gt hl)) hu))) hpos
  have heq : (∑ q ∈ T, wt N q) = ((N-p).primeFactorsList.length:ℝ)*0.36935 -
      V04.size N (N-p) := by
    unfold T wt
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hk,hsum]
  rw [heq,← sum_filter,sum_const,nsmul_eq_mul] at h
  unfold T C at h
  rw [← F04.smallCount_eq] at h
  unfold Base57.cost debit
  linarith only [h,hb]

theorem labels (hn : threshold ≤ N) (hp : p ∈ unpaid N) :
    1 ≤ Thin.smallCount N p ∧ (N-p).primeFactorsList.length ≤ Thin.smallCount N p + 2 := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp (unpaid_subset hn hp)
  obtain ⟨_,_,_,hk,hd,_⟩ := Pair77.geometry hn ha
  have hh := cover hn hp
  have ht : Base57.cost N p ≤ (Thin.smallCount N p:ℝ) * 0.1895 := by
    rw [BG19.cost_low,F04.smallCount_eq]
    refine (sum_le_sum (s := BG19.lowFactors N p) (g := fun _ ↦ (0.1895:ℝ)) ?_).trans_eq ?_
    · intro q hq
      exact max_le (by norm_num) (by unfold Base57.y; linarith only [hd q (mem_filter.mp hq).1])
    · rw [sum_const,nsmul_eq_mul]; rfl
  have hf := (mem_filter.mp hp).2
  unfold flow at hf
  have h₀ : 1 ≤ Thin.smallCount N p := by
    by_contra! h
    have he : V20.low N (N-p) = [] := List.length_eq_zero_iff.mp (show Thin.smallCount N p = 0 by omega)
    exact hb (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,
      mem_Ico.mpr (by omega)⟩,he⟩)
  refine ⟨h₀,?_⟩
  by_contra! h
  have h₁ : (4:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast (show 4 ≤ (N-p).primeFactorsList.length by omega)
  have h₂ : (Thin.smallCount N p:ℝ) ≤ 1 := by exact_mod_cast (show Thin.smallCount N p ≤ 1 by omega)
  linarith only [hh,ht,h₁,h₂,hf,weight_cap hn p]

/-- Only a row containing a label below 13 can remain after the last three
bands are charged. -/
def core (N : ℕ) := (unpaid N).filter fun p ↦ ∃ i ∈ V20.low N (N-p), i < 13
def residue (N : ℕ) := ∑ p ∈ core N, -flow N p

private theorem last_counts (s : List ℕ) (hs : ∀ i ∈ s, 13 ≤ i ∧ i < 16) :
    s.count 1 = 0 ∧ s.count 2 = 0 ∧ s.length = s.count 13 + s.count 14 + s.count 15 := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hl,hu⟩ := hs x (by simp)
    obtain ⟨h1,h2,h3⟩ := ih (fun i hi ↦ hs i (List.mem_cons_of_mem _ hi))
    interval_cases x <;> simp [h1,h2,h3] <;> omega

private theorem last_point (hn : threshold ≤ N) (hp : p ∈ unpaid N \ core N) :
    -flow N p ≤ 8.135 * ((countAt N p 13:ℝ) + countAt N p 14 + countAt N p 15) := by
  obtain ⟨hu,ho⟩ := mem_sdiff.mp hp
  have hs := (mem_filter.mp hu).1
  obtain ⟨h1,h2,h3⟩ := last_counts (V20.low N (N-p)) (by
    intro i hi
    refine ⟨le_of_not_gt fun h ↦ ho (mem_filter.mpr ⟨hu,i,hi,h⟩),?_⟩
    exact of_decide_eq_true (List.mem_filter.mp hi).2)
  have he : (countAt N p 13:ℝ) + countAt N p 14 + countAt N p 15 = Thin.smallCount N p := by
    unfold countAt Thin.smallCount
    rw [BN01.band_card hs (by decide : 13 < 16),BN01.band_card hs (by decide : 14 < 16),
      BN01.band_card hs (by decide : 15 < 16)]
    exact_mod_cast h3.symm
  rw [he]
  have ha := (mem_sdiff.mp (unpaid_subset hn hu)).1
  have hc := (labels hn hu).1
  by_cases ht : 2 ≤ Thin.smallCount N p
  · have ht' : (2:ℝ) ≤ Thin.smallCount N p := by exact_mod_cast ht
    unfold flow
    linarith only [weight_cap hn p,debit_nonneg N p,ht']
  have hv : Unified77.side N p = 0 := by
    unfold Unified77.side countAt
    rw [BN01.band_card hs (by decide : 1 < 16),BN01.band_card hs (by decide : 2 < 16),h1,h2]
    norm_num
  have hh := cover hn hu
  have hk : (3:ℝ) ≤ (N-p).primeFactorsList.length := by
    exact_mod_cast (Pricing.live_rank hn (mem_filter.mp (mem_filter.mp ha).1).1).1
  have hx : Thin.smallCount N p = 1 := by omega
  rw [hx,Nat.cast_one] at hh ⊢
  rw [flow,liveWeight,ite_eq_left ha,Pair77.weight,hv,Base57.score]
  have hf : 0 ≤ Pair77.fee N p := by unfold Pair77.fee; positivity
  linarith only [hk,hh,hf,debit_nonneg N p]

private theorem local_band (hn : threshold ≤ N) (he : Even N) {i : ℕ} (hi : i < 16) :
    J12a.bandCount N i ≤ (T09.X N * Q11.density (small N ordinary)) * (BE15.budget i:ℝ)
      + B76N17.singleErr N := by
  have hs : J12a.band N i ⊆ G19.late N := filter_subset _ _
  have herr := sum_le_sum_of_subset_of_nonneg (f := excess N (R70A12.wide N)) hs
      (fun _ _ _ => abs_nonneg _)
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (BE15.band_mass hn hi) hp) herr)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq =>
    (Charge55.pointwise hn he (hs hq) (R70A12.wide N)).trans (add_le_add ?_ le_rfl)
  have hq1 := (Prime55.facts hn (hs hq)).1.one_le
  have hg : (0:ℝ) ≤ R70A12.gain i := by unfold R70A12.gain; positivity
  have hh := (le_add_of_nonneg_right hg).trans (R70A12.factor_gain hn hi hq)
  unfold R70A12.mult BD19.multiplier at hh
  unfold scalar
  rw [← mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh
    (sub_nonneg.mpr (by exact_mod_cast hq1))) hp

open private Article169.A76N18.counts from A76N18

theorem last_budget (hn : threshold ≤ N) (he : Even N) :
    gap N ≤ residue N + 28.053738567784 * H N + 24.405 * B76N17.singleErr N := by
  have hnum : 8.135 * 12.902353 * (BE15.budget 13 + BE15.budget 14 + BE15.budget 15) ≤
      (28.053738567784:ℚ) := by decide +kernel
  have hnn : 0 ≤ BE15.budget 13 + BE15.budget 14 + BE15.budget 15 := by decide +kernel
  have hv := (Rat.cast_le (K:=ℝ)).mpr hnum
  have hw := (Rat.cast_le (K:=ℝ)).mpr hnn
  push_cast at hv hw
  have h : (∑ p ∈ unpaid N \ core N, -flow N p) ≤
      8.135 * (J12a.bandCount N 13 + J12a.bandCount N 14 + J12a.bandCount N 15) := by
    rw [Article169.A76N18.counts,Article169.A76N18.counts,Article169.A76N18.counts,
      ← sum_add_distrib,← sum_add_distrib,mul_sum]
    refine (sum_le_sum fun _ hp ↦ last_point hn hp).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · exact fun _ hp ↦ (mem_filter.mp (mem_sdiff.mp hp).1).1
    · intro p _ _; positivity
  rw [sum_sdiff_eq_sub (show core N ⊆ unpaid N from filter_subset _ _)] at h
  unfold gap residue
  linarith only [h,local_band hn he (by decide : 13 < 16),local_band hn he (by decide : 14 < 16),
    local_band hn he (by decide : 15 < 16),mul_le_mul_of_nonneg_right (Integrated56.product hn he) hw,
    mul_le_mul_of_nonneg_right hv (P13.hpos (above hn)).le]


theorem single_le (hn : threshold ≤ N) (he : Even N) :
    B76N17.singleErr N ≤ 1.00000000000001 * totalErr N := by
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [ht,hp,A77N10.joint_error hn he,A77N10.partition N,
    R70A12.marked_le N,A77N10.window_nonneg N]

/-- All unpaid rows with labels only from 13 through 15 have been
eliminated. The remaining sum is taken over actual nonempty labels. -/
theorem empty_after_bands (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ emptyRows N, U20.residual N (N-p)) + credit N +
      10 * (Band59.short N).card + (5000/89) * Pair77.rebate N ≤
      27.052337950177 * H N - 53.339727759668 * (H N / log N) +
      10 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ)) + residue N +
      182.14427231 * totalErr N := by
  linarith only [empty_upper hn he,last_budget hn he,single_le hn he,Band55.total_nonneg N]

def coreCost (N : ℕ) :=
  Sieve76.marked N + B76N10.refund N + residue N + 10 * (OffDiagonal.count N:ℝ) -
    credit N - 10 * (Band59.short N).card - (5000/89) * Pair77.rebate N

/-- The three band errors are absorbed by the singleton reserve. -/
theorem core_count (hn : threshold ≤ N) (he : Even N) :
    25.117089608233411390827 * H N - 209.436574030001 * totalErr N -
      coreCost N + Ledger77.refund N + (saving N - 24.405 * B76N17.singleErr N) <
      28 * (D b170 N:ℝ) := by
  have h := marked hn he
  unfold account at h
  unfold coreCost
  linarith only [h,last_budget hn he]

theorem retained (hn : threshold ≤ N) : 0 ≤ saving N - 24.405 * B76N17.singleErr N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold saving
  linarith only [hf,hp,hs,A77N10.window_nonneg N,R70A12.marked_le N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem core_geometry (hn : threshold ≤ N) (hp : p ∈ core N) :
    p ∈ Pair77.rows N ∧ p ∉ emptyRows N ∧
    (∃ i ∈ V20.low N (N-p), 1 ≤ i ∧ i ≤ 12) ∧
    ((N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4) ∧
    (N-p).primeFactorsList.length ≤ Thin.smallCount N p + 2 ∧
    (∀ q ∈ (N-p).primeFactors, 0.105 ≤ V04.size N q ∧
      (V04.size N q < 0.2945 ∨ 0.33076071428571428 < V04.size N q)) := by
  obtain ⟨hu,i,hi,hl⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_sdiff.mp (unpaid_subset hn hu)
  obtain ⟨_,_,_,hr,hs,_⟩ := Pair77.geometry hn ha
  have hz : (V20.low N (N-p)).count 0 = 0 := by
    rw [← BN01.band_card (mem_filter.mp hu).1 (by decide : 0 < 16)]
    exact (mem_filter.mp (mem_filter.mp ha).1).2
  have hne : i ≠ 0 := fun he ↦ List.count_eq_zero.mp hz (he ▸ hi)
  exact ⟨ha,hb,⟨i,hi,by omega,by omega⟩,hr,(labels hn hu).2,fun q hq ↦
    ⟨hs q hq,or_iff_not_imp_left.mpr fun ht ↦ forbidden_band hn hu hq (le_of_not_gt ht)⟩⟩


/-- Cardinality version retaining the incidence deductions on every
remaining row. The sum is nonnegative, independently of the size of D. -/
def deductions (N : ℕ) :=
  ∑ p ∈ core N, ((28/18) * debit N p +
    (5000/89) * (Pair77.fee N p + Clip76.tail N p))

theorem deductions_nonneg (N : ℕ) : 0 ≤ deductions N := by
  refine sum_nonneg fun p _ ↦ ?_
  have hd := debit_nonneg N p
  unfold Pair77.fee Clip76.tail
  positivity

theorem residue_cap (hn : threshold ≤ N) :
    residue N + deductions N ≤ 10 * ((core N).card : ℝ) := by
  unfold residue deductions
  rw [← sum_add_distrib]
  refine le_trans (b := ∑ _p ∈ core N, (10:ℝ)) (sum_le_sum fun p hp ↦ ?_) ?_
  · have ha := (core_geometry hn hp).1
    rw [flow,liveWeight,ite_eq_left ha]
    linarith only [Pair77.weight_cap hn ha]
  · rw [sum_const,nsmul_eq_mul,mul_comm]

theorem core_card (hn : threshold ≤ N) (he : Even N) :
    25.117089608233411390827 * H N - 209.436574030001 * totalErr N -
      Sieve76.marked N - B76N10.refund N - 10 * ((core N).card : ℝ) -
      10 * (OffDiagonal.count N:ℝ) + credit N + 10 * (Band59.short N).card +
      (5000/89) * Pair77.rebate N + deductions N + Ledger77.refund N +
      (saving N - 24.405 * B76N17.singleErr N) < 28 * (D b170 N:ℝ) := by
  have h := core_count hn he
  unfold coreCost at h
  linarith only [h,residue_cap hn]

#print axioms core_card
#print axioms signed_total
#print axioms transfer
#print axioms marked_best
#print axioms empty_after_bands
#print axioms core_count
#print axioms core_geometry
#print axioms retained
end Article169.A78N10
