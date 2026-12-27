import Close84

/-!
Use two disjoint payments.  Rows with a single anchor have no draw on
the cubic anchor reserve.  The 011 fee belongs to the pair rebate
in Balance78, outside the short-count refund.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000
open scoped Classical
namespace Article169.A85N14
open Finset Sift Charge55 Base59 Anchor57
open BQ16 (countAt)
open A79N04.Estimate (rowPay reserveAt hitsA unused ids)
open private Article169.A81N14.cap_pos Article169.A81N14.toll_nn from A81N14
open private Article169.A77N16.shared Article169.A77N16.shared_nn from A77N16
variable {N p q r i : ℕ}

section Fee

/-- All the 11 component is available on anchored rows.  The largest
multiplicity k(4-k) is four and occurs at two anchors. -/
theorem collected (N : ℕ) : 0.021125 * A80N18.pool N ≤ A79N18.collected N := by
  rw [A80N18.pool,mul_sum,A79N18.collected,A78N18.anchored,sum_filter]
  refine sum_le_sum fun p _ => ?_
  let k := countAt N p 0
  have h : (4-k)*k ≤ 4 := by
    by_cases hk : k ≤ 4
    · interval_cases k <;> decide
    rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]; decide
  have hm := (Nat.cast_le (α:=ℝ)).mpr h
  dsimp only [k] at hm
  push_cast at hm
  by_cases hk : countAt N p 0 ≠ 0
  · rw [ite_eq_left hk,A80N18.poolAt,Balance78.fee,Balance78.units]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) ((countAt N p 1).choose 2)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (countAt N p 1)) (Nat.cast_nonneg (countAt N p 2)),
      Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 2),
      Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
  simp [A80N18.poolAt,not_ne_iff.mp hk]

def takeFee (N : ℕ) := (500/89) * (0.021125 * A81N18.Reserve.hit N)

theorem fee_le (hn : threshold ≤ N) :
    takeFee N + (500/89) * A79N18.untouched N ≤ (500/89) * Balance78.rebate N := by
  unfold takeFee
  rw [A79N18.split]
  linarith only [collected N,A81N18.Reserve.bounded hn]

def errors (N : ℕ) :=
  0.356039325842697 * A81N18.Reserve.third N + 0.237359550561801 * A81N18.Reserve.spare N

theorem fee_floor (hn : threshold ≤ N) (he : Even N) :
    0.00000130061114086496 * H N ≤ takeFee N + errors N := by
  unfold errors takeFee A81N18.Reserve.hit
  linarith only [A81N18.Reserve.narrow hn he,A81N18.Reserve.third_nn N,
    A81N18.Reserve.spare_nn N,P13.hpos (above hn),
    le_max_left (3 * A76N15.raw N - A76N15.extra N (J12a.band N 0)) (0:ℝ)]
#print axioms collected
#print axioms fee_floor
end Fee

section Reserves

/-- Single anchors and the B81N14 draw live on disjoint sets. -/
def singlePay (N : ℕ) := (500/89) * ∑ p ∈ single N, reserveAt N p

theorem singlePay_le (N : ℕ) : singlePay N ≤ B81N14.rent N := by
  have hd : Disjoint (B81N14.rows N) (single N) :=
    disjoint_left.mpr fun _ hp hs => (mem_sdiff.mp hp).2 hs
  have hs : B81N14.rows N ∪ single N ⊆ V20.survivors N := by
    refine union_subset ?_ ?_
    · exact fun _ hp => (mem_inter.mp (mem_sdiff.mp hp).1).1
    exact fun _ hp => (mem_inter.mp (mem_filter.mp hp).1).1
  have hu := sum_le_sum_of_subset_of_nonneg (f:=reserveAt N) hs
    (fun _ _ _ => A79N04.Estimate.reserveAt_nonneg _ _)
  rw [sum_union hd] at hu
  have hm : B81N14.draw N ≤ (500/89) * ∑ p ∈ B81N14.rows N, reserveAt N p := by
    rw [B81N14.draw,mul_sum]
    refine sum_le_sum fun p _ => ?_
    have hc : countAt N p 0 = (start N p).card := rfl
    have hpay (j : ℕ) : 0 ≤ rowPay N p j := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    have ha : 0 ≤ ∑ j ∈ ids, rowPay N p j * unused (hitsA N j p) := by
      refine sum_nonneg fun j _ => mul_nonneg (hpay j) ?_
      unfold A79N04.Estimate.unused
      split <;> positivity
    have hb := sum_nonneg (s:=Ico 12 16) fun j _ => hpay j
    rw [reserveAt,hc,B81N14.anchor]
    split
    · rename_i h
      simp [h]
    linarith only [ha,hb]
  unfold singlePay B81N14.rent A79N04.reserve
  linarith only [hu,hm]

theorem reserved (hn : threshold ≤ N) (he : Even N) :
    singlePay N + 1.894 * A81N18.Reserve.third N +
      2.929333333333332 * A81N18.Reserve.spare N ≤ Rank83.net N := by
  have hr := singlePay_le N
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ A81N14.shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  have hm : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (A81N13.extra_nonneg hn)
      (mul_nonneg (by norm_num) (A81N04.earlyRebate_nonneg N))))
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (A81N04.retainedRebate_nonneg N))) (le_max_left _ _)
  unfold B81N14.rent at hr
  unfold Rank83.net B81N14.kept B81N14.refund B81N14.common
    B81N14.carry Window79.extra B81N14.singles
  linarith only [hr,hb,hs,ht,hm,A79N16.orient_nn N,A79N08.early_nn N,A78N03.credit_nonneg N 0.222,
    A79N08.choice_nonneg N,A79N13.returned_nonneg N,A79N13.anchorErr_nonneg N,
    A79N13.gain_nonneg N,A79N04.Estimate.fee_nonneg N,A80N13.uplift_nonneg hn he,
    Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,B81N14.free_nn N,
    Article169.A77N16.shared_nn N,A79N16.fee_nn N 1,
    A81N18.Reserve.spare_nn N,A81N18.Reserve.third_nn N,A81N19.retained_gain hn,B81N19.keeps N]

#print axioms reserved
end Reserves

section Tail
open A81N14 (row toll edge rough)
open R66A11 (cap)
open private Article169.A79N04.Estimate.subset Article169.A79N04.Estimate.gapA
  Article169.A79N04.Estimate.rangeA from A79N04

def voucher (N p : ℕ) := (500/89) * reserveAt N p

theorem voucher_nn (N p : ℕ) : 0 ≤ voucher N p :=
  mul_nonneg (by norm_num) (A79N04.Estimate.reserveAt_nonneg N p)

private theorem cap_range (hp : p ∈ single N) :
    0.178 + 100/1149 ≤ cap N p ∧ cap N p ≤ 0.283 := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hp).2
  have h := BM19.start_size (show r ∈ start N p by simp [hr])
  unfold ordinary at h
  rw [cap,hr,sum_singleton]
  constructor <;> linarith only [h.1,h.2]

private theorem no_hit (hn : threshold ≤ N) (hp : p ∈ single N)
    (hx : 0.26955 < cap N p) : hitsA N 11 p = 0 := by
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro r hr
  obtain ⟨hz,hd⟩ := mem_filter.mp hr
  have ha : r ∈ start N p := mem_filter.mpr ⟨Article169.A79N04.Estimate.subset hn 11 hz,hd⟩
  obtain ⟨s,hs⟩ := card_eq_one.mp (mem_filter.mp hp).2
  have he : r = s := mem_singleton.mp (hs ▸ ha)
  have h := (Article169.A79N04.Estimate.rangeA hn (show 11 ∈ ids by decide) hz).1
  unfold Article169.A79N04.Estimate.gapA at h
  rw [show A79N04.Estimate.topA 11 = (0.09155:ℚ) by rfl] at h
  push_cast at h
  rw [cap,hs,sum_singleton,← he] at hx
  linarith only [hx,h]

/-- Every side in labels 12--15 is unused.  At label 11 the anchor
cut is .09155.  Above that cut, recover the side payment as well. -/
def eligible (N p : ℕ) := (rest N p).filter fun q =>
  0.222 ≤ V04.size N q ∧ V04.size N q < 0.2945 ∧
    (0.22975 ≤ V04.size N q ∨ 0.26955 < cap N p)

def mass (N p : ℕ) := ∑ q ∈ eligible N p, Base57.pay N q

theorem mass_nn (N p : ℕ) : 0 ≤ mass N p :=
  sum_nonneg fun _ _ => BG01.pay_nonneg _ _

private theorem levels (hq : q ∈ eligible N p) :
    Tables.level N q ∈ Ico 11 16 ∧ (Tables.level N q = 11 → 0.26955 < cap N p) := by
  obtain ⟨_,hl,hu,ht⟩ := mem_filter.mp hq
  have h (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 24) :
      j ≤ Tables.level N q ↔ (Tables.edges.getD j 0:ℝ) ≤ V04.size N q :=
    V18.le_level_iff hj hj'
  have h11 := h 11 (by decide) (by decide)
  have h12 := h 12 (by decide) (by decide)
  have h16 := h 16 (by decide) (by decide)
  norm_num [Tables.edges,List.getD] at h11 h12 h16
  refine ⟨mem_Ico.mpr ⟨h11.mpr (by linarith only [hl]),lt_of_not_ge fun hc => ?_⟩,fun he => ?_⟩
  · linarith only [h16.mp hc,hu]
  refine ht.resolve_left fun hs => ?_
  have hk := h12.mpr (by linarith only [hs])
  omega

private theorem fiber (hp : p ∈ single N) (hi : i ∈ Ico 11 16) :
    (∑ q ∈ eligible N p with Tables.level N q = i, Base57.pay N q) ≤ rowPay N p i := by
  obtain ⟨hpool,hr⟩ := mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1
  rw [rowPay,← J12a.band_hits (mem_Ico.mp hi).2 hpool hr]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => BG01.pay_nonneg _ _)
  intro q hq
  obtain ⟨ht,hj⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp ht).1).1,hj⟩

theorem mass_le (hn : threshold ≤ N) (hp : p ∈ single N) :
    mass N p ≤ reserveAt N p := by
  let f := fun i => ∑ q ∈ eligible N p with Tables.level N q = i, Base57.pay N q
  have hf : mass N p = f 11 + ∑ i ∈ Ico 12 16, f i := by
    have hm : ∀ q ∈ eligible N p, Tables.level N q ∈ Ico 11 16 := fun _ h => (levels h).1
    rw [mass,← sum_fiberwise_of_maps_to hm]
    rw [show Ico 11 16 = insert 11 (Ico 12 16) by decide,sum_insert (by decide)]
  have hc : countAt N p 0 = 1 := (mem_filter.mp hp).2
  have h11 : f 11 ≤ ∑ i ∈ ids, rowPay N p i * unused (hitsA N i p) := by
    have h := single_le_sum (s:=ids) (f:=fun i => rowPay N p i * unused (hitsA N i p))
      (fun i _ => mul_nonneg (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)
        (by unfold A79N04.Estimate.unused; split <;> positivity)) (show 11 ∈ ids by decide)
    by_cases hx : 0.26955 < cap N p
    · rw [no_hit hn hp hx,unused,ite_eq_left rfl,mul_one] at h
      exact (fiber hp (by decide : 11 ∈ Ico 11 16)).trans h
    have hf0 : f 11 = 0 := by
      refine sum_eq_zero fun q hq => ?_
      exact (hx ((levels (mem_filter.mp hq).1).2 (mem_filter.mp hq).2)).elim
    rw [hf0]
    refine le_trans ?_ h
    exact mul_nonneg (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)
      (by unfold A79N04.Estimate.unused; split <;> positivity)
  rw [hf,reserveAt,ite_eq_right (by omega : countAt N p 0 ≠ 0)]
  refine le_trans (add_le_add h11 (sum_le_sum fun i hi => fiber hp ?_)) (le_add_of_nonneg_right (by positivity))
  exact mem_Ico.mpr ⟨by have := (mem_Ico.mp hi).1; omega,(mem_Ico.mp hi).2⟩

#print axioms mass_le

/-- This sum is taken over *all* sides past the .222 cut, including
those on which the anchor refund has already been spent. -/
def largePay (N p : ℕ) := ∑ q ∈ rest N p \ A81N14.small N p, Base57.pay N q

theorem mass_large (N p : ℕ) : mass N p ≤ largePay N p := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => BG01.pay_nonneg _ _)
  intro q hq
  obtain ⟨hs,hl,_⟩ := mem_filter.mp hq
  exact mem_sdiff.mpr ⟨hs,fun hc => hl.not_gt (mem_filter.mp hc).2⟩

private theorem toll_split (N p : ℕ) : row N p =
    1 - ((∑ q ∈ A81N14.small N p, toll N p q) + largePay N p / cap N p) := by
  have h : (∑ q ∈ rest N p \ A81N14.small N p, toll N p q) = largePay N p / cap N p := by
    rw [largePay,sum_div]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨ht,hu⟩ := mem_sdiff.mp hq
    have hx : ¬ V04.size N q < 0.222 := fun hs => hu (mem_filter.mpr ⟨ht,hs⟩)
    rw [toll,ite_eq_right (by linarith only [hx] : ¬ V04.size N q < 0.1953125),ite_eq_right hx]
  rw [row,← sum_sdiff (show A81N14.small N p ⊆ rest N p from filter_subset _ _),h,add_comm]

/-- The positive part on the edge has the smaller of two caps. -/
def ceiling (N p : ℕ) :=
  min (589/6000) (cap N p - ∑ q ∈ A81N14.small N p, Base57.pay N q)

theorem edge_exact (hp : p ∈ edge N) :
    row N p * cap N p + largePay N p = ceiling N p := by
  obtain ⟨_,h1,hu⟩ := mem_filter.mp hp
  obtain ⟨q,hq⟩ := card_eq_one.mp h1
  have hx := hu q (by simp [hq])
  have hc := Article169.A81N14.cap_pos N p
  rw [toll_split,ceiling,hq,sum_singleton,sum_singleton,toll,ite_eq_left hx,
    sub_mul,one_mul,add_mul,div_mul_cancel₀ _ hc.ne',max_mul_of_nonneg _ _ hc.le,
    div_mul_cancel₀ _ hc.ne',sub_mul,one_mul,div_mul_cancel₀ _ hc.ne']
  rcases le_total (Base57.pay N q) (cap N p - 589/6000) with h|h
  · rw [max_eq_right h,min_eq_left (by linarith only [h])]
    ring
  rw [max_eq_left h,min_eq_right (by linarith only [h])]
  ring

theorem rough_exact (hp : p ∈ rough N) :
    row N p * cap N p + largePay N p = cap N p := by
  rw [toll_split,card_eq_zero.mp (mem_filter.mp hp).2,sum_empty,zero_add,sub_mul,
    one_mul,div_mul_cancel₀ _ (Article169.A81N14.cap_pos N p).ne']
  ring

def paidMass (N p : ℕ) := largePay N p + cap N p * voucher N p

private theorem mass_bound (hn : threshold ≤ N) (hp : p ∈ single N) :
    mass N p + cap N p * ((500/89) * mass N p) ≤ paidMass N p :=
  add_le_add (mass_large N p) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mass_le hn hp) (by norm_num)) (Article169.A81N14.cap_pos N p).le)

/-- A whole edge row can be deleted with one eligible companion.
The endpoint is rounded down from .2550589241794422486. -/
theorem edge_paid (hn : threshold ≤ N) (hp : p ∈ edge N)
    (hq : q ∈ eligible N p) (hu : V04.size N q ≤ 0.25505892417944224) :
    ceiling N p ≤ paidMass N p := by
  have hs := (mem_filter.mp (mem_filter.mp hp).1).1
  have h : Base57.pay N q ≤ mass N p :=
    single_le_sum (f:=Base57.pay N) (fun _ _ => BG01.pay_nonneg _ _) hq
  have hx : 0.2945 - V04.size N q ≤ Base57.pay N q := le_max_right _ _
  refine (min_le_left _ _).trans (le_trans ?_ (mass_bound hn hs))
  linarith only [h,hx,hu,mul_le_mul_of_nonneg_right (cap_range hs).1 (mass_nn N p)]

/-- The corresponding rough-row test uses the exact threshold .283*.178/.461. -/
theorem rough_paid (hn : threshold ≤ N) (hp : p ∈ rough N)
    (hm : 0.109271149674621 ≤ mass N p) : cap N p ≤ paidMass N p := by
  have hs := (mem_filter.mp (mem_filter.mp hp).1).1
  refine le_trans ?_ (mass_bound hn hs)
  linarith only [hm,(cap_range hs).2,
    mul_le_mul_of_nonneg_left hm (Article169.A81N14.cap_pos N p).le]

theorem rough_pair (hn : threshold ≤ N) (hp : p ∈ rough N)
    (hq : q ∈ eligible N p) (hr : r ∈ eligible N p) (hne : q ≠ r)
    (hu : V04.size N q + V04.size N r ≤ 0.479728850325379) : cap N p ≤ paidMass N p := by
  have hs : ({q,r} : Finset ℕ) ⊆ eligible N p := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · exact h.symm ▸ hq
    exact (mem_singleton.mp h).symm ▸ hr
  have h := sum_le_sum_of_subset_of_nonneg (f:=Base57.pay N) hs (fun x _ _ => BG01.pay_nonneg N x)
  rw [sum_pair hne] at h
  have hq' : 0.2945 - V04.size N q ≤ Base57.pay N q := le_max_right _ _
  have hr' : 0.2945 - V04.size N r ≤ Base57.pay N r := le_max_right _ _
  apply rough_paid hn hp
  unfold mass
  linarith only [h,hu,hq',hr']
#print axioms edge_paid
#print axioms rough_pair

def openEdge (N : ℕ) := (edge N).filter fun p => paidMass N p < ceiling N p
def openRough (N : ℕ) := (rough N).filter fun p => paidMass N p < cap N p

theorem edge_exclusion (hn : threshold ≤ N) (hp : p ∈ openEdge N)
    (hq : q ∈ rest N p) (hl : 0.222 ≤ V04.size N q) :
    0.25505892417944224 < V04.size N q ∨
      (V04.size N q < 0.22975 ∧ cap N p ≤ 0.26955) := by
  by_cases hu : 0.25505892417944224 < V04.size N q
  · exact Or.inl hu
  obtain ⟨he,hx⟩ := mem_filter.mp hp
  have h : ¬ (0.22975 ≤ V04.size N q ∨ 0.26955 < cap N p) :=
    fun h => hx.not_ge (edge_paid hn he (mem_filter.mpr
      ⟨hq,hl,by linarith only [hu],h⟩) (le_of_not_gt hu))
  exact Or.inr ⟨lt_of_not_ge (fun a => h (.inl a)),le_of_not_gt (fun a => h (.inr a))⟩

theorem rough_exclusion (hn : threshold ≤ N) (hp : p ∈ openRough N) :
    mass N p < 0.109271149674621 ∧
    ∀ q ∈ eligible N p, ∀ r ∈ eligible N p, q ≠ r →
      0.479728850325379 < V04.size N q + V04.size N r := by
  obtain ⟨ht,hx⟩ := mem_filter.mp hp
  exact ⟨lt_of_not_ge fun h => hx.not_ge (rough_paid hn ht h),
    fun _ hq _ hr hne => lt_of_not_ge fun h => hx.not_ge (rough_pair hn ht hq hr hne h)⟩

def due (N : ℕ) :=
  (∑ p ∈ openRough N, (cap N p - paidMass N p) / cap N p) +
   ∑ p ∈ openEdge N, (ceiling N p - paidMass N p) / cap N p

def cash (N : ℕ) := ∑ p ∈ rough N ∪ edge N, min (max 0 (row N p)) (voucher N p)

theorem cash_le (N : ℕ) : cash N ≤ singlePay N := by
  have hs : rough N ∪ edge N ⊆ single N :=
    union_subset (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)
      (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)
  have h : singlePay N = ∑ p ∈ single N, voucher N p := by
    rw [singlePay,mul_sum]; rfl
  rw [h]
  exact le_trans (sum_le_sum fun _ _ => min_le_right _ _)
    (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => voucher_nn N p))

private theorem trim (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ S, row N p * cap N p + largePay N p = f p) :
    (∑ p ∈ S with paidMass N p < f p, (f p - paidMass N p)/cap N p) +
    (∑ p ∈ S, min (max 0 (row N p)) (voucher N p)) =
    ∑ p ∈ S, max 0 (row N p) := by
  rw [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hc := Article169.A81N14.cap_pos N p
  have hv := voucher_nn N p
  have eq : (f p - paidMass N p)/cap N p = row N p - voucher N p := by
    rw [div_eq_iff hc.ne',paidMass,← hf p hp]
    ring
  rw [eq]
  split
  · rename_i h
    have h' : voucher N p < row N p := sub_pos.mp
      (eq ▸ div_pos (sub_pos.mpr h) hc : 0 < row N p - voucher N p)
    rw [max_eq_right (hv.trans h'.le),min_eq_right h'.le,sub_add_cancel]
  rename_i h
  have h' : row N p ≤ voucher N p := sub_nonpos.mp (eq ▸
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) hc.le)
  rw [zero_add,min_eq_left (max_le hv h')]

theorem exact_debit (N : ℕ) : due N + cash N = A81N14.residual N := by
  have hd : Disjoint (rough N) (edge N) := disjoint_left.mpr fun _ hp hq =>
    Nat.zero_ne_one ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2.1)
  rw [cash,sum_union hd,due,openEdge,openRough,A81N14.residual,add_add_add_comm]
  exact congrArg₂ (· + ·) (trim (rough N) (cap N) fun _ hp => rough_exact hp)
    (trim (edge N) (ceiling N) fun _ hp => edge_exact hp)

theorem signed (N : ℕ) :
    A81N14.signed N + A81N14.returned N = due N + cash N :=
  (A81N14.signed_eq N).trans (exact_debit N).symm

#print axioms edge_exclusion
#print axioms rough_exclusion
#print axioms exact_debit
end Tail

/-- The direct positive bill. The zero-anchor charge stays separate
from the rebate, so the latter can be spent exactly once. -/
def bill (N : ℕ) := due N + (500/89)*Balance78.charge N - 2*A78N17.plus00 N - A80N19.offGain80 N
def balance (N : ℕ) := Rank83.net N - cash N + (500/89)*Balance78.rebate N

theorem settlement (N : ℕ) :
    bill N - balance N = B81N14.remaining N - Rank83.net N := by
  unfold bill balance B81N14.remaining A79N08.higher
  linarith only [exact_debit N]

def keep (N : ℕ) := balance N - takeFee N - errors N

theorem keep_ge (hn : threshold ≤ N) (he : Even N) :
    singlePay N - cash N + (500/89)*A79N18.untouched N ≤ keep N := by
  unfold keep balance errors
  linarith only [reserved hn he,fee_le hn,A81N18.Reserve.third_nn N,A81N18.Reserve.spare_nn N]

theorem initial (hn : threshold ≤ N) (he : Even N) :
    0.20056873776891981996 * H N + 6.189014563191332845 * (H N / Real.log N) -
    3.00000000000004 * totalErr N - bill N + keep N < (D b170 N:ℝ) := by
  unfold keep
  linarith only [Rank83.joint hn he,settlement N,fee_floor hn he]
#print axioms initial

section Joint
open private Article169.A76N15.localCount Article169.A76N15.extra_eq Article169.A76N15.scale
  Article169.A76N15.scale_pos from A76N15
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.B76N15.lc_le from B76N15
open private Article169.A76N16.pair11 from A76N16
open private Article169.A81N18.Reserve.narrow_lower from A81N18
open private Article169.B76N16.sides Article169.B76N16.bounds Article169.B76N16.js from B76N16
open private Article169.B81N14.excess_row from B81N14
open B81N14 (demand anchor deposit rows third fourth side)
local notation "lc" => Article169.A76N15.localCount
local notation "ss" => Article169.B76N16.sides
local notation "smallX" => Article169.A76N15.scale

/-- Use the same row to price 3.6 copies of the 011 moment, net of
the other anchors. Only its uncovered part is drawn from the 11 rebate. -/
def ask (N p : ℕ) : ℝ := 0.1467 * (3.6 * (lc N p:ℝ) -
  ((countAt N p 0:ℝ) - 1) * (lc N p:ℝ))

def localPay (N p : ℕ) := if countAt N p 0 = 1 then
    0.106 * ((countAt N p 1).choose 2:ℝ)
  else R66A11.slack N p + deposit N p + anchor N p -
    demand true (start N p).card (ss N p).card

def needed (N : ℕ) := ∑ p ∈ Base57.clean N, max 0 (ask N p - localPay N p)

private theorem price11 (N p : ℕ) :
    (500/89) * (0.0845 * ((countAt N p 1).choose 2:ℝ)) ≤
    (500/89) * Balance78.fee N p := by
  unfold Balance78.fee Balance78.units
  push_cast
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (countAt N p 1))
      (Nat.cast_nonneg (countAt N p 2)),Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 2),
      Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]

private theorem local_cap (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    max 0 (ask N p - localPay N p) ≤ (500/89) *
      (if countAt N p 0 ≠ 0 then Balance78.fee N p else 0) := by
  refine max_le (mul_nonneg (by norm_num) (ite_nonneg (by unfold Balance78.fee; positivity) le_rfl)) ?_
  have hv := (mem_inter.mp hp).1
  have h := Article169.B76N15.lc_le hn p
  rw [Article169.A76N16.pair11] at h
  change _ ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) at h
  have hc := price11 N p
  have he : (start N p).card = countAt N p 0 := rfl
  have hs : countAt N p 1 ≤ (ss N p).card := by
    rw [Article169.B76N16.js hv,Article169.BQ16.side_eq hv]
    omega
  by_cases h1 : countAt N p 0 = 1
  · rw [localPay,ite_eq_left h1,ite_eq_left (by omega : countAt N p 0 ≠ 0),ask,h1]
    rw [h1] at h
    push_cast at h ⊢
    linarith only [h,hc,Nat.cast_nonneg (α:=ℝ) ((countAt N p 1).choose 2)]
  have hm : p ∈ rows N := mem_sdiff.mpr ⟨hp,fun hx => h1 (mem_filter.mp hx).2⟩
  rw [localPay,ite_eq_right h1]
  have hh := Article169.B81N14.excess_row true hn hm
  by_cases hz : countAt N p 0 = 0
  · rw [ite_eq_right (by simp [hz] : ¬ countAt N p 0 ≠ 0),ask,hz]
    rw [hz] at h
    push_cast at h ⊢
    linarith only [h,hh]
  rw [ite_eq_left hz]
  by_cases hk : countAt N p 0 ≤ 4
  · have hb := (Article169.B76N16.bounds hn hv).1
    have hv7 : countAt N p 1 ≤ 7 := by omega
    have hv' : (countAt N p 1).choose 2 ≤ 3 * (ss N p).card := by
      refine le_trans ?_ (Nat.mul_le_mul_left 3 hs)
      interval_cases (countAt N p 1) <;> decide
    have hy := (Nat.cast_le (α:=ℝ)).mpr hv'
    push_cast at hy
    have hr := B81N14.revenue hm
    have hk' : countAt N p 0 = 2 ∨ countAt N p 0 = 3 ∨ countAt N p 0 = 4 := by omega
    unfold anchor
    rcases hk' with hk'|hk'|hk' <;>
      norm_num [he,hk',demand,third,B81N14.side,fourth,Nat.choose,ask] at hr ⊢ <;>
      rw [hk'] at h <;> push_cast at h <;>
      linarith only [h,hy,hr,hc,Nat.cast_nonneg (α:=ℝ) (ss N p).card,
        Nat.cast_nonneg (α:=ℝ) ((countAt N p 1).choose 2)]
  have h5 : (5:ℝ) ≤ countAt N p 0 := by exact_mod_cast (show 5 ≤ countAt N p 0 by omega)
  unfold ask
  linarith only [hh,mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α:=ℝ) (lc N p)),
    Nat.cast_nonneg (α:=ℝ) (lc N p),hc,Nat.cast_nonneg (α:=ℝ) ((countAt N p 1).choose 2)]

theorem needed_le (hn : threshold ≤ N) :
    needed N + (500/89)*A79N18.untouched N ≤ (500/89)*Balance78.rebate N := by
  rw [A79N18.split,mul_add]
  refine add_le_add (le_trans (sum_le_sum fun p hp => local_cap hn hp) ?_) le_rfl
  rw [A79N18.collected,A78N18.anchored,sum_filter,mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (show Base57.clean N ⊆ V20.survivors N from inter_subset_left)
    (fun _ _ _ => mul_nonneg (by norm_num) (ite_nonneg (by unfold Balance78.fee; positivity) le_rfl))

#print axioms needed_le

private theorem total_pay (N : ℕ) :
    (∑ p ∈ Base57.clean N, localPay N p) =
    B81N14.excess true N + 0.106 * Next75A15.singlePairs N := by
  rw [← sum_sdiff (show single N ⊆ Base57.clean N from filter_subset _ _),
    B81N14.excess,Next75A15.singlePairs,mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro p hp
    have h : countAt N p 0 ≠ 1 := fun h => (mem_sdiff.mp hp).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
    rw [localPay,ite_eq_right h]
  intro p hp
  rw [localPay,ite_eq_left (show countAt N p 0 = 1 from (mem_filter.mp hp).2)]

private theorem other (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    ask N p ≤ 605 := by
  have h := Article169.B76N15.lc_le hn p
  rw [Article169.A76N16.pair11] at h
  have hb := Clip76.cap hp
  have hc : (lc N p:ℝ) ≤ 605 := by
    refine h.trans ?_
    exact_mod_cast (show (start N p).card * (countAt N p 1).choose 2 ≤ 605 from
      Nat.mul_le_mul (show countAt N p 0 ≤ 11 by omega)
        (Nat.choose_le_choose 2 (show countAt N p 1 ≤ 11 by omega)))
  unfold ask
  linarith only [hc,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (countAt N p 0))
    (Nat.cast_nonneg (α:=ℝ) (lc N p))]

private theorem cover (hn : threshold ≤ N) :
    0.1467 * (3.6 * A76N15.raw N - A76N15.extra N (J12a.band N 0)) ≤
    B81N14.excess true N + 0.106 * Next75A15.singlePairs N + needed N +
    1210 * (H N / 10^150) := by
  have eq : 0.1467 * (3.6 * A76N15.raw N - A76N15.extra N (J12a.band N 0)) =
      ∑ p ∈ V20.survivors N, ask N p := by
    have ha : A76N15.raw N = ∑ p ∈ V20.survivors N, (lc N p:ℝ) := by
      simp only [A76N15.raw,A76N15.actual,← Prime55.count_eq,S14.count,Article169.A76N15.localCount,← sum_boole]
      rw [sum_comm]
    rw [ha,Article169.A76N15.extra_eq hn (A76N15.low_sub hn) (Subset.refl _),mul_sum,← sum_sub_distrib,mul_sum]
    rfl
  have h1 : (∑ p ∈ Base57.clean N, ask N p) ≤ (∑ p ∈ Base57.clean N, localPay N p) + needed N := by
    rw [needed,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    linarith only [le_max_right 0 (ask N p - localPay N p)]
  have h2 : (∑ p ∈ V20.survivors N \ Base57.clean N, ask N p) ≤
      ∑ _p ∈ V20.survivors N \ Base57.clean N, (605:ℝ) :=
    sum_le_sum fun p hp => other hn (mem_sdiff.mp hp).1
  rw [sum_sdiff_eq_sub (show Base57.clean N ⊆ V20.survivors N from inter_subset_left),
    sum_const,nsmul_eq_mul] at h2
  linarith only [h1,h2,eq,BN09.exceptional_card hn,total_pay N]

theorem joint_price (hn : threshold ≤ N) (he : Even N) :
    0.0000023260429317324964 * H N ≤
      0.106 * Next75A15.singlePairs N + B81N14.excess true N + needed N +
      0.52812 * A81N18.Reserve.third N + 0.293400000000003 * A81N18.Reserve.spare N := by
  have hm := A76N15.mass_lower hn
  have hs := mul_le_mul (BG08.base_lower hn he) hm (by norm_num)
    (Article169.A76N15.scale_pos hn he)
  change 12.9023388 * H N * 0.0000016823 ≤ smallX N * A76N15.mass3 N at hs
  have ha : Z10.mass (J12a.band N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hk : 0 ≤ 3.32 * smallX N * A76N15.mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (Article169.A76N15.scale_pos hn he))
      (by linarith only [hm])
  linarith only [hs,Article169.A81N18.Reserve.narrow_lower hn he,
    A81N18.Reserve.extra_upper hn he (Subset.refl (J12a.band N 0)),
    mul_le_mul_of_nonneg_left ha hk,P13.hpos (above hn),cover hn,A81N18.Reserve.spare_nn N]

#print axioms joint_price

/-- This alternative uses no part of Balance78.rebate. Four-anchor
rows can fund some of the 011 incidences, as they have at most six
side divisors. The subtracted extra-anchor rate is reduced to .03035. -/
private def directAsk (N p : ℕ) :=
    0.106 * (lc N p:ℝ) - 0.03035 * ((countAt N p 0:ℝ)-1) * (lc N p:ℝ)

private theorem direct_local (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    directAsk N p ≤ localPay N p := by
  have hv := (mem_inter.mp hp).1
  have h := Article169.B76N15.lc_le hn p
  rw [Article169.A76N16.pair11] at h
  change _ ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) at h
  have he : (start N p).card = countAt N p 0 := rfl
  have hs : countAt N p 1 ≤ (ss N p).card := by
    rw [Article169.B76N16.js hv,Article169.BQ16.side_eq hv]
    omega
  by_cases h1 : countAt N p 0 = 1
  · rw [localPay,ite_eq_left h1,directAsk,h1]
    rw [h1] at h
    push_cast at h ⊢
    linarith only [h]
  have hm : p ∈ rows N := mem_sdiff.mpr ⟨hp,fun hx => h1 (mem_filter.mp hx).2⟩
  rw [localPay,ite_eq_right h1]
  have hh := Article169.B81N14.excess_row true hn hm
  by_cases hz : countAt N p 0 = 0
  · rw [directAsk,hz]
    rw [hz] at h
    push_cast at h ⊢
    linarith only [h,hh]
  by_cases hk : countAt N p 0 ≤ 4
  · have hb := (Article169.B76N16.bounds hn hv).1
    have hv7 : countAt N p 1 ≤ 7 := by omega
    have hv' : 2 * (countAt N p 1).choose 2 ≤
        (if countAt N p 0 = 4 then 5 else 6) * (ss N p).card := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ hs)
      split
      · have hv6 : countAt N p 1 ≤ 6 := by omega
        interval_cases (countAt N p 1) <;> decide
      interval_cases (countAt N p 1) <;> decide
    have hy := (Nat.cast_le (α:=ℝ)).mpr hv'
    have hr := B81N14.revenue hm
    have hk' : countAt N p 0 = 2 ∨ countAt N p 0 = 3 ∨ countAt N p 0 = 4 := by omega
    unfold anchor
    rcases hk' with hk'|hk'|hk' <;>
      norm_num [he,hk',demand,third,B81N14.side,fourth,Nat.choose,directAsk] at hr ⊢ <;>
      rw [hk'] at h hy <;> norm_num only [Nat.cast_mul,Nat.cast_ofNat] at h hy <;>
      norm_num at hy <;>
      linarith only [h,hy,hr,Nat.cast_nonneg (α:=ℝ) (ss N p).card]
  have h5 : (5:ℝ) ≤ countAt N p 0 := by exact_mod_cast (show 5 ≤ countAt N p 0 by omega)
  unfold directAsk
  linarith only [hh,mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α:=ℝ) (lc N p)),
    Nat.cast_nonneg (α:=ℝ) (lc N p)]

private theorem direct_cover (hn : threshold ≤ N) :
    0.106 * A76N15.raw N - 0.03035 * A76N15.extra N (J12a.band N 0) ≤
    B81N14.excess true N + 0.106 * Next75A15.singlePairs N + 1210 * (H N / 10^150) := by
  have eq : 0.106 * A76N15.raw N - 0.03035 * A76N15.extra N (J12a.band N 0) =
      ∑ p ∈ V20.survivors N, directAsk N p := by
    have ha : A76N15.raw N = ∑ p ∈ V20.survivors N, (lc N p:ℝ) := by
      simp only [A76N15.raw,A76N15.actual,← Prime55.count_eq,S14.count,Article169.A76N15.localCount,← sum_boole]
      rw [sum_comm]
    rw [ha,Article169.A76N15.extra_eq hn (A76N15.low_sub hn) (Subset.refl _),mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by
      change 0.106 * (lc N p:ℝ) - 0.03035 * (((countAt N p 0:ℝ)-1)*(lc N p:ℝ)) = _
      rw [directAsk,mul_assoc]
  have h1 := sum_le_sum (s:=Base57.clean N) fun _ hp => direct_local hn hp
  have h2 : (∑ p ∈ V20.survivors N \ Base57.clean N, directAsk N p) ≤
      ∑ _p ∈ V20.survivors N \ Base57.clean N, (605:ℝ) := by
    refine sum_le_sum fun p hp => ?_
    have hv := (mem_sdiff.mp hp).1
    have h := Article169.B76N15.lc_le hn p
    rw [Article169.A76N16.pair11] at h
    have hb := Clip76.cap hv
    have hc : (lc N p:ℝ) ≤ 605 := by
      refine h.trans ?_
      exact_mod_cast (show (start N p).card * (countAt N p 1).choose 2 ≤ 605 from
        Nat.mul_le_mul (show countAt N p 0 ≤ 11 by omega)
          (Nat.choose_le_choose 2 (show countAt N p 1 ≤ 11 by omega)))
    unfold directAsk
    linarith only [hc,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (countAt N p 0))
      (Nat.cast_nonneg (α:=ℝ) (lc N p))]
  rw [sum_sdiff_eq_sub (show Base57.clean N ⊆ V20.survivors N from inter_subset_left),
    sum_const,nsmul_eq_mul] at h2
  linarith only [h1,h2,eq,BN09.exceptional_card hn,total_pay N]

theorem direct_price (hn : threshold ≤ N) (he : Even N) :
    0.00000045461706697701 * H N + 0.00000045461706697655 * (H N / Real.log N) ≤
      0.106 * Next75A15.singlePairs N + B81N14.excess true N +
      0.106 * A81N18.Reserve.third N + 0.060700000000001 * A81N18.Reserve.spare N := by
  have hm := A76N15.mass_lower hn
  have hs := mul_le_mul (R71A08.base_tight hn he) hm (by norm_num)
    (Article169.A76N15.scale_pos hn he)
  change 12.9023389317 * (H N + 0.999999999999 * (H N / Real.log N)) * 0.0000016823 ≤
    smallX N * A76N15.mass3 N at hs
  have ha : Z10.mass (J12a.band N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hp := P13.hpos (above hn)
  have hk : 0 ≤ 3.32 * smallX N * A76N15.mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (Article169.A76N15.scale_pos hn he))
      (by linarith only [hm])
  linarith only [hs,Article169.A81N18.Reserve.narrow_lower hn he,
    A81N18.Reserve.extra_upper hn he (Subset.refl (J12a.band N 0)),
    mul_le_mul_of_nonneg_left ha hk,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    direct_cover hn,A81N18.Reserve.spare_nn N]

#print axioms direct_price

end Joint

/-- Reprice the low rows together.  Only the increases over the
third and fourth losses in B81N14.kept are subtracted here. -/
def bank (N : ℕ) := balance N - needed N -
  0.42212 * A81N18.Reserve.third N - 0.222733333333335 * A81N18.Reserve.spare N

theorem bank_ge (hn : threshold ≤ N) (he : Even N) :
    singlePay N - cash N + (500/89) * A79N18.untouched N +
      1.47188 * A81N18.Reserve.third N + 2.706599999999997 * A81N18.Reserve.spare N ≤ bank N := by
  unfold bank balance
  linarith only [reserved hn he,needed_le hn]

theorem bank_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ bank N := by
  linarith only [bank_ge hn he,cash_le N,A79N18.untouched_nn N,
    A81N18.Reserve.third_nn N,A81N18.Reserve.spare_nn N]

open private Article169.B81N14.mixed_price Article169.B81N14.grouped from B81N14
open private Article169.A77N16.exact0 from A77N16

set_option maxHeartbeats 12000000 in
/-- Return to the moment inequalities, replacing the previous 011
estimate in its entirety. The old price is never added to the new one. -/
theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.20056937598286444150 * H N + 6.189014563191332845 * (H N / Real.log N) -
    3.00000000000004 * totalErr N - bill N + bank N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have ha := B81N14.aggregate true hn
  norm_num [B81N14.third,B81N14.fourth,B81N14.side] at ha
  have hg := Article169.B81N14.grouped N
  unfold B81N14.baseErr at hg
  unfold bill bank balance Rank83.net B81N14.kept B81N14.refund B81N14.common B81N20.margin
  linarith only [hp,hh,ha,hg,B81N14.before hn he,B81N20.balance hn he,A79N04.book hn,
    Balance78.separate hn,B81N19.off_diagonal hn he,Article169.B81N14.mixed_price hn he,
    Article169.A77N16.exact0 hn he,A81N18.Reserve.third_joint hn he,
    A81N18.Reserve.fourth_sharp hn he,signed N,joint_price hn he]

/-- The two uses of the anchored rebate are alternative, pointwise in N. -/
def limit (N : ℕ) := 6.189014563191332845 * (H N / Real.log N) +
    max (0.20056529851091981996 * H N + keep N) (0.20056593672486444150 * H N + bank N)

theorem margin (hn : threshold ≤ N) (he : Even N) :
    limit N < bill N + 3.00000000000004 * totalErr N +
      ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  rw [limit,add_max]
  exact max_lt (by linarith only [initial hn he]) (by linarith only [improved hn he])

theorem limit_ge (hn : threshold ≤ N) (he : Even N) :
    0.20056593672486444150 * H N + 6.189014563191332845 * (H N / Real.log N) +
    (singlePay N - cash N) + (500/89)*A79N18.untouched N ≤ limit N := by
  unfold limit
  linarith only [bank_ge hn he,A81N18.Reserve.third_nn N,A81N18.Reserve.spare_nn N,
    le_max_right (0.20056529851091981996 * H N + keep N)
      (0.20056593672486444150 * H N + bank N)]

#print axioms bank_ge
#print axioms improved
#print axioms margin
#print axioms limit_ge

set_option maxHeartbeats 12000000 in
/-- A strict gain with the entire original rank credit still present. -/
theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.200567504556999686 * H N + 6.189015017808399821 * (H N / Real.log N) -
    3.00000000000004 * totalErr N - B81N14.remaining N + Rank83.net N +
    0.009966666666667 * A81N18.Reserve.spare N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have ha := B81N14.aggregate true hn
  norm_num [B81N14.third,B81N14.fourth,B81N14.side] at ha
  have hg := Article169.B81N14.grouped N
  unfold B81N14.baseErr at hg
  unfold Rank83.net B81N14.remaining B81N14.kept B81N14.refund B81N14.common A79N08.higher B81N20.margin
  linarith only [hp,hh,ha,hg,B81N14.before hn he,B81N20.balance hn he,A79N04.book hn,
    Balance78.separate hn,B81N19.off_diagonal hn he,Article169.B81N14.mixed_price hn he,
    Article169.A77N16.exact0 hn he,A81N18.Reserve.third_joint hn he,
    A81N18.Reserve.fourth_sharp hn he,A81N14.signed_eq N,direct_price hn he]

theorem rank_margin (hn : threshold ≤ N) (he : Even N) :
    Close83.rankLimit N + 0.000000067399220731 * H N +
    0.000000454617066976 * (H N / Real.log N) + 0.009966666666667 * A81N18.Reserve.spare N <
    B81N14.remaining N + 3.00000000000004 * totalErr N +
      ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  unfold Close83.rankLimit
  linarith only [direct hn he]

#print axioms direct
#print axioms rank_margin
end Article169.A85N14
