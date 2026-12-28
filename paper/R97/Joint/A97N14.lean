import Narrow96
import A96N14

/-! Higher multiplicities in a truncated prime rectangle. The upper-sieve
refund for fourth-order rows is kept at the smaller reciprocal price.
Opposite orientations of the lower sieve may be used on disjoint bands. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A97N14
open Finset Real
open Square94 (part simple rest)
open A96N18 (space many fleet risk)
open B95N20 (scale scale_pos)
variable {N : ℕ} {t : ℝ}

section Fourth
open Transfer95 (delta rate coeff sumRow f cells row)
open Switch95 (ready rowset)
open A96N04 (room gap missing excess unused cap)

/-- Keep both signs of the row error as in A96N04.weighted_rows,
using the unrounded product from Transfer95.row. -/
theorem weighted_rows (hn : threshold ≤ N) (he : Even N) :
    (∑ s ∈ rowset N 3, f N s * sumRow N s) + gap N + rate N * room N ≤
      8.00000000000000001600000000000000009 * H N * (∑ s ∈ rowset N 3, 1/(s:ℝ)) + Transfer95.E N := by
  have h : (∑ s ∈ rowset N 3, max (delta N s) 0) ≤ Transfer95.E N := by
    let g (s : ℕ) : ℝ := if 0 ≤ delta N s then 1 else 0
    refine le_trans ?_ (Transfer95.weighted_error hn he (ready hn (by decide : 1 ≤ 3)) g
      (fun s _ => by unfold g; split <;> norm_num))
    refine sum_le_sum fun s _ => ?_
    unfold g
    split
    · rename_i h
      rw [max_eq_left h,one_mul]
    · rename_i h
      rw [max_eq_right (le_of_not_ge h),zero_mul]
  have hb : rate N * (1.00000000000000000000000000000000001 * ((N:ℝ)/log N)) ≤
      8.00000000000000001600000000000000009 * H N := by
    unfold rate coeff
    rw [show 8.000000000000000016 * (CN N / log N) *
        (1.00000000000000000000000000000000001 * ((N:ℝ)/log N)) =
        (8.000000000000000016 * 1.00000000000000000000000000000000001) * H N by unfold H; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le
  have hw : 0 ≤ ∑ s ∈ rowset N 3, 1/(s:ℝ) := sum_nonneg fun _ _ ↦ by positivity
  have eq : (∑ s ∈ rowset N 3, f N s * delta N s) =
      (∑ s ∈ rowset N 3, f N s * sumRow N s) - rate N * ∑ s ∈ rowset N 3, f N s * cells N s := by
    simp only [delta,mul_sub,mul_left_comm (f N _) (rate N),sum_sub_distrib,← mul_sum]
  rw [gap,room,sum_sub_distrib,sum_sub_distrib,eq,← mul_sum]
  linarith only [h,mul_le_mul_of_nonneg_right hb hw]

def missingPrice (N : ℕ) :=
  8.00000000000000001600000000000000009 * H N * (∑ s ∈ missing N, (s:ℝ)⁻¹)
def fourthPay (N : ℕ) :=
  excess N + (unused N + gap N + rate N * room N + missingPrice N)
def fourthCost : ℝ := 0.59811023696590993488452691434

theorem cofactor (hn : threshold ≤ N) :
    (∑ s ∈ rowset N 3, 1/(s:ℝ)) + (∑ s ∈ missing N, (s:ℝ)⁻¹) ≤
      0.07476377962073874171103830505090 := by
  simp only [one_div]
  rw [add_comm,missing,sum_sdiff (Cases95.sub hn)]
  exact A96N05.reciprocal_three hn

theorem priced (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) + fourthPay N < fourthCost * H N := by
  have h := weighted_rows hn he
  rw [← A96N04.invoice hn] at h
  unfold Transfer95.E at h
  have hp := P13.hpos (above hn)
  have h' := mul_le_mul_of_nonneg_left (cofactor hn) hp.le
  unfold fourthPay missingPrice fourthCost
  linarith only [h,h',hp]

theorem pay_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ fourthPay N := by
  have hp := P13.hpos (above hn)
  have hs : 0 ≤ ∑ s ∈ missing N, (s:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
  have he' : 0 ≤ excess N :=
    le_trans (div_nonneg (by positivity) (scale_pos hn).le) (A96N04.excess_floor hn he)
  unfold fourthPay missingPrice
  exact add_nonneg he' (add_nonneg (add_nonneg (add_nonneg (A96N04.unused_nn hn)
    (A96N04.gap_nn hn)) (A96N04.room_nn hn)) (by positivity))

theorem old_pay (hn : threshold ≤ N) :
    A96N04.credit N ≤ fourthPay N + 7.5e-20 * H N := by
  have h := mul_le_mul_of_nonneg_left (cofactor hn) (P13.hpos (above hn)).le
  have hr : 0 ≤ ∑ s ∈ rowset N 3, 1/(s:ℝ) := sum_nonneg fun _ _ ↦ by positivity
  unfold A96N04.credit A96N04.residual fourthPay missingPrice
  linarith only [h,mul_nonneg (P13.hpos (above hn)).le hr,P13.hpos (above hn)]

/-- The old tangent can also be carried across the change of cap. -/
theorem scale_big (hn : threshold ≤ N) (he : Even N) :
    6 * cap N ≤ scale N := by
  have hs : simple N ⊆ range N := fun m hm ↦
    mem_range.mpr (Distinct94.shape hn (mem_filter.mp hm).1).1
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)
  rw [card_range] at h
  have hl : (N:ℝ) ≤ scale N := by
    unfold scale
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [Grid80.tall hn])
  unfold cap
  linarith only [hl,h,B95N11.count_plain hn he,P13.hpos (above hn)]

theorem old_tangent (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) + (A96N04.guaranteed N - 2.38e-12 * H N) <
      fourthCost * H N := by
  have hs := scale_pos hn
  have hc := A96N04.cap_pos hn
  have hp := P13.hpos (above hn)
  have hu : 3*((part N 4).card:ℝ)^2 / scale N <
      (fourthCost + 7.5e-20) * H N - (part N 4).card - A96N04.residual N := by
    linarith only [priced hn he,old_pay hn,A96N04.credit_lower hn he]
  rw [div_lt_iff₀ hs] at hu
  rw [A96N04.guaranteed,← add_sub_assoc,sub_lt_iff_lt_add,← lt_sub_iff_add_lt',
    div_lt_iff₀ (by positivity)]
  have hd := mul_le_mul_of_nonneg_right (scale_big hn he) hp.le
  have hq := sq_nonneg (((part N 4).card:ℝ)-cap N)
  have h₁ := mul_pos hs hp
  unfold fourthCost A96N04.cap at *
  linarith only [hu,hd,hq,h₁]

def fourthReturn (N : ℕ) := max (fourthPay N) (A96N04.guaranteed N - 2.38e-12 * H N)

theorem fourth (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) + fourthReturn N < fourthCost * H N := by
  rw [fourthReturn,add_max,max_lt_iff]
  exact ⟨priced hn he,old_tangent hn he⟩

theorem return_ge (hn : threshold ≤ N) (he : Even N) :
    Risk96.fourReturn N ≤ fourthReturn N := by
  unfold Risk96.fourReturn A96N04.best fourthReturn
  rw [← max_sub_sub_right]
  refine max_le ((pay_nn hn he).trans (le_max_left _ _)) (max_le_max ?_ ?_)
  · linarith only [old_pay hn,P13.hpos (above hn)]
  linarith only [P13.hpos (above hn)]
end Fourth

def absent (N : ℕ) := A95N05.pool N 4 (Cases95.width 4) \ Switch95.rowset N 4
def fifthReturn (N : ℕ) := 8.000000000000000017 * H N * ∑ s ∈ absent N, (s:ℝ)⁻¹

theorem fifth_nn (hn : threshold ≤ N) : 0 ≤ fifthReturn N :=
  mul_nonneg (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)
    (sum_nonneg fun _ _ ↦ by positivity)

theorem fifth (hn : threshold ≤ N) (he : Even N) :
    ((part N 5).card:ℝ) + fifthReturn N < 0.006995821996689032477191431948 * H N := by
  have h : (∑ s ∈ Switch95.rowset N 4, 1/(s:ℝ)) + (∑ s ∈ absent N, (s:ℝ)⁻¹) ≤
      0.00087447774958612905779066377560 := by
    simp only [one_div]
    rw [add_comm,absent,sum_sdiff (Cases95.sub hn)]
    exact A96N05.reciprocal hn
  have hu := (Cases95.total hn 4).trans (add_le_add (Switch95.bound hn he
    (k:=4) (by decide)) le_rfl)
  have hp := P13.hpos (above hn)
  unfold Transfer95.E at hu
  unfold fifthReturn
  linarith only [hu,mul_le_mul_of_nonneg_left h hp.le,hp,A96N05.five hn he]

def cost : ℝ := 6.074561571008271183919040567289
def reserve (N : ℕ) := A96N10.gain N + fourthReturn N + fifthReturn N
def increment (N : ℕ) := fourthReturn N - Risk96.fourReturn N + fifthReturn N

theorem increment_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ increment N :=
  add_nonneg (sub_nonneg.mpr (return_ge hn he)) (fifth_nn hn)

theorem reserve_eq (N : ℕ) :
    reserve N = B95N20.credit N + Risk96.premium N + increment N := by
  unfold reserve Risk96.premium increment
  ring

theorem high (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) - (part N 2).card + reserve N < cost * H N := by
  have h := fourth hn he
  unfold fourthCost at h
  unfold cost reserve
  linarith only [Pair95.split hn,A96N10.upper hn he,h,fifth hn he,High95.six hn he,P13.hpos (above hn)]

theorem high_strict (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) - (part N 2).card + B95N20.credit N + Risk96.premium N +
      increment N + 7.476377962e-20 * H N < 6.074561571008271183993804346909 * H N := by
  have h := high hn he
  rw [reserve_eq] at h
  unfold cost at h
  linarith only [h]

/-- Exactly the higher-row overlap is already present in the old fleet
refund. It cannot be added to that refund again. -/
theorem outside_eq (hn : threshold ≤ N) (hb : t ≤ 0.41175) :
    many N \ space N t = B95N14.overlap N t := by
  ext m
  constructor
  · intro hm
    obtain ⟨hm,ho⟩ := mem_sdiff.mp hm
    obtain ⟨hr,h2⟩ := mem_sdiff.mp hm
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr,?_⟩,h2⟩
    by_contra h
    have hlow : m ∈ A96N14.lowRest N t := mem_filter.mpr ⟨hr,h⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (A96N14.low_cover hn hb hlow)
    obtain ⟨hx,hsc⟩ := mem_filter.mp hx
    exact ho (mem_image_of_mem _ (mem_filter.mpr ⟨hx,Or.inl hsc⟩))
  intro hm
  refine mem_sdiff.mpr ⟨A96N14.overlap_sub N t hm,?_⟩
  have hh := (mem_filter.mp (mem_sdiff.mp hm).1).2
  intro hs
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨hp,hle⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hr,_⟩ := mem_product.mp hp
  obtain ⟨hr,hz⟩ := mem_filter.mp hr
  rw [C86N05.rem,Nat.sub_sub_self hle] at hh
  have h0 : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have h := log_lt_log (rpow_pos_of_pos h0 _)
    (hh x.1 (Wide94.facts hn hr).1 (dvd_mul_right _ _))
  rw [log_rpow h0] at h
  exact (not_lt.mpr hz) ((lt_div_iff₀ (A95N10.logpos hn)).mpr h)

theorem prefix_high (hn : threshold ≤ N) (he : Even N) (hb : t ≤ 0.41175) :
    ((many N ∩ space N t).card:ℝ) + (B95N14.overlap N t).card + reserve N < cost * H N := by
  rw [← outside_eq hn hb,add_comm _ ((many N \ space N t).card:ℝ),← Nat.cast_add,
    card_sdiff_add_card_inter,many,card_sdiff_of_subset
    (show part N 2 ⊆ rest N from filter_subset _ _),
    Nat.cast_sub (card_le_card (show part N 2 ⊆ rest N from filter_subset _ _))]
  exact high hn he


/- Disjoint lower-sieve blocks on the same truncated box as fleet.
For each block one may choose which prime indexes the estimate. -/
open A96N11 (Block cell offer score value)
open A96N18 (rows box)
open A88N05 (region PrimeBand)
open Annulus94 (tall support)
open A95N11 (net)
open A94N19 (live back screened)
open C86N05 (rem)

def partitions (N : ℕ) (t : ℝ) :=
  ((rows N t).powerset ×ˢ (tall N).powerset).powerset.filter fun P : Finset Block ↦
    (↑P : Set Block).PairwiseDisjoint (cell N) ∧
    P.biUnion (cell N) = box N t ∧
    ∀ b ∈ P, PrimeBand b.1 N ∧ PrimeBand b.2 N

def whole (N : ℕ) (t : ℝ) : Finset Block := {(rows N t,tall N)}

theorem whole_mem (hn : threshold ≤ N) (t : ℝ) : whole N t ∈ partitions N t := by
  rw [partitions,mem_filter,mem_powerset,whole,singleton_subset_iff,mem_product,coe_singleton]
  exact ⟨⟨mem_powerset.mpr (Subset.refl _),mem_powerset.mpr (Subset.refl _)⟩,
    Set.pairwiseDisjoint_singleton _ _,by simp [cell,A96N18.box],by
      intro b hb
      rcases mem_singleton.mp hb with rfl
      exact ⟨A96N18.band hn t,A88N05.band_above hn (by norm_num)⟩⟩

theorem whole_price (N : ℕ) (t : ℝ) :
    value N (whole N t) = max (offer N (rows N t) (tall N)) (offer N (tall N) (rows N t)) := by
  simp [whole,value,score]

def opt (N : ℕ) (t : ℝ) :=
  (insert (A96N18.dual N t) ((partitions N t).image (value N))).max' (insert_nonempty _ _)
def cross (N : ℕ) (t : ℝ) := opt N t - A96N18.dual N t

theorem cross_nn (N : ℕ) (t : ℝ) : 0 ≤ cross N t :=
  sub_nonneg.mpr (le_max' _ _ (mem_insert_self _ _))

theorem choose_le {P : Finset Block} (hp : P ∈ partitions N t) : value N P ≤ opt N t :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hp))

/-- Lower bound for any choice of orientation on each disjoint block.
The transfer error is paid once per additional block. -/
theorem mixed {P : Finset Block} (hp : P ∈ partitions N t) (turn : Block → Bool) :
    (∑ b ∈ P, if turn b then offer N b.2 b.1 else offer N b.1 b.2) -
      ((P.card:ℝ)-1) * (H N / 10^98) ≤ A96N18.dual N t + cross N t := by
  rw [cross,add_sub_cancel]
  refine le_trans (sub_le_sub ?_ le_rfl) (choose_le hp)
  exact sum_le_sum fun b _ ↦ by split; exact le_max_right _ _; exact le_max_left _ _

theorem block_sum (hn : threshold ≤ N) (he : Even N) {P : Finset Block}
    (hp : P ∈ partitions N t) :
    (∑ x ∈ box N t, net N x) + value N P ≤ (∑ x ∈ box N t, live N x) + H N / 10^98 := by
  obtain ⟨hs,hd,hc,ha⟩ := mem_filter.mp hp
  have h := sum_le_sum (s:=P) fun b hb ↦ by
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_powerset.mp hs hb)
    exact A96N11.block_bound hn he
      ((mem_powerset.mp hx).trans (show rows N t ⊆ support N from
        (filter_subset _ _).trans (filter_subset _ _)))
      ((mem_powerset.mp hy).trans ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn)))
      (ha b hb).1 (ha b hb).2
  change (∑ b ∈ P, ((∑ x ∈ cell N b, net N x) + score N b)) ≤
    ∑ b ∈ P, ((∑ x ∈ cell N b, live N x) + H N / 10^98) at h
  rw [sum_add_distrib,sum_add_distrib,← sum_biUnion hd,← sum_biUnion hd,hc,
    sum_const,nsmul_eq_mul] at h
  unfold value
  linarith only [h]

theorem grouped (hn : threshold ≤ N) (he : Even N) (t : ℝ) :
    (∑ x ∈ box N t, net N x) + opt N t ≤ (∑ x ∈ box N t, live N x) + H N / 10^98 := by
  have h : opt N t ∈ insert (A96N18.dual N t) ((partitions N t).image (value N)) := max'_mem _ _
  rcases mem_insert.mp h with h|h
  · rw [h]; exact A96N18.grouped hn he t
  obtain ⟨P,hp,h⟩ := mem_image.mp h
  rw [← h]
  exact block_sum hn he hp

theorem opt_floor (hn : threshold ≤ N) (he : Even N) (t : ℝ) :
    (1/10^21 - 1/10^45) * (CN N / log N * (box N t).card) ≤ opt N t := by
  refine le_trans ?_ (choose_le (whole_mem hn t))
  rw [whole_price]
  refine le_trans ?_ (le_max_left _ _)
  rw [A96N11.offer_eq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (A96N11.extra_floor hn he) (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ le_max_left _ _))


open A96N18 (cells saved box_sub)
open A95N11 (rate)

theorem improved_space (hn : threshold ≤ N) (he : Even N) (t : ℝ) :
    rate * (CN N / log N * (box N t).card) + saved N t + cross N t ≤
      (space N t).card + 2 + H N / 10^98 := by
  have h := grouped hn he t
  have hi : ((box N t).filter fun x => rem N x ≤ 1).card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (Composite94.residue_injective hn).mono ((filter_subset _ _).trans (box_sub N t))
  rw [card_range] at hi
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hi
  rw [Nat.cast_ofNat] at hc
  have hl : (∑ x ∈ box N t, live N x) + (∑ x ∈ box N t, if screened N x then (1:ℝ) else 0) ≤
      (∑ x ∈ box N t, if screened N x ∨ (rem N x).Prime then (1:ℝ) else 0) +
        ∑ x ∈ box N t, if rem N x ≤ 1 then (1:ℝ) else 0 := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    unfold live
    by_cases hs : screened N x
    · simp [hs,hs.2.1,not_le.mpr hs.1]
    simp only [hs,false_or,ite_false,add_zero]
    by_cases hp : (rem N x).Prime
    · simp only [hp,true_or,ite_true]
      exact le_add_of_nonneg_right (by split <;> norm_num)
    simp [hp]
  rw [sum_boole,sum_boole,sum_boole] at hl
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  rw [space,card_image_of_injOn ((Composite94.residue_injective hn).mono
    (show cells N t ⊆ Extent94.box N from (filter_subset _ _).trans (box_sub N t)))]
  unfold saved cells cross
  linarith only [hc,hl,h]


def returned (N : ℕ) (t : ℝ) :=
  A96N18.refund N t + Risk96.premium N + increment N + cross N t
def floorRate : ℝ := 1/10^21 - 1/10^45
def retained (N : ℕ) (t : ℝ) :=
  returned N t - floorRate * (CN N / log N * (box N t).card)

theorem return_eq (hn : threshold ≤ N) (hb : t ≤ 0.41175) :
    returned N t = reserve N + (B95N14.overlap N t).card +
      (∑ x ∈ box N t, back N x) + opt N t := by
  unfold returned A96N18.refund saved cross
  rw [outside_eq hn hb,reserve_eq]
  ring

theorem retained_ge (hn : threshold ≤ N) (he : Even N) (hb : t ≤ 0.41175) :
    reserve N + (B95N14.overlap N t).card + (∑ x ∈ box N t, back N x) ≤ retained N t := by
  rw [retained,return_eq hn hb,le_sub_iff_add_le]
  exact add_le_add le_rfl (opt_floor hn he t)

theorem retained_nn (hn : threshold ≤ N) (he : Even N) (hb : t ≤ 0.41175) : 0 ≤ retained N t := by
  refine le_trans ?_ (retained_ge hn he hb)
  rw [reserve_eq]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (B95N20.credit_nn hn he)
    (Risk96.premium_nn hn)) (increment_nn hn he)) (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ ↦ le_max_left _ _)

theorem collected (hn : threshold ≤ N) (he : Even N) (t : ℝ) :
    rate * (CN N / log N * (box N t).card) + returned N t <
      ((fleet N t).card:ℝ) + (cost + 1/10^40) * H N := by
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (A96N18.ledger N t)
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show part N 2 ⊆ rest N from filter_subset _ _))
  change (↑((many N).card + (part N 2).card):ℝ) = _ at hc
  push_cast at hl hc
  have hu := high hn he
  rw [reserve_eq] at hu
  unfold returned A96N18.refund
  linarith only [hl,hc,improved_space hn he t,hu,Refined95.negligible hn,
    B95N17.bad_tiny hn,Square94.tiny hn,Distinct94.tail hn,A92N20.four_small hn,P13.hpos (above hn)]

theorem signed (hn : threshold ≤ N) (he : Even N) (hb : t ≤ 0.41175) :
    (3439258:ℝ)/10^12 * H N +
      (rate * (CN N / log N * (box N t).card) - (cost + 3439258/10^12 + 1/10^40) * H N +
      A96N18.credit N t + Risk96.premium N + increment N + cross N t - (risk N t).card) <
      (D b170 N:ℝ) := by
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (A96N18.direct hn hb)
  push_cast at hd
  have h := collected hn he t
  unfold returned at h
  unfold A96N18.credit
  linarith only [hd,h]

theorem narrow (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175)
    {w : ℝ} (hw : w + 1/10^28 ≤ A86N05.primitive t - A86N05.primitive (1/6)) (hu : w ≤ 2) :
    ((rate + floorRate)*w - cost - 1/10^40) * H N + retained N t <
      ((fleet N t).card:ℝ) := by
  have h := mul_lt_mul_of_pos_left (A96N18.scale hn ha hb hw hu)
    (by norm_num [rate,floorRate] : 0 < rate + floorRate)
  unfold retained
  linarith only [h,collected hn he t]

def cut : ℝ := 0.374263371107906435729386303
def vol : ℝ := 1.09546810088616585559184270
def fine : ℝ := 0.374263371364913828994451870
def fineVol : ℝ := 1.09546810198359556578762253

open A86N05 (primitive)

private theorem arc_eval (h₀ : 0 < t) (h₁ : t < 1) :
    primitive t - primitive (1/6) = log 2 + log (5*t/(2*(1-t))) := by
  have h := sub_pos.mpr h₁
  unfold primitive
  rw [← log_div h₀.ne' h.ne',← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
    ← log_div (by positivity) (by norm_num),← log_mul (by norm_num) (by positivity)]
  congr 1
  field_simp
  ring

theorem area : vol + 1/10^28 ≤ primitive cut - primitive (1/6) := by
  have h := Real.sum_range_le_log_div (x:=(5*cut-2*(1-cut))/(5*cut+2*(1-cut)))
    (by norm_num [cut]) (by norm_num [cut]) 22
  have k := Real.sum_range_le_log_div (x:=(1:ℝ)/3) (by norm_num) (by norm_num) 30
  rw [arc_eval (by norm_num [cut]) (by norm_num [cut])]
  norm_num [vol,cut,sum_range_succ] at h k ⊢
  linarith only [h,k]

theorem fine_area : fineVol + 1/10^28 ≤ primitive fine - primitive (1/6) := by
  have h := Real.sum_range_le_log_div (x:=(5*fine-2*(1-fine))/(5*fine+2*(1-fine)))
    (by norm_num [fine]) (by norm_num [fine]) 22
  have k := Real.sum_range_le_log_div (x:=(1:ℝ)/3) (by norm_num) (by norm_num) 30
  rw [arc_eval (by norm_num [fine]) (by norm_num [fine])]
  norm_num [fineVol,fine,sum_range_succ] at h k ⊢
  linarith only [h,k]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000343317255752412089719479 * H N + retained N cut < ((fleet N cut).card:ℝ) := by
  have h := narrow hn he (by norm_num [cut]) (by norm_num [cut]) area (by norm_num [vol])
  unfold cost vol rate floorRate at h
  linarith only [h,P13.hpos (above hn)]

theorem fine_count (hn : threshold ≤ N) (he : Even N) :
    0.00000343925800000000027844 * H N + retained N fine < ((fleet N fine).card:ℝ) := by
  have h := narrow hn he (by norm_num [fine]) (by norm_num [fine]) fine_area (by norm_num [fineVol])
  unfold cost fineVol rate floorRate at h
  linarith only [h,P13.hpos (above hn)]


/-- At the requested exponent we retain the full variable refund. -/
theorem at_cut (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + retained N cut + (A96N18.primesOut N cut).card +
      (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + (risk N cut).card + 6.08544247587910280521e-9 * H N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (A96N18.direct hn (by norm_num [cut] : cut ≤ 0.41175))
  push_cast at h
  linarith only [h,count hn he]

theorem fine_signed (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 2.7844e-22 * H N + retained N fine + (A96N18.primesOut N fine).card +
      (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + (risk N fine).card := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (A96N18.direct hn (by norm_num [fine] : fine ≤ 0.41175))
  push_cast at h
  linarith only [h,fine_count hn he]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ T : Finset ℕ, 0.00000343317255752412089719479 * GoldbachBelowTwo.H N < (T.card:ℝ) ∧
      ∀ m ∈ T, m < N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N-m = r*q ∧
        (r:ℝ) ≤ (q:ℝ)^(0.59811645:ℝ) ∧
        (m.Prime ∨ ∃ a c : ℕ, a.Prime ∧ c.Prime ∧ a < c ∧ m = a*c ∧
          [a,c,r,q].Nodup ∧ (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ)) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨fleet N cut,?_,fun _ hm => Narrow96.shape hn (by norm_num [cut]) (by norm_num)
    (by norm_num [cut]) hm⟩
  linarith only [count hn he,retained_nn hn he (by norm_num [cut] : cut ≤ 0.41175)]

theorem paper (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ T : Finset ℕ, 0.00000343925800000000027844 * GoldbachBelowTwo.H N < (T.card:ℝ) ∧
      ∀ m ∈ T, m < N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N-m = r*q ∧
        (r:ℝ) ≤ (q:ℝ)^(0.598116450656390762747:ℝ) ∧
        (m.Prime ∨ ∃ a c : ℕ, a.Prime ∧ c.Prime ∧ a < c ∧ m = a*c ∧
          [a,c,r,q].Nodup ∧ (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ)) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨fleet N fine,?_,fun _ hm => Narrow96.shape hn (by norm_num [fine]) (by norm_num)
    (by norm_num [fine]) hm⟩
  linarith only [fine_count hn he,retained_nn hn he (by norm_num [fine] : fine ≤ 0.41175)]

/-- Exact unused orientations in the two complementary angular boxes.
The low box only covers low remainders. The high box only needs to
cover the high remainders, even if it has further representations. -/
def idle (N : ℕ) (t : ℝ) :=
  ((A96N14.screenedBox N t).card:ℝ) - (A96N14.lowRest N t).card +
    (((B95N14.selected N t).card:ℝ) - (B95N14.right N t).card)

theorem idle_nn (hn : threshold ≤ N) (hb : t ≤ 0.41175) : 0 ≤ idle N t :=
  add_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr
      ((card_le_card (A96N14.low_cover hn hb)).trans card_image_le)))
    (sub_nonneg.mpr (Nat.cast_le.mpr
      ((card_le_card (B95N14.cover hn)).trans card_image_le)))

def both (N : ℕ) (t : ℝ) := A96N14.refund N t + B95N14.refund N t + idle N t

theorem capacity (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    ((rest N).card:ℝ) + both N t < 10.02208089078689593425732 * H N := by
  have h : (B95N14.right N t).card + (A96N14.lowRest N t).card = (rest N).card :=
    card_filter_add_card_filter_not (fun m ↦ B95N14.high N t (N-m))
  have hc := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add] at hc
  unfold both idle A96N14.refund B95N14.refund
  linarith only [hc,A96N14.gross_upper hn he ha hb,B95N14.gross_bound hn he ha
    (hb.trans (by norm_num [B95N14.top])),
    mul_le_mul_of_nonneg_right (A96N14.combined_price t) (P13.hpos (above hn)).le]

theorem gap (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    ((B95N17.actual N).card:ℝ) - Risk96.limit N + A96N12.spare N +
      (B95N17.bad N).card + A96N12.positive N + A96N11.supplement N + both N t <
      3.075307217252253864270100 * H N := by
  have hs := Pair95.split hn
  rw [B95N17.exact_count hn,Nat.cast_add] at hs
  have hp := (A96N12.positive_range hn he).2
  unfold Risk96.limit Risk96.release Pair95.quadLimit Pair95.limit Pair95.retained A96N12.spare
  rw [B95N17.exact_count hn,Nat.cast_add]
  linarith only [hs,hp,capacity hn he ha hb,P13.hpos (above hn)]

def recovered (N : ℕ) (t : ℝ) :=
  max 0 (both N t + 1.637688e-18 * H N - A96N12.recovered N)

theorem joint_gap (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    ((B95N17.actual N).card:ℝ) - Risk96.limit N + Risk96.rebates N + recovered N t <
      3.075307217252253865907788 * H N := by
  rw [recovered,add_max,max_lt_iff,add_zero]
  refine ⟨Risk96.gap hn he,?_⟩
  unfold Risk96.rebates
  linarith only [gap hn he ha hb]


/-- Keep the last digits of the aggregate and the actual shared-prime
loss. This improves the signed bound even when all clipped gains vanish. -/
def release (N : ℕ) :=
  2.21499e-25 * H N + (H N / 10^150 - (B95N17.bad N).card)

theorem release_floor (hn : threshold ≤ N) : 2.21499e-25 * H N ≤ release N :=
  le_add_of_nonneg_right (sub_nonneg.mpr (B95N17.bad_tiny hn))

theorem global_signed (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + Risk96.limit N + release N <
      (D b170 N:ℝ) + (B95N17.actual N).card := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at hs
  have h : (simple N).card + (Square94.repeated N).card = (Distinct94.accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have ht := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add] at ht
  have hy := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show Distinct94.accepted N ⊆ Distinct94.outputs N from filter_subset _ _))
  rw [Nat.cast_add] at hy
  unfold Risk96.limit Risk96.release Pair95.quadLimit Pair95.limit Pair95.retained
    A96N11.supplement release
  rw [B95N17.exact_count hn,Nat.cast_add]
  linarith only [hs,ht,hy,A96N11.aggregate hn he,Square94.tiny hn,Distinct94.tail hn,
    P13.hpos (above hn)]

theorem risk_sub (hn : threshold ≤ N) (hb : t ≤ 0.41175) :
    risk N t ⊆ B95N17.actual N := by
  rintro ⟨⟨a,b⟩,r,q⟩ hx
  obtain ⟨hq,hr,ht⟩ := mem_filter.mp hx
  have hf : B95N17.Four N a b r q := (mem_filter.mp hq).2
  exact mem_filter.mpr ⟨hq,A96N18.space_sub N t (A96N18.inside hn hb hf hr ht)⟩

/-- The two signed bounds apply to the same risk after removing the
exact complement. Use whichever is stronger, without adding the refunds. -/
def localPrice (N : ℕ) (t : ℝ) :=
  rate * (CN N / log N * (box N t).card) - (cost + 3439258/10^12 + 1/10^40) * H N +
    A96N18.credit N t + Risk96.premium N + increment N + cross N t

def improvement (N : ℕ) (t : ℝ) :=
  max (release N) (localPrice N t + (B95N17.actual N \ risk N t).card - Risk96.limit N)

theorem improvement_floor (hn : threshold ≤ N) (t : ℝ) :
    2.21499e-25 * H N ≤ improvement N t :=
  (release_floor hn).trans (le_max_left _ _)

theorem margin (hn : threshold ≤ N) (he : Even N) (hb : t ≤ 0.41175) :
    (3439258:ℝ)/10^12 * H N +
      (Risk96.limit N + improvement N t - (B95N17.actual N).card) < (D b170 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (risk_sub hn hb))
  rw [Nat.cast_add] at h
  rw [improvement,← add_sub_assoc,sub_lt_iff_lt_add,add_max,add_max,max_lt_iff]
  constructor
  · linarith only [global_signed hn he]
  unfold localPrice
  linarith only [h,signed hn he hb]


/-- The cut may be selected after the row data are known. Index the
first strip by the small prime and the second by the large prime. -/
def early (N : ℕ) (t u : ℝ) := (rows N t).filter fun p ↦ A76N09.z N p ≤ u
def late (N : ℕ) (t u : ℝ) := (rows N t).filter fun p ↦ ¬ A76N09.z N p ≤ u

theorem two_blocks (hn : threshold ≤ N) (t u : ℝ) :
    ({(early N t u,tall N),(late N t u,tall N)} : Finset Block) ∈ partitions N t := by
  have hb := A96N18.band hn t
  have ht : PrimeBand (tall N) N := A88N05.band_above hn (by norm_num)
  have ha : PrimeBand (early N t u) N := by
    refine ⟨fun _ h ↦ hb.point _ (mem_filter.mp h).1,?_⟩
    intro r hr s hs p hp hrp hps
    obtain ⟨hs,hu⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hb.between r (mem_filter.mp hr).1 s hs p hp hrp hps,
      (div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hps))
        (log_natCast_nonneg N)).trans hu⟩
  have hc : PrimeBand (late N t u) N := by
    refine ⟨fun _ h ↦ hb.point _ (mem_filter.mp h).1,?_⟩
    intro r hr s hs p hp hrp hps
    obtain ⟨hr,hu⟩ := mem_filter.mp hr
    have pr := (Wide94.facts hn (mem_filter.mp hr).1).1
    exact mem_filter.mpr ⟨hb.between r hr s (mem_filter.mp hs).1 p hp hrp hps,
      fun h ↦ hu ((div_le_div_of_nonneg_right
        (log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr hrp))
        (log_natCast_nonneg N)).trans h)⟩
  have hd : Disjoint (cell N (early N t u,tall N)) (cell N (late N t u,tall N)) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    have h1 := (mem_product.mp (mem_filter.mp h).1).1
    have h2 := (mem_product.mp (mem_filter.mp k).1).1
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  rw [partitions,mem_filter,mem_powerset]
  refine ⟨?_,?_,?_,?_⟩
  · intro b h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl <;>
      exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),mem_powerset.mpr (Subset.refl _)⟩
  · intro b h c k hne
    simp only [mem_coe,mem_insert,mem_singleton] at h k
    rcases h with rfl | rfl <;> rcases k with rfl | rfl
    · exact False.elim (hne rfl)
    · exact hd
    · exact hd.symm
    exact False.elim (hne rfl)
  · ext x
    constructor
    · intro h
      obtain ⟨b,hb,hx⟩ := mem_biUnion.mp h
      simp only [mem_insert,mem_singleton] at hb
      rcases hb with rfl | rfl
      · obtain ⟨h,hl⟩ := mem_filter.mp hx
        obtain ⟨hr,hq⟩ := mem_product.mp h
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hr).1,hq⟩,hl⟩
      obtain ⟨h,hl⟩ := mem_filter.mp hx
      obtain ⟨hr,hq⟩ := mem_product.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hr).1,hq⟩,hl⟩
    intro h
    obtain ⟨hp,hl⟩ := mem_filter.mp h
    obtain ⟨hr,hq⟩ := mem_product.mp hp
    by_cases hz : A76N09.z N x.1 ≤ u
    · exact mem_biUnion.mpr ⟨(early N t u,tall N),mem_insert_self _ _,
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hr,hz⟩,hq⟩,hl⟩⟩
    exact mem_biUnion.mpr ⟨(late N t u,tall N),mem_insert_of_mem (mem_singleton_self _),
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hr,hz⟩,hq⟩,hl⟩⟩
  intro b h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl | rfl
  · exact ⟨ha,ht⟩
  exact ⟨hc,ht⟩

theorem switch_bound (hn : threshold ≤ N) (t u : ℝ) :
    offer N (early N t u) (tall N) + offer N (tall N) (late N t u) - H N / 10^98 ≤
      A96N18.dual N t + cross N t := by
  rw [cross,add_sub_cancel]
  by_cases he : early N t u = late N t u
  · have e : early N t u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      have h : p ∈ late N t u := he ▸ hp
      exact (mem_filter.mp h).2 (mem_filter.mp hp).2
    have h : early N t u ∪ late N t u = rows N t := filter_union_filter_not_eq _ _
    rw [e,empty_union] at h
    rw [e,h,show offer N ∅ (tall N) = 0 by simp [offer],zero_add]
    refine le_trans ?_ (choose_le (whole_mem hn t))
    rw [whole_price]
    exact (sub_le_self _ (div_nonneg (P13.hpos (above hn)).le (by norm_num))).trans (le_max_right _ _)
  have h := choose_le (two_blocks hn t u)
  have hnmem : (early N t u,tall N) ∉ ({(late N t u,tall N)} : Finset Block) := by simp [he]
  rw [value,sum_insert hnmem,sum_singleton,card_insert_of_notMem hnmem,card_singleton] at h
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,one_mul] at h
  refine le_trans ?_ h
  exact sub_le_sub (add_le_add (le_max_left _ _) (le_max_right _ _)) le_rfl
#print axioms switch_bound

#print axioms high_strict
#print axioms outside_eq
#print axioms prefix_high
#print axioms mixed
#print axioms signed
#print axioms at_cut
#print axioms fine_signed
#print axioms explicit
#print axioms paper
#print axioms joint_gap
#print axioms global_signed
#print axioms improvement_floor
#print axioms margin
end Article169.A97N14

