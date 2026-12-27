import Close78
import A78N10

/-! Charge rows with any of the first three labels, including mixed
words, against the same polynomial as the two classes of short rows.
The six pair rebates are priced separately before pooling errors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
open scoped Classical
namespace Article169.A79N10
open Finset Sift Tables Angle Pricing Charge55 BQ16
open A76N10 (smallRanks emptyRows)
open Next75A17 (pairErr tripleErr)
open B76N17 (singleErr)
variable {N p i : ℕ}

open private Article169.BQ16.hits from Route60.Q16
open private Article169.BN16.length_le from Route58.N16
open private Article169.A76N10.subset_rows Article169.A76N10.envelope from A76N10
open private Article169.BG12.words Article169.BG12.mem_words Article169.BG12.fast from Route57.G12
open private Article169.BP12.envelope from Route59.P12
open private Article169.V20.single_table Article169.V20.empty_table from Article169.V20
open private Article169.B76N06.unitsDue from B76N06
open private Article169.A76N18.counts from A76N18
open private Article169.Ledger77.apart from Ledger77
open private Article169.Exchange77.single from Exchange77

def rows (N : ℕ) := (smallRanks N \ emptyRows N).filter fun p ↦
  0 < Duo55.hits (V20.low N (N-p))

def rest (N : ℕ) := (smallRanks N \ emptyRows N) \ rows N

private def one (x y z : ℕ) := 31698113*x + 39622642*y + 47547170*z
private def two (x y z : ℕ) :=
  63396226*x.choose 2 + 71320755*(x*y) + 79245283*(x*z) +
  79245284*y.choose 2 + 83207548*(y*z) + 87169812*z.choose 2
private def coupon (s : List ℕ) :=
  if Duo55.hits s = 1 then one (s.count 0) (s.count 1) (s.count 2) else 0

private def ticket (i : ℕ) := 180000000 - V20.debits.getD i 0 -
  (if i = 12 then 2264149 else 0)
def labelRate (i : ℕ) : ℝ := (ticket i:ℝ) / 10^7

private def test (s : List ℕ) : Bool :=
  if 0 < Duo55.hits s then
    decide (max (Article169.A76N10.envelope s) 0 ≤
      (Article169.B76N06.unitsDue (s.map BG12.bin):ℤ) + (coupon s:ℤ))
  else
    let v := max (Article169.A76N10.envelope s) 0 -
      (Article169.B76N06.unitsDue (s.map BG12.bin):ℤ)
    s.all fun i ↦ decide (v ≤ (ticket i:ℤ))

set_option maxHeartbeats 800000000 in
private theorem checked : ∀ n : Fin 5, (Article169.BG12.words 16 n.val).all test = true := by
  decide +kernel

private theorem price (hp : p ∈ rows N) :
    U20.residual N (N-p) ≤ B76N06.due N p + (coupon (V20.low N (N-p)):ℝ) / 10^7 := by
  let s := V20.low N (N-p)
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  obtain ⟨hl,hk⟩ := mem_filter.mp (mem_sdiff.mp hm).1
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  have hlen : s.length < 5 := (List.length_filter_le _ _).trans_lt
    ((X08.budget hl).1.trans_lt (mem_Ico.mp hk).2)
  have h := List.all_eq_true.mp (checked ⟨s.length,hlen⟩) s
    (Article169.BG12.mem_words (by decide : 16 ≤ 25) hs rfl hb)
  change 0 < Duo55.hits s at he
  simp only [test,ite_eq_left he,decide_eq_true_eq] at h
  have hu : units s ≤ Article169.A76N10.envelope s := by
    have hw := Article169.BP12.envelope hs hb
    generalize s = t at hb hw ⊢
    match t with
    | [] => exact Article169.V20.empty_table.le
    | [i] => exact (Article169.V20.single_table i (hb i (by simp))).le
    | _::_::_ => exact hw
  have hv := (Int.cast_le (R := ℝ)).mpr (le_trans (hu.trans (le_max_left _ _)) h)
  push_cast at hv
  have hpay : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun i _ ↦ charge_nonneg N i _
  rw [U20.residual,W,ite_eq_left (mem_filter.mp hl).2.1,V20.units_low]
  change max ((units s:ℝ) / 10^7 - pay (charge N) (N-p)) 0 ≤
    (Article169.B76N06.unitsDue (s.map BG12.bin):ℝ) / 10^7 + (coupon s:ℝ) / 10^7
  exact max_le (by linarith only [hv,hpay]) (by positivity)

/-- A three-variable Bonferroni polynomial with individual rebates
on each pair type. Its restriction to a single early hit is exact. -/
def fund (s : List ℕ) : ℝ :=
  ((one (s.count 0) (s.count 1) (s.count 2):ℝ) -
    (two (s.count 0) (s.count 1) (s.count 2):ℝ) +
    118867926 * ((Duo55.hits s).choose 3:ℝ)) / 10^7

private theorem certificate : ∀ x y z : Fin 12, x.val + y.val + z.val ≤ 11 →
    (if x.val+y.val+z.val = 1 then one x.val y.val z.val else 0) + two x.val y.val z.val ≤
      one x.val y.val z.val + 118867926 * (x.val+y.val+z.val).choose 3 := by
  decide +kernel

private theorem valid (hp : p ∈ V20.survivors N) :
    (coupon (V20.low N (N-p)):ℝ) / 10^7 ≤ fund (V20.low N (N-p)) := by
  let s := V20.low N (N-p)
  have hk : Duo55.hits s ≤ 11 := (List.length_filter_le _ _).trans (Article169.BN16.length_le hp)
  rw [Article169.BQ16.hits] at hk
  have h := certificate ⟨s.count 0,by omega⟩ ⟨s.count 1,by omega⟩ ⟨s.count 2,by omega⟩ hk
  dsimp only at h
  rw [← Article169.BQ16.hits] at h
  change coupon s + two (s.count 0) (s.count 1) (s.count 2) ≤
    one (s.count 0) (s.count 1) (s.count 2) + 118867926 * (Duo55.hits s).choose 3 at h
  have hr := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at hr
  change (coupon s:ℝ) / 10^7 ≤ fund s
  unfold fund
  linarith only [hr]

def pot (N : ℕ) := ∑ p ∈ V20.survivors N, fund (V20.low N (N-p))

def earlyNet (N : ℕ) := ∑ p ∈ rows N, (U20.residual N (N-p) - B76N06.due N p)

def shortCount (N : ℕ) : ℝ := (Band59.short N).card + (A76N18.short N).card

theorem rows_sub (hn : threshold ≤ N) :
    rows N ⊆ V20.survivors N \ B76N06.rows N := by
  intro p h
  have hp := (mem_sdiff.mp (mem_filter.mp h).1).1
  refine mem_sdiff.mpr ⟨Article169.A76N10.subset_rows hn hp,fun h' ↦ ?_⟩
  exact (mem_Ico.mp (mem_filter.mp hp).2).2.not_ge (mem_Ico.mp (mem_filter.mp h').2).1

private theorem short_value (hp : p ∈ V20.survivors N)
    (hs : V20.low N (N-p) = [i]) (hi : i ≤ 2) :
    V17.positive N (N-p) = fund (V20.low N (N-p)) := by
  rw [V17.positive,F06.W_single (mem_filter.mp hp).2 hs,hs]
  interval_cases i <;> norm_num [V20.debit,V20.debits,List.getD,fund,one,two,Duo55.hits,
    Nat.choose]

private theorem anchor_sub (N : ℕ) : Band59.short N ⊆ V20.survivors N :=
  fun _ hp ↦ (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

private theorem side_sub (N : ℕ) : A76N18.short N ⊆ V20.survivors N :=
  fun _ hp ↦ (mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1).1

private theorem anchor (hn : threshold ≤ N) (hp : p ∈ Band59.short N) :
    fund (V20.low N (N-p)) = 3.1698113 := by
  obtain ⟨r,q,hr,hq,h,_,_,hl,hb,_⟩ := Band59.structure_short hn hp
  obtain ⟨hs,hi⟩ := Article169.Exchange77.single hr hq h
    (by linarith only [hl]) (by linarith only [hb])
  exact (short_value (anchor_sub N hp) hs hi).symm.trans (Exchange77.anchor hn hp)

private theorem side (hn : threshold ≤ N) (hp : p ∈ A76N18.short N) :
    fund (V20.low N (N-p)) =
      4.754717 - (if Base57.score N p < 0.003 then 0.7924528 else 0) := by
  obtain ⟨r,q,hr,hq,h,_,_,hl,hb,_⟩ := A76N18.structure_short hn hp
  obtain ⟨hs,hi⟩ := Article169.Exchange77.single hr hq h hl (by linarith only [hb])
  rw [← short_value (side_sub N hp) hs hi,Exchange77.side hn hp]
  split <;> norm_num

/-- Each short row gets exactly the part missing from Ledger77.refund.
It is disjoint from all marked rows by rank. -/
theorem incidence (hn : threshold ≤ N) :
    earlyNet N + 18 * shortCount N - Ledger77.refund N ≤ pot N := by
  let f := fun p ↦ fund (V20.low N (N-p))
  have hr : earlyNet N ≤ ∑ p ∈ rows N, f p :=
    sum_le_sum fun p hp ↦ sub_le_iff_le_add'.mpr
      ((price hp).trans (add_le_add le_rfl (valid (mem_sdiff.mp (rows_sub hn hp)).1)))
  have ha : (∑ p ∈ Band59.short N, f p) = (Band59.short N).card * (3.1698113:ℝ) := by
    rw [sum_congr rfl (fun p hp ↦ anchor hn hp),sum_const,nsmul_eq_mul]
  have hb : (∑ p ∈ A76N18.short N, f p) =
      (A76N18.short N).card * (4.754717:ℝ) - (Ledger77.lowerSide N).card * (0.7924528:ℝ) := by
    rw [sum_congr rfl (fun p hp ↦ side hn hp),sum_sub_distrib,← sum_filter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    rfl
  have hd : Disjoint (rows N) (Band59.short N ∪ A76N18.short N) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have hl := (mem_Ico.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2).1
    exact hl.not_gt ((mem_union.mp hq).elim (fun h ↦ (mem_filter.mp h).2)
      (fun h ↦ (mem_filter.mp h).2))
  have hs : rows N ∪ (Band59.short N ∪ A76N18.short N) ⊆ V20.survivors N :=
    union_subset ((rows_sub hn).trans sdiff_subset)
      (union_subset (anchor_sub N) (side_sub N))
  have ht : (∑ p ∈ rows N ∪ (Band59.short N ∪ A76N18.short N), f p) ≤ pot N :=
    sum_le_sum_of_subset_of_nonneg hs fun p hp _ ↦ le_trans (by positivity) (valid hp)
  rw [sum_union hd,sum_union (Article169.Ledger77.apart N),ha,hb] at ht
  unfold shortCount Ledger77.refund
  linarith only [ht,hr]

def singles (N : ℕ) := 3.1698113 * J12a.bandCount N 0 +
  3.9622642 * J12a.bandCount N 1 + 4.754717 * J12a.bandCount N 2

def pairs (N : ℕ) := 6.3396226 * BQ16.diag N 0 + 7.1320755 * cross N 0 1 +
  7.9245283 * cross N 0 2 + 7.9245284 * BQ16.diag N 1 +
  8.3207548 * cross N 1 2 + 8.7169812 * BQ16.diag N 2

def thirds (N : ℕ) :=
  ∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)

theorem expand (N : ℕ) : pot N = singles N - pairs N + 11.8867926 * thirds N := by
  unfold pot singles pairs thirds BQ16.diag cross
  simp only [Article169.A76N18.counts,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  unfold countAt fund one two
  rw [BN01.band_card hp (by decide : 0 < 16),BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  push_cast
  ring

open private Article169.A78N10.local_band from A78N10
open private Article169.Next75A17.base Article169.Next75A17.fee
  Article169.Next75A17.price00 Article169.Next75A17.full
  Article169.Next75A17.tag from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02 Article169.A77N17.new11
  Article169.A77N17.new12 Article169.A77N17.new22 from A77N17

private def scale (N : ℕ) := T09.X N * Q11.density (small N ordinary)

private theorem scale_nn (he : Even N) : 0 ≤ scale N :=
  mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le

private theorem band (hn : threshold ≤ N) (he : Even N) (hi : i < 16)
    {b : ℚ} (h : BE15.budget i ≤ b) :
    J12a.bandCount N i ≤ (b:ℝ) * scale N + singleErr N := by
  rw [mul_comm]
  exact (Article169.A78N10.local_band hn he hi).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr h) (scale_nn he)) le_rfl)

private theorem bands (hn : threshold ≤ N) (he : Even N) :
    singles N ≤ 1.682772348888859 * scale N + 11.8867925 * singleErr N ∧
    J12a.bandCount N 1 + J12a.bandCount N 2 ≤ 0.249920697358 * scale N + 2 * singleErr N := by
  have h0 := band hn he (by decide : 0 < 16) (b:=0.188575773733) (by decide +kernel)
  have h1 := band hn he (by decide : 1 < 16) (b:=0.130328844792) (by decide +kernel)
  have h2 := band hn he (by decide : 2 < 16) (b:=0.119591852566) (by decide +kernel)
  push_cast at h0 h1 h2
  unfold singles
  constructor <;> linarith only [h0,h1,h2,scale_nn (N:=N) he]

def sidePairs (N : ℕ) := cross N 0 1 + cross N 0 2 + BQ16.diag N 1 +
  cross N 1 2 + BQ16.diag N 2

private theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    0.624005460568501 * scale N - 8.7169812 * pairErr N ≤ pairs N ∧
    0.066579526740616 * scale N - pairErr N ≤ sidePairs N := by
  have hf : (∑ k ∈ ({0,1,4,2,5,8} : Finset ℕ), Article169.Next75A17.fee N k)
      ≤ pairErr N := by
    unfold Article169.Next75A17.fee pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at hf
  have hnn (k : ℕ) : 0 ≤ Article169.Next75A17.fee N k := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hb : 12.9023388 * Article169.Next75A17.base N = scale N := by unfold Article169.Next75A17.base scale; ring
  have h0 := Article169.Next75A17.price00 hn he
  have h1 := Article169.A77N17.new01 hn he
  have h2 := Article169.A77N17.new02 hn he
  have h3 := Article169.A77N17.new11 hn he
  have h4 := Article169.A77N17.new12 hn he
  have h5 := Article169.A77N17.new22 hn he
  change 0.01651472386280223624 * scale N - _ ≤ BQ16.diag N 0 at h0
  unfold pairs sidePairs
  constructor <;> linarith only [hb,h0,h1,h2,h3,h4,h5,hf,hnn 0,hnn 1,hnn 2,
    hnn 4,hnn 5,hnn 8,scale_nn (N:=N) he]

theorem pot_upper (hn : threshold ≤ N) (he : Even N) :
    pot N ≤ 17.519922 * H N + 11.8867925 * singleErr N + 8.7169812 * pairErr N +
      11.8867926 * tripleErr N := by
  have ht : thirds N ≤ 0.025164090197377 * scale N + tripleErr N :=
    Article169.Next75A17.full hn he
  have hs : scale N ≤ 12.902339539813 * H N := R66A10.scale hn he
  rw [expand]
  linarith only [(bands hn he).1,(pair_price hn he).1,ht,hs,P13.hpos (above hn)]

/-- After paying the low words, retain all unused fees outside those rows. -/
def unspent (N : ℕ) := ∑ p ∈ (V20.survivors N \ B76N06.rows N) \ rows N, B76N06.due N p

def tail (N : ℕ) :=
  (∑ p ∈ rest N, U20.residual N (N-p)) - J07a.credit N - V17.saving N -
  B76N06.refund N - unspent N - R70A11.refund N - A76N20.negative N

def bill (N : ℕ) := tail N + 18 * (OffDiagonal.count N:ℝ) - B76N10.refund N

theorem rest_labels (hp : p ∈ rest N) :
    V20.low N (N-p) ≠ [] ∧ ∀ i ∈ V20.low N (N-p), 3 ≤ i ∧ i < 16 := by
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hp
  refine ⟨fun h ↦ (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩),?_⟩
  intro i hi
  refine ⟨le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨hs,?_⟩),
    of_decide_eq_true (List.mem_filter.mp hi).2⟩
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hi,decide_eq_true h⟩)

theorem accounting (hn : threshold ≤ N) : Sieve76.marked N = bill N + earlyNet N := by
  have hs : rows N ⊆ smallRanks N \ emptyRows N := filter_subset _ _
  unfold Sieve76.marked bill tail earlyNet A76N10.marked rest B76N06.credits B76N06.unused unspent
  rw [sum_sdiff_eq_sub hs,sum_sdiff_eq_sub (rows_sub hn),sum_sub_distrib]
  ring

/-- Unconditional upper bound on the full early group, including
mixed words and the exact short-row refund. -/
theorem marked_upper (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N - Ledger77.refund N + 18 * shortCount N ≤
      bill N + 17.519922 * H N + 11.8867925 * singleErr N +
        8.7169812 * pairErr N + 11.8867926 * tripleErr N := by
  linarith only [accounting hn,incidence hn,pot_upper hn he]

theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N - Ledger77.refund N - A77N10.bonus N + 18 * shortCount N ≤
      bill N + 17.519922 * H N + 11.8867926 * tripleErr N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold A77N10.bonus
  linarith only [marked_upper hn he,hf,hp,hs,A77N10.window_nonneg N,R70A12.marked_le N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

theorem marked (hn : threshold ≤ N) (he : Even N) :
    3.095083372490571334027 * H N - 57.442799500000754427995 * totalErr N -
      bill N + 18 * shortCount N < 18 * (D b170 N:ℝ) := by
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [A78N06.marked hn he,net_upper hn he,hp,hs,A77N10.joint_error hn he,
    A77N10.partition N,A77N10.window_nonneg N,R70A12.marked_le N]

/- In the signed transfer no unpaid row has a level-zero hit.
Price the union of the other two levels, subtract all five pair
types involving them and omit the pure zero triples. -/
private def sideTwo (x y z : ℕ) := x*y + x*z + y.choose 2 + y*z + z.choose 2
private def sideFund (N p : ℕ) : ℝ :=
  (countAt N p 1:ℝ) + countAt N p 2 -
    (sideTwo (countAt N p 0) (countAt N p 1) (countAt N p 2):ℝ) +
    ((Duo55.hits (V20.low N (N-p))).choose 3:ℝ) - ((Anchor57.start N p).card.choose 3:ℝ)

private theorem sideCert : ∀ x y z : Fin 12, x.val + y.val + z.val ≤ 11 →
    (if x.val = 0 ∧ 0 < y.val + z.val then 1 else 0) + sideTwo x.val y.val z.val +
    x.val.choose 3 ≤ y.val + z.val + (x.val + y.val + z.val).choose 3 := by
  decide +kernel

private theorem hits_eq (hp : p ∈ V20.survivors N) :
    Duo55.hits (V20.low N (N-p)) = countAt N p 0 + countAt N p 1 + countAt N p 2 := by
  unfold countAt
  rw [Article169.BQ16.hits,BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),BN01.band_card hp (by decide : 2 < 16)]

private theorem sideFund_le (hp : p ∈ V20.survivors N) :
    (if countAt N p 0 = 0 ∧ 0 < countAt N p 1 + countAt N p 2 then (1:ℝ) else 0)
      ≤ sideFund N p := by
  have hk : Duo55.hits (V20.low N (N-p)) ≤ 11 :=
    (List.length_filter_le _ _).trans (Article169.BN16.length_le hp)
  rw [hits_eq hp] at hk
  have h := sideCert ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
    ⟨countAt N p 2,by omega⟩ hk
  dsimp only at h
  have hr := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at hr
  unfold sideFund
  rw [hits_eq hp,show (Anchor57.start N p).card = countAt N p 0 from rfl]
  linarith only [hr]

private theorem sideSum (N : ℕ) :
    (∑ p ∈ V20.survivors N, sideFund N p) =
      J12a.bandCount N 1 + J12a.bandCount N 2 - sidePairs N + thirds N - Base58.triples N := by
  unfold sideFund sideTwo sidePairs BQ16.diag cross thirds Base58.triples
  simp only [Article169.A76N18.counts,Nat.cast_add,Nat.cast_mul,sum_sub_distrib,sum_add_distrib]

open private Article169.A78N10.weight_cap from A78N10

def gapTail (N : ℕ) := ∑ p ∈ A78N10.unpaid N \ rows N, -A78N10.flow N p

theorem gap_subset (hn : threshold ≤ N) : A78N10.unpaid N \ rows N ⊆ rest N := by
  intro p hp
  obtain ⟨hu,ho⟩ := mem_sdiff.mp hp
  obtain ⟨ha,hb⟩ := mem_sdiff.mp (A78N10.unpaid_subset hn hu)
  have hl := (mem_filter.mp (mem_filter.mp ha).1).1
  have h₁ := (Pricing.live_rank hn hl).1
  have h₂ := (Pair77.labels hn ha).2
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hl,mem_Ico.mpr (by omega)⟩,hb⟩,ho⟩

private theorem side_hit (hp : p ∈ V20.survivors N) (hz : countAt N p 0 = 0)
    (hh : 0 < Duo55.hits (V20.low N (N-p))) : 1 ≤ sideFund N p := by
  rw [hits_eq hp] at hh
  have h := sideFund_le hp
  rw [ite_eq_left (And.intro hz (show 0 < countAt N p 1 + countAt N p 2 by omega))] at h
  exact h

private theorem side_incidence (hn : threshold ≤ N) :
    A78N10.gap N - gapTail N + 10 * (A76N18.short N).card ≤
      10 * (J12a.bandCount N 1 + J12a.bandCount N 2 - sidePairs N +
        thirds N - Base58.triples N) := by
  let T := A78N10.unpaid N ∩ rows N
  have hT : T ⊆ A78N10.unpaid N := inter_subset_left
  have ha : A78N10.gap N - gapTail N ≤ 10 * ∑ p ∈ T, sideFund N p := by
    have hid : A78N10.unpaid N \ rows N = A78N10.unpaid N \ T := by
      ext p; simp only [T,mem_sdiff,mem_inter]; tauto
    rw [gapTail,hid,sum_sdiff_eq_sub hT,A78N10.gap,sub_sub_cancel,mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    have hu := hT hp
    have ha := (mem_sdiff.mp (A78N10.unpaid_subset hn hu)).1
    have hz := (mem_filter.mp (mem_filter.mp ha).1).2
    have ht := side_hit (mem_filter.mp hu).1 hz (mem_filter.mp (mem_inter.mp hp).2).2
    unfold A78N10.flow
    linarith only [ht,Article169.A78N10.weight_cap hn p,A78N10.debit_nonneg N p]
  have hb : ((A76N18.short N).card:ℝ) ≤ ∑ p ∈ A76N18.short N, sideFund N p := by
    have h : (∑ _p ∈ A76N18.short N, (1:ℝ)) ≤ ∑ p ∈ A76N18.short N, sideFund N p := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨_,hz,hb,_⟩ := mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1
      unfold Base60.b Base60.h at hb
      exact side_hit (side_sub N hp) hz (by omega)
    simpa using h
  have hd : Disjoint T (A76N18.short N) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have hl := (mem_Ico.mp (mem_filter.mp (mem_sdiff.mp
      (mem_filter.mp (mem_inter.mp hp).2).1).1).2).1
    exact hl.not_gt (mem_filter.mp hq).2
  have hs : T ∪ A76N18.short N ⊆ V20.survivors N :=
    union_subset (hT.trans (filter_subset _ _)) (side_sub N)
  have ht := sum_le_sum_of_subset_of_nonneg (f:=sideFund N) hs (fun p hp _ ↦
    le_trans (by split <;> norm_num) (sideFund_le hp))
  rw [sum_union hd,sideSum] at ht
  linarith only [ha,hb,ht]

/-- Omission of the pure anchor triples cancels the actual triple
in delta before either side is majorized. -/
theorem gap_upper (hn : threshold ≤ N) (he : Even N) :
    A78N10.gap N + 10 * A78N10.delta N + 10 * (A76N18.short N).card ≤
      gapTail N + 26.694468493 * H N + 20 * singleErr N + 10 * pairErr N +
        10 * tripleErr N := by
  have ht : thirds N ≤ 0.025164090197377 * scale N + tripleErr N :=
    Article169.Next75A17.full hn he
  have hs : scale N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hcap : Next75A17.cap N = 0.00160891918284432 * scale N := rfl
  unfold A78N10.delta
  linarith only [side_incidence hn,(bands hn he).2,(pair_price hn he).2,ht,hs,hcap,
    P13.hpos (above hn)]

def signedBill (N : ℕ) := tail N + gapTail N + 28 * (OffDiagonal.count N:ℝ) -
  A78N10.credit N - (5000/89) * Pair77.rebate N

theorem signed_upper (hn : threshold ≤ N) (he : Even N) :
    A78N10.account N - Ledger77.refund N + 28 * shortCount N + 10 * A78N10.delta N ≤
      signedBill N + 44.214390493 * H N + 31.8867925 * singleErr N +
        18.7169812 * pairErr N + 21.8867926 * tripleErr N := by
  have h := marked_upper hn he
  unfold bill shortCount at h
  unfold A78N10.account signedBill shortCount
  linarith only [h,gap_upper hn he]

/-- The two remaining row sums now both avoid all levels 0, 1, 2.
All short rows earn the full 28. The pure triple error is not charged twice. -/
theorem signed_count (hn : threshold ≤ N) (he : Even N) :
    10.032710740547571344026 * H N - 205.785496130000854427995 * totalErr N -
      signedBill N + 28 * shortCount N + 13.31 * singleErr N < 28 * (D b170 N:ℝ) := by
  have h := A78N06.bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  have ht := Ledger77.account hn
  unfold Pool76.bill at ht
  have hu := signed_upper hn he
  unfold A78N10.account Sieve76.marked at hu
  have hs := A78N06.saving_nonneg hn he
  unfold A78N06.saving at hs
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hy := P13.hpos (above hn)
  linarith only [h,ht,hu,hs,hf,hp,hx,hy,A78N06.joint hn he,A78N10.transfer hn he,
    A77N10.joint_error hn he,A77N10.partition N,A77N10.window_nonneg N,R70A12.marked_le N,
    div_nonneg hy.le (Real.log_natCast_nonneg N)]

theorem label_price (hp : p ∈ rest N) (hi : i ∈ V20.low N (N-p)) :
    U20.residual N (N-p) ≤ B76N06.due N p + labelRate i := by
  let s := V20.low N (N-p)
  obtain ⟨hm,ho⟩ := mem_sdiff.mp hp
  obtain ⟨hl,hk⟩ := mem_filter.mp (mem_sdiff.mp hm).1
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  have hlen : s.length < 5 := (List.length_filter_le _ _).trans_lt
    ((X08.budget hl).1.trans_lt (mem_Ico.mp hk).2)
  have h := List.all_eq_true.mp (checked ⟨s.length,hlen⟩) s
    (Article169.BG12.mem_words (by decide : 16 ≤ 25) hs rfl hb)
  have he : ¬ 0 < Duo55.hits s := fun h ↦ ho (mem_filter.mpr ⟨hm,h⟩)
  simp only [test,ite_eq_right he] at h
  have hit := List.all_eq_true.mp h i hi
  simp only [decide_eq_true_eq, sub_le_iff_le_add'] at hit
  have hu : units s ≤ Article169.A76N10.envelope s := by
    have hw := Article169.BP12.envelope hs hb
    generalize s = t at hb hw ⊢
    match t with
    | [] => exact Article169.V20.empty_table.le
    | [i] => exact (Article169.V20.single_table i (hb i (by simp))).le
    | _::_::_ => exact hw
  have hv := (Int.cast_le (R := ℝ)).mpr (le_trans (hu.trans (le_max_left _ _)) hit)
  push_cast at hv
  have hpay : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun i _ ↦ charge_nonneg N i _
  rw [U20.residual,W,ite_eq_left (mem_filter.mp hl).2.1,V20.units_low]
  change max ((units s:ℝ) / 10^7 - pay (charge N) (N-p)) 0 ≤
    (Article169.B76N06.unitsDue (s.map BG12.bin):ℝ) / 10^7 + (ticket i:ℝ) / 10^7
  exact max_le (by linarith only [hv,hpay]) (by positivity)


private theorem rest_sub (hn : threshold ≤ N) :
    rest N ⊆ (V20.survivors N \ B76N06.rows N) \ rows N := by
  intro p h
  obtain ⟨hm,ho⟩ := mem_sdiff.mp h
  have hp := (mem_sdiff.mp hm).1
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨Article169.A76N10.subset_rows hn hp,fun h' ↦ ?_⟩,ho⟩
  exact (mem_Ico.mp (mem_filter.mp hp).2).2.not_ge (mem_Ico.mp (mem_filter.mp h').2).1

private theorem surv (hn : threshold ≤ N) : rest N ⊆ V20.survivors N :=
  (rest_sub hn).trans (sdiff_subset.trans sdiff_subset)

def transferRate (i : ℕ) := (5000/89:ℝ) * max 0 (Range52.edge (i+1) - 0.1165)

private theorem positive_count (hn : threshold ≤ N) (hp : p ∈ rest N)
    (hi : i ∈ V20.low N (N-p)) : 0 < countAt N p i := by
  rw [countAt,BN01.band_card (surv hn hp) ((rest_labels hp).2 i hi).2]
  exact List.count_pos_iff.mpr hi

theorem transfer_price (hn : threshold ≤ N) (hp : p ∈ A78N10.unpaid N \ rows N)
    (hi : i ∈ V20.low N (N-p)) : -A78N10.flow N p ≤ transferRate i := by
  have hr := gap_subset hn hp
  have hs := surv hn hr
  have hu := ((rest_labels hr).2 i hi).2
  obtain ⟨q,hq⟩ := card_pos.mp (positive_count hn hr hi)
  obtain ⟨hb,hd⟩ := mem_filter.mp hq
  have hq' := (mem_sdiff.mp (BL09.band_subset hn hu hb)).1
  have hq0 := (mem_filter.mp hq').2
  have hx : V04.size N q < Range52.edge (i+1) := by
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    rw [V04.size,div_lt_iff₀ (Real.log_pos hN),← Real.log_rpow (zero_lt_one.trans hN)]
    exact Real.log_lt_log (by exact_mod_cast hq0.pos) (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hq').1))
  have hmem : q ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq0,hd,(zero_lt_one.trans (mem_filter.mp hs).2.1).ne'⟩
  have hc : 0.2945 - V04.size N q ≤ Base57.cost N p :=
    (le_max_right _ _).trans (single_le_sum (f:=Base57.pay N) (fun _ _ ↦ le_max_left _ _) hmem)
  have ha := (mem_sdiff.mp (A78N10.unpaid_subset hn (mem_sdiff.mp hp).1)).1
  have hzero : Duo55.hits (V20.low N (N-p)) = 0 := Nat.eq_zero_of_not_pos
    (fun h ↦ (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,h⟩))
  rw [hits_eq hs] at hzero
  have hz : Unified77.side N p = 0 := by
    rw [Unified77.side,show countAt N p 1 = 0 by omega,show countAt N p 2 = 0 by omega]
    norm_num
  have hf : 0 ≤ Pair77.fee N p := by unfold Pair77.fee; positivity
  rw [A78N10.flow,A78N10.liveWeight,ite_eq_left ha,Pair77.weight,hz,Base57.score,transferRate]
  linarith only [hx,hc,hf,A78N10.debit_nonneg N p,le_max_right (0:ℝ) (Range52.edge (i+1) - 0.1165)]

def avoids (N : ℕ) (I : Finset ℕ) (p : ℕ) := ∀ i ∈ I, i ∉ V20.low N (N-p)

private theorem cut (hn : threshold ≤ N) (I : Finset ℕ) {S : Finset ℕ} (hs : S ⊆ rest N)
    (f : ℕ → ℝ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ p ∈ S, ∀ i ∈ V20.low N (N-p), f p ≤ w i) :
    (∑ p ∈ S, f p) ≤ (∑ p ∈ S with avoids N I p, f p) +
      ∑ i ∈ I, w i * J12a.bandCount N i := by
  simp only [Article169.A76N18.counts,mul_sum]
  rw [sum_comm (s:=I),sum_filter]
  have hb (p : ℕ) (i : ℕ) := mul_nonneg (hw i) (Nat.cast_nonneg (α:=ℝ) (countAt N p i))
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (hs.trans (surv hn)) (fun p _ _ ↦ sum_nonneg fun i _ ↦ hb p i)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  by_cases ha : avoids N I p
  · rw [ite_eq_left ha]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hb p i)
  rw [ite_eq_right ha,zero_add]
  unfold avoids at ha
  push Not at ha
  obtain ⟨i,hi,hm⟩ := ha
  have hc : (1:ℝ) ≤ countAt N p i := by exact_mod_cast (show 1 ≤ countAt N p i from positive_count hn (hs hp) hm)
  exact (h p hp i hm).trans ((le_mul_of_one_le_right (hw i) hc).trans
    (single_le_sum (fun j _ ↦ hb p j) hi))

def deductions (N : ℕ) := J07a.credit N + V17.saving N + B76N06.refund N +
  (∑ p ∈ ((V20.survivors N \ B76N06.rows N) \ rows N) \ rest N, B76N06.due N p) +
  R70A11.refund N + A76N20.negative N

def remaining (N : ℕ) (I : Finset ℕ) :=
  ∑ p ∈ rest N with avoids N I p, (U20.residual N (N-p) - B76N06.due N p)

def remainingGap (N : ℕ) (I : Finset ℕ) :=
  ∑ p ∈ A78N10.unpaid N \ rows N with avoids N I p, -A78N10.flow N p

theorem cut_tail (hn : threshold ≤ N) (I : Finset ℕ) :
    tail N + deductions N ≤ remaining N I + ∑ i ∈ I, labelRate i * J12a.bandCount N i := by
  have h := cut hn I (Subset.refl (rest N))
    (fun p ↦ U20.residual N (N-p) - B76N06.due N p) labelRate
    (fun i ↦ by unfold labelRate; positivity)
    (fun _ hp _ hi ↦ sub_le_iff_le_add'.mpr (label_price hp hi))
  unfold tail deductions unspent remaining
  rw [sum_sdiff_eq_sub (rest_sub hn)]
  rw [sum_sub_distrib] at h
  linarith only [h]

theorem cut_gap (hn : threshold ≤ N) (I : Finset ℕ) :
    gapTail N ≤ remainingGap N I + ∑ i ∈ I, transferRate i * J12a.bandCount N i :=
  cut hn I (gap_subset hn) (fun p ↦ -A78N10.flow N p) transferRate
    (fun i ↦ by unfold transferRate; positivity)
    (fun _ hp _ hi ↦ transfer_price hn hp hi)

/- Reuse the band comparison of A78N10.local_band, keeping the
error on the individual band until all sixteen weights have been summed. -/
private def localErr (N i : ℕ) := ∑ q ∈ J12a.band N i, excess N (R70A12.wide N) q

private theorem local_single (hn : threshold ≤ N) (he : Even N) {i : ℕ} (hi : i < 16) :
    J12a.bandCount N i ≤ (T09.X N * Q11.density (small N ordinary)) * (BE15.budget i:ℝ)
      + localErr N i := by
  have hs : J12a.band N i ⊆ G19.late N := filter_subset _ _
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (BE15.band_mass hn hi) hp) (le_refl (localErr N i)))
  unfold localErr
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


private theorem all_singles (hn : threshold ≤ N) (he : Even N) :
    singles N + (∑ i ∈ Ico 3 16, labelRate i * J12a.bandCount N i) ≤
      10.194525328599 * scale N + 14.8301887 * singleErr N := by
  have h0 : singles N = ∑ i ∈ range 3, labelRate i * J12a.bandCount N i := by
    norm_num [singles,sum_range_succ,labelRate,ticket,V20.debits,List.getD]
  rw [h0,sum_range_add_sum_Ico (fun i ↦ labelRate i * J12a.bandCount N i) (by decide : 3 ≤ 16)]
  have hc : (∑ i ∈ range 16, (ticket i:ℚ) / 10^7 * BE15.budget i) ≤
      10.194525328599 := by decide +kernel
  have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at hc'
  have hl : ∀ i ∈ range 16, ticket i ≤ 148301887 := by decide +kernel
  have ht : (∑ i ∈ range 16, localErr N i) ≤ singleErr N := by
    unfold localErr J12a.band singleErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hc' (scale_nn he))
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 14.8301887)))
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hn' : 0 ≤ labelRate i := by unfold labelRate; positivity
  have hu : labelRate i ≤ 14.8301887 := by
    have hr := (Nat.cast_le (α:=ℝ)).mpr (hl i hi)
    unfold labelRate
    push_cast at hr
    linarith only [hr]
  have hb : 0 ≤ localErr N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (mul_le_mul_of_nonneg_left (local_single hn he (mem_range.mp hi)) hn').trans ?_
  rw [mul_add]
  exact add_le_add (by unfold labelRate scale; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right hu hb)

theorem all_removed (N : ℕ) : remaining N (Ico 3 16) = 0 := by
  refine sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hr,ha⟩ := mem_filter.mp hp
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (rest_labels hr).1
  exact (ha i (mem_Ico.mpr ((rest_labels hr).2 i hi)) hi).elim

/-- Global marked estimate. No marked row sum remains on the right;
the off-diagonal count stays separate from the sieve errors. -/
theorem all_marked (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N - Ledger77.refund N + 18 * shortCount N +
      B76N10.refund N + deductions N ≤
    127.341448857 * H N + 18 * (OffDiagonal.count N:ℝ) +
      14.8301887 * singleErr N + 8.7169812 * pairErr N + 11.8867926 * tripleErr N := by
  have h := accounting hn
  unfold bill at h
  have ht : thirds N ≤ 0.025164090197377 * scale N + tripleErr N :=
    Article169.Next75A17.full hn he
  have hs : scale N ≤ 12.902339539813 * H N := R66A10.scale hn he
  linarith only [h,ht,hs,incidence hn,expand N,cut_tail hn (Ico 3 16),all_removed N,
    all_singles hn he,(pair_price hn he).1,P13.hpos (above hn)]

theorem all_net (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N - Ledger77.refund N - A77N10.bonus N + 18 * shortCount N +
      B76N10.refund N + deductions N ≤
    127.341448857 * H N + 18 * (OffDiagonal.count N:ℝ) + 11.8867926 * tripleErr N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold A77N10.bonus
  linarith only [all_marked hn he,hf,hp,hs,A77N10.window_nonneg N,R70A12.marked_le N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

private theorem local_band_cap (hn : threshold ≤ N) (he : Even N) (hi : i < 16)
    {b : ℚ} (h : BE15.budget i ≤ b) :
    J12a.bandCount N i ≤ (b:ℝ) * scale N + localErr N i := by
  rw [mul_comm]
  exact (local_single hn he hi).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr h) (scale_nn he)) le_rfl)

/-- The remaining signed rows avoid {0,1,2,3,8}. Both extra
bands share the singleton reserve in signed_count. -/
theorem signed_cut (hn : threshold ≤ N) (he : Even N) :
    1.598002710547571344026 * H N - 205.785496130000854427995 * totalErr N -
      remaining N {3,8} - remainingGap N {3,8} -
      28 * (OffDiagonal.count N:ℝ) + A78N10.credit N + (5000/89) * Pair77.rebate N +
      deductions N + 28 * shortCount N < 28 * (D b170 N:ℝ) := by
  have ht := cut_tail hn {3,8}
  have hg := cut_gap hn {3,8}
  norm_num [sum_insert,labelRate,ticket,V20.debits,List.getD,transferRate,Range52.edge,edges,
    max_def] at ht hg
  have h3 := local_band_cap hn he (by decide : 3 < 16) (b:=0.060449213152) (by decide +kernel)
  have h8 := local_band_cap hn he (by decide : 8 < 16) (b:=0.01594019405) (by decide +kernel)
  push_cast at h3 h8
  have hs : scale N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hx : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := signed_count hn he
  unfold signedBill at h
  have hb : (∑ i ∈ ({3,8}:Finset ℕ), localErr N i) ≤ singleErr N := by
    unfold localErr J12a.band singleErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at hb
  have he3 : 0 ≤ localErr N 3 := sum_nonneg fun _ _ ↦ abs_nonneg _
  have he8 : 0 ≤ localErr N 8 := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [h,h3,h8,ht,hg,hs,hx,hb,he3,he8,P13.hpos (above hn)]


/-- On the 18-unit route the level-eight group can also be
removed without increasing the total error coefficient. -/
theorem marked_cut (hn : threshold ≤ N) (he : Even N) :
    1.302298372490571334027 * H N - 57.442799500000754427995 * totalErr N -
      remaining N {8} - 18 * (OffDiagonal.count N:ℝ) + B76N10.refund N +
      deductions N + 18 * shortCount N < 18 * (D b170 N:ℝ) := by
  have ht := cut_tail hn {8}
  norm_num [labelRate,ticket,V20.debits,List.getD] at ht
  have h8 := band hn he (by decide : 8 < 16) (b:=0.01594019405) (by decide +kernel)
  push_cast at h8
  have hs : scale N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hx : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := net_upper hn he
  unfold bill at h
  linarith only [h,A78N06.marked hn he,ht,h8,hs,hx,hp,P13.hpos (above hn),
    A77N10.joint_error hn he,A77N10.partition N,A77N10.window_nonneg N,R70A12.marked_le N]


theorem deductions_nonneg (N : ℕ) : 0 ≤ deductions N := by
  have hd : 0 ≤ ∑ p ∈ ((V20.survivors N \ B76N06.rows N) \ rows N) \ rest N,
      B76N06.due N p := sum_nonneg fun _ _ ↦ by unfold B76N06.due; positivity
  unfold deductions
  linarith only [hd,J07a.credit_nonneg N,V17.saving_nonneg N,(B76N06.nonneg N).1,
    R70A11.refund_nonneg N,A76N20.negative_nonneg N]

/-- Absolute fallback at the stated threshold. This loses the signed
off-diagonal saving, so the group-specific estimates are preferable
when the remaining rows are estimated by another argument. -/
theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N + 3.1698113 * (Band59.short N).card +
      3.9622642 * (A76N18.short N).card ≤
    316.465231569673294712857842 * H N + 14.830188700000148301887 * totalErr N := by
  have ht := all_marked hn he
  unfold Ledger77.refund shortCount at ht
  have hl : ((Ledger77.lowerSide N).card:ℝ) ≤ (A76N18.short N).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [ht,hl,hp,hx,(A78N09.strict_improvement hn he).1,deductions_nonneg N,
    B76N10.refund_nonneg N,A77N10.joint_error hn he,A77N10.partition N,
    A77N10.window_nonneg N,R70A12.marked_le N]
#print axioms absolute
#print axioms marked_upper
#print axioms marked
#print axioms gap_upper
#print axioms signed_upper
#print axioms signed_count
#print axioms all_marked
#print axioms all_net
#print axioms signed_cut
#print axioms marked_cut
end Article169.A79N10
