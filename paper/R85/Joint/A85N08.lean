import Close84

/-! Return the unused cap of every clean row outside the live set.
The two short classes in Ledger77 are paid only once. The new refund is
also measurable as a difference of singleton sums, without counting D. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.A85N08
open Finset Sift Tables Charge55 Real
open Ledger77 (lowerSide)
open private Article169.Ledger77.high Article169.Ledger77.good Article169.Ledger77.rest
  Article169.Ledger77.row Article169.Ledger77.count Article169.Ledger77.upper from Ledger77
variable {N p i : ℕ}
local notation "high77" => Article169.Ledger77.high
local notation "good77" => Article169.Ledger77.good
local notation "rest77" => Article169.Ledger77.rest

def fresh (N : ℕ) := Base57.clean N \ (Band59.short N ∪ A76N18.short N)
def inactive (N : ℕ) := fresh N \ Angle.live N
def gap (N p : ℕ) := 18 - V17.positive N (N-p)
def credit (N : ℕ) := ∑ p ∈ inactive N, gap N p

private theorem clean_data (hp : p ∈ fresh N) :
    p ∈ Base57.clean N ∧ p ∈ V20.survivors N ∧ p ∈ pool N ∧ rough N (N-p) := by
  have hc := (mem_sdiff.mp hp).1
  have hs := (mem_inter.mp hc).1
  exact ⟨hc,hs,mem_filter.mp hs⟩

theorem two (hp : p ∈ inactive N) : Two (N-p) := by
  obtain ⟨hc,_,_,hr⟩ := clean_data (mem_sdiff.mp hp).1
  by_contra h
  exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_inter.mp hc).2,hr,h⟩)

theorem gap_nn (hp : p ∈ inactive N) : 0 ≤ gap N p :=
  sub_nonneg.mpr (max_le (Tables.cap N _ (two hp)) (by norm_num))

theorem credit_nn (N : ℕ) : 0 ≤ credit N :=
  sum_nonneg fun _ hp ↦ gap_nn hp

private theorem row (hn : threshold ≤ N) (hp : p ∈ pool N) :
    V17.positive N (N-p) +
      14.8301887 * (if p ∈ Band59.short N then (1:ℝ) else 0) +
      13.245283 * (if p ∈ A76N18.short N then (1:ℝ) else 0) +
      0.7924528 * (if p ∈ lowerSide N then (1:ℝ) else 0) +
      (if p ∈ inactive N then gap N p else 0) ≤
    (if p ∈ Angle.live N then V17.positive N (N-p) else 0) +
      18 * (if p ∈ good77 N then (1:ℝ) else 0) +
      18 * (if p ∈ high77 N then (1:ℝ) else 0) +
      10^7 * (if p ∈ rest77 N then (1:ℝ) else 0) := by
  by_cases h : p ∈ inactive N
  · obtain ⟨hf,hf'⟩ := mem_sdiff.mp h
    obtain ⟨hc,hs,_,_⟩ := clean_data hf
    have ha : p ∉ Band59.short N := fun ha ↦ (mem_sdiff.mp hf).2 (mem_union_left _ ha)
    have hb : p ∉ A76N18.short N := fun hb ↦ (mem_sdiff.mp hf).2 (mem_union_right _ hb)
    have hl : p ∉ lowerSide N := fun hl ↦ hb (mem_filter.mp hl).1
    have hr : p ∉ rest77 N := fun hr ↦ (mem_sdiff.mp hr).2 hc
    rw [ite_eq_right ha,ite_eq_right hb,ite_eq_right hl,ite_eq_left h,ite_eq_right hf',
      ite_eq_right hr,gap]
    by_cases ht : Fits b170 (N-p)
    · have hg : p ∈ good77 N := mem_filter.mpr ⟨(mem_filter.mp hp).1,ht⟩
      rw [ite_eq_left hg]
      split <;> linarith
    have hh : p ∈ high77 N := mem_filter.mpr ⟨hc,BG05.obstruction hn hc (two h) ht⟩
    rw [ite_eq_left hh]
    split <;> linarith
  rw [ite_eq_right h,add_zero]
  exact Article169.Ledger77.row hn hp

def net (N : ℕ) := Close83.rowBill N - credit N

theorem account (hn : threshold ≤ N) :
    Budget64.S N - net N - 2 * (H N / 10^143) ≤ 18 * (D b170 N:ℝ) := by
  have ha : Band59.short N ⊆ pool N := fun _ hp ↦
    (mem_filter.mp (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1
  have hb : A76N18.short N ⊆ pool N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1).1).1
  have hc : lowerSide N ⊆ pool N := (filter_subset _ _).trans hb
  have h := sum_le_sum (fun _ hp ↦ row hn hp)
  simp only [sum_add_distrib,← mul_sum,Article169.Ledger77.count ha,Article169.Ledger77.count hb,Article169.Ledger77.count hc] at h
  have sub : inactive N ⊆ pool N := fun _ hp ↦ (clean_data (mem_sdiff.mp hp).1).2.2.1
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at h
  have hl : (∑ p ∈ pool N, if p ∈ Angle.live N then V17.positive N (N-p) else 0) ≤
      ∑ p ∈ Angle.live N, V17.positive N (N-p) := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
      (fun _ _ _ ↦ le_max_right _ _)
  have hh := (Article169.Ledger77.upper (N:=N) (high77 N)).trans (Nat.cast_le.mpr (BG05.high_count N))
  have hg : (∑ p ∈ pool N, if p ∈ good77 N then (1:ℝ) else 0) ≤ (D b170 N:ℝ) := Article169.Ledger77.upper _
  have hr := (Article169.Ledger77.upper (N:=N) (rest77 N)).trans (BN09.exceptional_card hn)
  unfold net credit Close83.rowBill Ledger77.refund Pool76.bill Sharp54.bill
  linarith only [h,hl,hh,hg,hr,A76N20.clipped_identity N,V17.total_eq hn]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    Close84.limit N < net N + 18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hs := Sieve84.signed hn he
  unfold Close84.limit
  unfold Sieve84.main at hs
  linarith only [hs,account hn]

#print axioms credit_nn
#print axioms account
#print axioms margin

section Singles
/-- The only rows with new positive credit have exactly one label.
The large-complement cutoff rules out a product of two low primes. -/
theorem few (hn : threshold ≤ N) (hp : p ∈ inactive N) :
    (V20.low N (N-p)).length ≤ 1 := by
  obtain ⟨hc,_,_,hr⟩ := clean_data (mem_sdiff.mp hp).1
  by_contra! hl
  have hcut := F05.two_lt_cut hn (two hp) hl
  rw [Cut.z,Nat.lt_ceil] at hcut
  exact (Exceptions.conditions (mem_inter.mp hc).2 hr).2.2.2.1.not_ge
    (hcut.trans (F05.pow_lt_tiny hn)).le

def singles (N i : ℕ) := (fresh N).filter fun p ↦ V20.low N (N-p) = [i]
def missed (N i : ℕ) : ℝ :=
  ((singles N i).card:ℝ) - ((singles N i ∩ Angle.live N).card:ℝ)

theorem missed_eq (N i : ℕ) :
    missed N i = (((inactive N).filter fun p ↦ V20.low N (N-p) = [i]).card:ℝ) := by
  have e : (inactive N).filter (fun p ↦ V20.low N (N-p) = [i]) =
      singles N i \ (singles N i ∩ Angle.live N) := by
    ext p
    simp only [inactive,singles,mem_filter,mem_sdiff,mem_inter]
    tauto
  rw [e,card_sdiff_of_subset inter_subset_left,Nat.cast_sub (card_le_card inter_subset_left)]
  rfl

theorem missed_nn (N i : ℕ) : 0 ≤ missed N i := by rw [missed_eq]; positivity

private theorem price_row (hn : threshold ≤ N) (hp : p ∈ inactive N) :
    gap N p = ∑ i ∈ range 16, if V20.low N (N-p) = [i] then V20.debit i else 0 := by
  have hr := (clean_data (mem_sdiff.mp hp).1).2.2.2
  have hh := few hn hp
  match h : V20.low N (N-p) with
  | [] =>
    simp [gap,V17.positive,F06.W_nil hr h]
  | [i] =>
    have hl : i < 16 := of_decide_eq_true (List.mem_filter.mp
      (show i ∈ V20.low N (N-p) by simp [h])).2
    have hu : 0 ≤ 18 - V20.debit i := by linarith only [(V20.debit_bounds i).2]
    rw [gap,V17.positive,F06.W_single hr h,max_eq_left hu,sub_sub_cancel]
    simp [hl]
  | _ :: _ :: _ => simp [h] at hh

theorem credit_exact (hn : threshold ≤ N) :
    credit N = ∑ i ∈ range 16, V20.debit i * missed N i := by
  unfold credit
  rw [sum_congr rfl (fun _ hp ↦ price_row hn hp),sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,missed_eq]

/-- This lower bound does not require recognizing a two-prime product. -/
theorem credit_floor (hn : threshold ≤ N) :
    3.1698113 * (∑ i ∈ range 16, missed N i) ≤ credit N := by
  rw [credit_exact hn,mul_sum]
  refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (missed_nn N i)
  have hi' := mem_range.mp hi
  interval_cases i <;> norm_num [V20.debit,V20.debits,List.getD]

#print axioms credit_exact
#print axioms credit_floor
end Singles

section Bill
open B76N17 (singleErr)
open Next75A17 (pairErr tripleErr pureErr)
open private Article169.A81N06.bill from A81N06

def reserve (N : ℕ) := A78N06.common N + A79N06.Reserve.returned N + A80N06.Reserve.returned N
def late (N : ℕ) := A78N06.upperSaving N + A79N06.rowCredit N + A80N06.cellCredit N + A78N06.rankSaving N
def delta (N : ℕ) := 0.61860773480281 * H N + A81N06.saved N - A81N06.Split.allocated N
def emptyCost (N : ℕ) := 18 * ((A76N10.emptyRows N).card : ℝ) + B76N10.refund N
def highCost (N : ℕ) := 5.624018015697002141363 * H N +
  5.051954500000050519545 * A77N10.restErr N + reserve N - late N - max 0 (delta N)

/-- Choose the cheaper high-rank settlement independently of the early rows. -/
theorem to_marked (hn : threshold ≤ N) (he : Even N) :
    Close83.rowBill N ≤ Sieve76.marked N - Ledger77.refund N + emptyCost N + highCost N := by
  have h := A80N06.bill hn he
  have h' := Article169.A81N06.bill hn he
  rw [B76N06.low,A76N10.split_low] at h h'
  unfold Close83.rowBill Pool76.bill Sieve76.marked highCost reserve late emptyCost
  rcases max_choice (0:ℝ) (delta N) with e|e
  · rw [e]
    linarith only [h]
  · rw [e]
    unfold delta
    linarith only [h']

#print axioms to_marked

open BQ16 Fine66
open A80N06.Reserve (quoteRow pad payment)
open A79N10 (earlyNet shortCount rows_sub)
open private Article169.A79N10.coupon Article169.A79N10.one Article169.A79N10.price
  Article169.A79N10.anchor_sub Article169.A79N10.side_sub Article169.A79N10.scale from A79N10
open private Article169.A80N06.Early.spent Article169.A80N06.Early.ticket
  Article169.A80N06.Early.pairs Article169.A80N06.Early.incidence
  Article169.A80N06.Early.losses Article169.A80N06.Early.pair_price
  Article169.A80N06.Early.bridge Article169.A80N06.Early.side Article169.A80N06.Early.anchor from A80N06
open private Article169.A76N18.counts from A76N18
open private Article169.Ledger77.apart from Ledger77
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri10_local
  Article169.Side75A17.cube1_local Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
open private Article169.A81N06.Split.expand from A81N06
open private Article169.B81N10.expand from B81N10

/-- The difference between the padded cubic charge and the coupon,
measured on each row before summation. -/
def residue (s : List ℕ) : ℝ :=
  (quoteRow (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) : ℝ) / 10^7 +
  (pad (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) : ℝ) / 10^7 -
  Article169.A80N06.Early.ticket s

def surplus (N : ℕ) := ∑ p ∈ V20.survivors N, residue (V20.low N (N-p))

theorem residue_nn (s : List ℕ) : 0 ≤ residue s :=
  sub_nonneg.mpr (Article169.A80N06.Early.bridge s)

theorem surplus_nn (N : ℕ) : 0 ≤ surplus N := sum_nonneg fun _ _ ↦ residue_nn _

private theorem expand_exact (hn : threshold ≤ N) :
    Article169.A80N06.Early.spent N + surplus N =
    A79N10.singles N - Article169.A80N06.Early.pairs N + 3.899034 * A79N10.thirds N +
      2.1107525 * BQ14.sideTriples N + 5.6103996 * Base58.triples N +
      6.4025939 * tri N 1 0 + 5.0579735 * cube N 1 + 7.1953057 * tri N 2 0 +
      0.4380627 * tri N 2 1 + payment N := by
  unfold surplus Article169.A80N06.Early.spent A79N10.singles Article169.A80N06.Early.pairs A79N10.thirds BQ16.diag cross
  simp only [Article169.A76N18.counts,BQ14.sideTriples,Base58.triples,tri,cube,payment,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [Base60.b,Base60.h,Base60.a,countAt,BN01.card hn hp,
    BN01.band_card hp (by decide : 0 < 16),BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  unfold residue quoteRow Article169.A79N10.one
  push_cast
  ring

theorem surplus_dominates (hn : threshold ≤ N) :
    max (A81N06.Split.allocated N + A81N06.Split.boost N - A81N06.Split.outside N)
      (B81N10.premium N + B81N10.spare N - B81N10.outside N) ≤ surplus N := by
  apply max_le
  · linarith only [expand_exact hn, Article169.A81N06.Split.expand hn]
  · linarith only [expand_exact hn, Article169.B81N10.expand hn]

#print axioms surplus_dominates

/-- No coupon is needed outside the early rows and the two short classes. -/
def unclaimed (N : ℕ) :=
  V20.survivors N \ (A79N10.rows N ∪ (Band59.short N ∪ A76N18.short N))

def unredeemed (N : ℕ) :=
  ∑ p ∈ unclaimed N, Article169.A80N06.Early.ticket (V20.low N (N-p))

def change (N : ℕ) :=
  ∑ p ∈ A79N10.rows N, (B76N06.due N p +
    Article169.A80N06.Early.ticket (V20.low N (N-p)) - U20.residual N (N-p))

theorem unredeemed_nn (N : ℕ) : 0 ≤ unredeemed N := by
  refine sum_nonneg fun _ _ ↦ ?_
  unfold Article169.A80N06.Early.ticket
  positivity

theorem change_nn (N : ℕ) : 0 ≤ change N :=
  sum_nonneg fun _ hp ↦ sub_nonneg.mpr (Article169.A79N10.price hp)

theorem incidence_exact (hn : threshold ≤ N) :
    earlyNet N + 18 * shortCount N - Ledger77.refund N + change N + unredeemed N =
      Article169.A80N06.Early.spent N := by
  let f := fun p ↦ Article169.A80N06.Early.ticket (V20.low N (N-p))
  have hr : earlyNet N + change N = ∑ p ∈ A79N10.rows N, f p := by
    unfold earlyNet change
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    dsimp only [f]
    ring
  have ha : (∑ p ∈ Band59.short N, f p) = (Band59.short N).card * (3.1698113:ℝ) := by
    rw [sum_congr rfl (fun p hp ↦ Article169.A80N06.Early.anchor hn hp),sum_const,nsmul_eq_mul]
  have hb : (∑ p ∈ A76N18.short N, f p) =
      (A76N18.short N).card * (4.754717:ℝ) - (Ledger77.lowerSide N).card * (0.7924528:ℝ) := by
    rw [sum_congr rfl (fun p hp ↦ Article169.A80N06.Early.side hn hp),sum_sub_distrib,← sum_filter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    rfl
  have hd : Disjoint (A79N10.rows N) (Band59.short N ∪ A76N18.short N) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have hs : p ∈ A76N10.smallRanks N := (mem_sdiff.mp (mem_filter.mp hp).1).1
    obtain ⟨_,hk⟩ := mem_filter.mp hs
    have hl := (mem_Ico.mp hk).1
    exact hl.not_gt ((mem_union.mp hq).elim (fun h ↦ (mem_filter.mp h).2)
      (fun h ↦ (mem_filter.mp h).2))
  have hs : A79N10.rows N ∪ (Band59.short N ∪ A76N18.short N) ⊆ V20.survivors N :=
    union_subset ((rows_sub hn).trans sdiff_subset)
      (union_subset (Article169.A79N10.anchor_sub N) (Article169.A79N10.side_sub N))
  have ht : unredeemed N = Article169.A80N06.Early.spent N -
      ∑ p ∈ A79N10.rows N ∪ (Band59.short N ∪ A76N18.short N), f p :=
    sum_sdiff_eq_sub hs
  rw [sum_union hd,sum_union (Article169.Ledger77.apart N),ha,hb] at ht
  unfold shortCount Ledger77.refund
  linarith only [ht,hr]

def earlySaving (N : ℕ) := surplus N + unredeemed N + change N

theorem earlySaving_nn (N : ℕ) : 0 ≤ earlySaving N :=
  add_nonneg (add_nonneg (surplus_nn N) (unredeemed_nn N)) (change_nn N)

theorem early (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N - Ledger77.refund N + 18 * shortCount N + A80N06.Early.bandSlack N +
      earlySaving N + 12.6792452 * A78N17.plus00 N + 3.899034 * A78N06.tripleSlack N +
      5.6103996 * (Next75A17.cap N - Base58.triples N + pureErr N) ≤
    A79N10.bill N + payment N + 16.57346727969160 * H N +
      11.8867925 * singleErr N + 7.9245284 * pairErr N +
      11.0943397 * tripleErr N - 1.5849061 * pureErr N := by
  have hp := Article169.A80N06.Early.pair_price hn he
  have hx := expand_exact hn
  unfold Article169.A79N10.scale at hp
  unfold A79N10.thirds at hx
  unfold A78N06.tripleSlack Next75A17.cap A80N06.Early.bandSlack earlySaving
  linarith only [A79N10.accounting hn,incidence_exact hn,hx,hp,Article169.A80N06.Early.losses N,
    Article169.Side75A17.side_explicit_local hn he,Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he,Article169.Side75A17.tri20_local hn he,
    Article169.Side75A17.tri21_local hn he,R66A10.scale hn he,P13.hpos (above hn)]

#print axioms incidence_exact
#print axioms early

open private Article169.B81N19.pooled from B81N19
open private Article169.A81N10.pooled from A81N10
open private Article169.A80N10.balance_raw from A80N10

def book (N : ℕ) := min (B81N10.cost N) (B81N19.book N) + B81N19.remain N
def benefit (N : ℕ) :=
  A80N10.reimburse N + A81N10.excess N + 18 * A81N19.survivors N

theorem raw_book (hn : threshold ≤ N) (he : Even N) :
    A79N10.bill N + benefit N ≤ book N + ∑ p ∈ V20.survivors N, A80N10.toll N p := by
  have hj := le_min (B81N10.joint hn he) (B81N19.joint hn he)
  unfold book benefit A80N10.reimburse
  linarith only [hj,Article169.A80N10.balance_raw hn,B81N19.settlement hn he]

#print axioms raw_book

/-- Slacks left by the empty rows and the pooled singleton tariff. -/
def unusedEmpty (N : ℕ) :=
  32.63069524345 * H N + 12.46922720963 * A77N10.windowErr N - emptyCost N

def unusedBands (N : ℕ) :=
  0.447640256378001 * (12.902339539813 * H N) + 8.7169811 * singleErr N -
    (A79N10.singles N + (∑ p ∈ V20.survivors N, A80N10.toll N p) -
      1.682772348888859 * (T09.X N * Q11.density (small N ordinary)))

theorem empty_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ unusedEmpty N :=
  sub_nonneg.mpr (A77N10.empty_local hn he)

theorem bands_floor (hn : threshold ≤ N) (he : Even N) :
    max 0 (8.7169811 * J12a.bandCount N 9 - 1.962562494173457805191317 * H N)
      ≤ unusedBands N := by
  have hc := Article169.B81N19.pooled hn he
  have hd := Article169.A81N10.pooled hn he
  unfold Article169.A79N10.scale at hc hd
  unfold unusedBands
  apply max_le
  · linarith only [hc,R66A10.scale hn he]
  · linarith only [hd,R66A10.scale hn he]

def fees (N : ℕ) :=
  5.051954500000050519545 * A77N10.restErr N + 12.46922720963 * A77N10.windowErr N +
  8.7169811 * singleErr N + 7.9245284 * pairErr N + 11.0943397 * tripleErr N

def hold (N : ℕ) :=
  late N + max 0 (delta N) + earlySaving N + benefit N + unusedEmpty N + unusedBands N +
  18 * shortCount N + 12.6792452 * A78N17.plus00 N + 3.899034 * A78N06.tripleSlack N +
  5.6103996 * (Next75A17.cap N - Base58.triples N + pureErr N) + 1.5849061 * pureErr N

theorem rowBill_upper (hn : threshold ≤ N) (he : Even N) :
    Pool76.bill N - Ledger77.refund N + hold N ≤
    60.603787118316512901879853813 * H N + fees N + reserve N + payment N + book N := by
  have hm := to_marked hn he
  have ha := early hn he
  unfold A80N06.Early.bandSlack at ha
  unfold Close83.rowBill highCost at hm
  unfold fees hold unusedEmpty unusedBands
  linarith only [hm,ha,raw_book hn he]

/-- The error on the window is disjoint from the three early error classes. -/
theorem fees_upper (hn : threshold ≤ N) (he : Even N) :
    fees N + 3.677066990370161462942 * A77N10.windowErr N +
      2.3773586 * singleErr N + 3.1698113 * pairErr N ≤
    16.146294200000161462942 * R70A12.markedErr N := by
  unfold fees
  linarith only [A77N10.joint_error hn he,A77N10.partition N]

theorem residual (hn : threshold ≤ N) (he : Even N) :
    5.979870888424077098120146187 * H N + 66.587100635461 * (H N / log N) +
    Sieve84.saved N + credit N + hold N - 2 * (H N / 10^143) -
    (fees N + reserve N + payment N + book N) <
    18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hm := margin hn he
  unfold Close84.limit net Close83.rowBill at hm
  linarith only [hm,rowBill_upper hn he]

#print axioms bands_floor
#print axioms fees_upper
#print axioms rowBill_upper
#print axioms residual

/-- The actual unused coupon and tariff jointly recover both choices of
the R83 mixed bound. The second choice uses the slack of the same scale. -/
def mixedReturn (N : ℕ) :=
  surplus N + unusedBands N + 9.5094336 * B81N10.extraErr N - Merge83.uplift N -
  (B81N19.front N - 2.298464410981512618120146187 * H N)

theorem mixedReturn_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ mixedReturn N := by
  have hc := Article169.B81N19.pooled hn he
  have hd := Article169.A81N10.pooled hn he
  have hs := (le_max_right _ _).trans (surplus_dominates hn)
  unfold Article169.A79N10.scale at hc hd
  unfold mixedReturn unusedBands Merge83.uplift B81N19.front
  simp only [max_def]
  split_ifs <;> linarith only [hs,hc,hd,Merge83.lower8 hn he,Merge83.transfer8 N,R66A10.scale hn he]

def errorReturn (N : ℕ) :=
  14.561388100000145613881 * (totalErr N - A77N10.restErr N) +
  9.5094336 * (1.00000000000001 * A77N10.restErr N -
    (singleErr N + ((pairErr N + B81N10.extraErr N) + tripleErr N)))

theorem errorReturn_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ errorReturn N := by
  unfold errorReturn
  linarith only [A77N10.partition N,A77N10.window_nonneg N,R70A12.marked_le N,
    B81N10.joint_error hn he]

def jointBase (N : ℕ) :=
  62.90225152929802553 * (H N + 0.999999999999 * (H N / Real.log N)) +
      5.3207547 * Third58.refund N + 28.8436751 * pairErr N + 25.6738637 * singleErr N +
      40.504052400000405040524 * A77N10.windowErr N -
      18.00000000000018 * totalErr N - 22.504052400000405040524 * R70A12.markedErr N +
      A78N06.pairSaving N + 4.709434 * A78N06.tripleSlack N + A78N06.splitSaving N +
      21.0283466 * A78N17.plus00 N + A79N17.singleCredit N + A80N06.tripleCredit N

def switch (N : ℕ) := max 0 (Close84.limit N + 0.000061906644 * H N +
  2 * (H N / 10^143) - reserve N - payment N - jointBase N)

theorem joint_floor (hn : threshold ≤ N) (he : Even N) :
    jointBase N + reserve N + payment N + switch N ≤ Budget64.S N := by
  unfold switch
  rw [← le_sub_iff_add_le',max_le_iff]
  constructor
  · unfold jointBase reserve
    linarith only [A80N06.joint hn he]
  · have h := Sieve84.signed hn he
    unfold Close84.limit
    unfold Sieve84.main at h
    linarith only [h]

/-- All terms here are additional to the R83 comparison. -/
def extra (N : ℕ) :=
  credit N + unredeemed N + change N + max 0 (delta N) + unusedEmpty N +
    mixedReturn N + errorReturn N + switch N

theorem extra_floor (hn : threshold ≤ N) (he : Even N) :
    credit N + unredeemed N + change N + max 0 (delta N) ≤ extra N := by
  unfold extra
  linarith only [empty_nn hn he,mixedReturn_nn hn he,errorReturn_nn hn he,
    show 0 ≤ switch N from le_max_left _ _]

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N := by
  linarith only [extra_floor hn he,credit_nn N,unredeemed_nn N,change_nn N,
    le_max_left (0:ℝ) (delta N)]

open private Article169.A78N06.log_upper from A78N06

theorem marked_margin (hn : threshold ≤ N) (he : Even N) :
    Close83.markedLimit N - Close82.markedCost N + extra N <
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hc := account hn
  have hb := rowBill_upper hn he
  have hj := joint_floor hn he
  unfold net Close83.rowBill at hc
  unfold hold late benefit book earlySaving fees at hb
  unfold jointBase at hj
  unfold Close83.markedLimit Close82.markedLimit Close82.markedCost
    A80N06.Early.gain A78N06.saving A77N10.bonus extra mixedReturn errorReturn
  linarith only [hc,hb,hj,P13.hpos (above hn),Article169.A78N06.log_upper hn]

#print axioms extra_nn
#print axioms marked_margin

/- Extract the refund directly from incidence, without a singleton condition
on either the original band or the live part. -/
open private Article169.Exchange77.single from Exchange77
open private Article169.BN16.length_le from Route58.N16

def liveCount (N i : ℕ) :=
  ∑ p ∈ V20.survivors N ∩ Angle.live N, (countAt N p i:ℝ)

def discarded (N : ℕ) := (V20.survivors N \ Base57.clean N) \ Angle.live N
def discardedCount (N i : ℕ) := ∑ p ∈ discarded N, (countAt N p i:ℝ)

private theorem short_zero (hn : threshold ≤ N) (hi : 3 ≤ i)
    (hp : p ∈ Band59.short N ∪ A76N18.short N) :
    (V20.low N (N-p)).count i = 0 := by
  rcases mem_union.mp hp with ha|ha
  · obtain ⟨r,q,hr,hq,h,_,_,hl,hb,_⟩ := Band59.structure_short hn ha
    obtain ⟨hs,hu⟩ := Article169.Exchange77.single hr hq h
      (by linarith only [hl]) (by linarith only [hb])
    rw [hs]
    have hne := ne_of_lt (lt_of_le_of_lt hu hi)
    simp [hne]
  · obtain ⟨r,q,hr,hq,h,_,_,hl,hb,_⟩ := A76N18.structure_short hn ha
    obtain ⟨hs,hu⟩ := Article169.Exchange77.single hr hq h hl (by linarith only [hb])
    rw [hs]
    have hne := ne_of_lt (lt_of_le_of_lt hu hi)
    simp [hne]

theorem band_identity (hn : threshold ≤ N) (hi : i ∈ Ico 3 16) :
    J12a.bandCount N i = liveCount N i + missed N i + discardedCount N i := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  let s := (inactive N).filter fun p ↦ V20.low N (N-p) = [i]
  have hs : s ⊆ V20.survivors N := fun _ hp ↦
    (clean_data (mem_sdiff.mp (mem_filter.mp hp).1).1).2.1
  have hd : discarded N ⊆ V20.survivors N := sdiff_subset.trans sdiff_subset
  have aux {t : Finset ℕ} (ht : t ⊆ V20.survivors N) (f : ℕ → ℝ) :
      (∑ p ∈ t, f p) = ∑ p ∈ V20.survivors N, if p ∈ t then f p else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
  rw [Article169.A76N18.counts,missed_eq]
  change _ = liveCount N i + (s.card:ℝ) + discardedCount N i
  have hcard : (s.card:ℝ) = ∑ _p ∈ s, (1:ℝ) := by simp
  unfold liveCount discardedCount
  rw [hcard,aux inter_subset_left,aux hs,aux hd,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases h : p ∈ Angle.live N
  · simp [hp,h,s,inactive,discarded]
  by_cases hc : p ∈ Base57.clean N
  · by_cases ha : p ∈ Band59.short N ∪ A76N18.short N
    · have hx : p ∉ fresh N := fun hx ↦ (mem_sdiff.mp hx).2 ha
      rw [countAt,BN01.band_card hp hu,short_zero hn hl ha]
      simp [s,inactive,discarded,h,hx,hc]
    have ht : p ∈ inactive N := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hc,ha⟩,h⟩
    have he := few hn ht
    rw [countAt,BN01.band_card hp hu]
    simp only [s,mem_filter,ht,true_and]
    match eq : V20.low N (N-p) with
    | [] => simp [h,hc,discarded]
    | [j] =>
      by_cases hij : i = j
      · subst j
        simp [h,hc,discarded]
      · simp [h,hc,discarded,Ne.symm hij]
    | _ :: _ :: _ => simp [eq] at he
  · simp [s,inactive,fresh,hc,h,discarded,hp]

theorem discarded_upper (hn : threshold ≤ N) (hi : i < 16) :
    discardedCount N i ≤ 22 * (H N / 10^150) := by
  have hc : ((discarded N).card:ℝ) ≤ 2 * (H N / 10^150) :=
    le_trans (Nat.cast_le.mpr (card_le_card sdiff_subset)) (BN09.exceptional_card hn)
  have hb : discardedCount N i ≤ ∑ _p ∈ discarded N, (11:ℝ) := by
    refine sum_le_sum fun p hp ↦ ?_
    have hs := (mem_sdiff.mp (mem_sdiff.mp hp).1).1
    rw [countAt,BN01.band_card hs hi]
    exact_mod_cast (List.count_le_length (l:=V20.low N (N-p)) (a:=i)).trans
      (Article169.BN16.length_le hs)
  rw [sum_const,nsmul_eq_mul] at hb
  linarith only [hb,hc]

#print axioms band_identity
#print axioms discarded_upper

/-- A lower certificate computed solely from ordinary band incidences.
Each of the thirteen differences can be truncated independently. -/
def recovery (N : ℕ) :=
  ∑ i ∈ Ico 3 16, V20.debit i *
    max 0 (J12a.bandCount N i - liveCount N i - 22 * (H N / 10^150))

theorem recovery_le (hn : threshold ≤ N) : recovery N ≤ credit N := by
  have hd (i : ℕ) : 0 ≤ V20.debit i := by unfold V20.debit; positivity
  have hs : Ico 3 16 ⊆ range (16:ℕ) := fun _ hi ↦ mem_range.mpr (mem_Ico.mp hi).2
  rw [credit_exact hn]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    fun j _ _ ↦ mul_nonneg (hd j) (missed_nn N j))
  refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (max_le (missed_nn N i) ?_) (hd i)
  linarith only [band_identity hn hi, discarded_upper hn (mem_Ico.mp hi).2]

theorem recovery_margin (hn : threshold ≤ N) (he : Even N) :
    Close83.markedLimit N - Close82.markedCost N + recovery N +
      unredeemed N + change N + max 0 (delta N) <
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [marked_margin hn he, extra_floor hn he, recovery_le hn]

#print axioms recovery_le
#print axioms recovery_margin
end Bill
end Article169.A85N08

