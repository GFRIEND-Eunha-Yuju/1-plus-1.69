import Close80

/-! Closed-form pricing of level three jointly with the high mixed tariff.
No new pair distribution estimate is used. The amount shifted on a
survivor is paid either by the unused signed early price or by an
occurrence of level three outside the residual rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 210000000
open scoped Classical
namespace Article169.A81N06
open Finset Real Sift Tables Book52 Angle Pricing Charge55 BQ16
open Next75A17 (pairErr tripleErr pureErr)
open B76N17 (singleErr)
open A79N10 (rest remaining avoids shortCount deductions)
open A80N06 (cellCredit mixedError tripleCredit)
open A80N06.Early (gain bandSlack)
open A78N06 (common tripleSlack upperSaving rankSaving room oneErr)
open A79N06 (rowCredit pricedErr)
open Fine66 (tri cube)
open private Article169.A79N10.coupon Article169.A79N10.one Article169.A79N10.surv
  Article169.A79N10.positive_count Article169.A79N10.local_single
  Article169.A79N10.localErr Article169.A79N10.ticket Article169.A79N10.scale Article169.A79N10.scale_nn from A79N10
open private Article169.BQ16.hits Article169.BQ16.keys from Route60.Q16
open private Article169.A80N06.Early.spent Article169.A80N06.Early.ticket
  Article169.A80N06.Early.pairs Article169.A80N06.Early.incidence
  Article169.A80N06.Early.losses Article169.A80N06.Early.pair_price
  Article169.A80N06.limits Article169.A80N06.net Article169.A80N06.reprice from A80N06
open private Article169.A76N18.counts from A76N18
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri10_local
  Article169.Side75A17.cube1_local Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
variable {N p i j : ℕ}

namespace Split
open A80N06.Reserve (quoteRow pad payment)

private theorem table : ∀ z x y : Fin 12, ∀ m : Fin 8,
    100*z.val + 120*x.val + 137*y.val + 154*m.val ≤ 1148 →
    let e := z.val + x.val + y.val
    (if e = 1 then (Article169.A79N10.one z.val x.val y.val:ℤ) else 0) +
      (19433962 * (z.val:ℤ) + 12955974 * (x.val:ℤ) + 10796645 * (y.val:ℤ)) * m.val ≤
    quoteRow e z.val x.val y.val + pad e z.val x.val y.val + 58301887 * (m.val:ℤ) := by
  decide +kernel

private theorem mass (s : List ℕ) :
    100 * s.count 0 + 120 * s.count 1 + 137 * s.count 2 + 154 * (s.count 3 + (s.count 4 + s.count 5 + s.count 6 + s.count 7)) ≤ (s.map X08.pr).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rcases i with _|(_|(_|(_|(_|(_|(_|(_|i)))))))
    · simp [show X08.pr 0 = 100 by rfl]; omega
    · simp [show X08.pr 1 = 120 by rfl]; omega
    · simp [show X08.pr 2 = 137 by rfl]; omega
    · simp [show X08.pr 3 = 154 by rfl]; omega
    · have h : 154 ≤ X08.pr 4 := by decide
      simp only [List.count_cons,List.map_cons,List.sum_cons]
      simp
      omega
    · have h : 154 ≤ X08.pr 5 := by decide
      simp only [List.count_cons,List.map_cons,List.sum_cons]
      simp
      omega
    · have h : 154 ≤ X08.pr 6 := by decide
      simp only [List.count_cons,List.map_cons,List.sum_cons]
      simp
      omega
    · have h : 154 ≤ X08.pr 7 := by decide
      simp only [List.count_cons,List.map_cons,List.sum_cons]
      simp
      omega
    · simp only [List.count_cons,List.map_cons,List.sum_cons]
      simp
      omega

/-- The positive part of the price released by paying a middle label
against all three early multiplicities on the same row. -/
def boost (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N,
  max 0 ((1.9433962 * (countAt N p 0:ℝ) + 1.2955974 * (countAt N p 1:ℝ) +
      1.0796645 * (countAt N p 2:ℝ) - 5.8301887) *
    ((countAt N p 4 + countAt N p 5 + countAt N p 6 + countAt N p 7 : ℕ):ℝ))

def allocated (N : ℕ) : ℝ :=
  1.9433962 * cross N 0 3 + 1.2955974 * cross N 1 3 + 1.0796645 * cross N 2 3

def outside (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N \ rest N, 5.8301887 * (countAt N p 3:ℝ)

private theorem row (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    Article169.A80N06.Early.ticket s +
      (1.9433962 * (s.count 0:ℝ) + 1.2955974 * (s.count 1:ℝ) + 1.0796645 * (s.count 2:ℝ)) * s.count 3 +
      max 0 ((1.9433962 * (s.count 0:ℝ) + 1.2955974 * (s.count 1:ℝ) + 1.0796645 * (s.count 2:ℝ) - 5.8301887) *
        ((s.count 4 + s.count 5 + s.count 6 + s.count 7:ℕ):ℝ)) ≤
    (quoteRow (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2):ℝ) / 10^7 +
    (pad (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2):ℝ) / 10^7 +
    (if p ∈ rest N then 0 else 5.8301887 * (s.count 3:ℝ)) := by
  let s := V20.low N (N-p)
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have hc := (mass s).trans (Nat.le_of_lt_succ (BD16.low_cost hm hr))
  by_cases h : p ∈ rest N
  · have hz (i : ℕ) (hi : i < 3) : s.count i = 0 :=
      List.count_eq_zero.mpr fun t ↦ hi.not_ge ((A79N10.rest_labels h).2 i t).1
    dsimp only
    simp [s] at hz
    simp [hz 0 (by decide),hz 1 (by decide),hz 2 (by decide),h,
      Article169.BQ16.hits,Article169.A80N06.Early.ticket,Article169.A79N10.coupon,
      quoteRow,pad,Article169.A79N10.one]
    positivity
  have ht := table ⟨s.count 0,by omega⟩ ⟨s.count 1,by omega⟩
    ⟨s.count 2,by omega⟩ ⟨s.count 3,by omega⟩ (by dsimp; omega)
  have ht' := table ⟨s.count 0,by omega⟩ ⟨s.count 1,by omega⟩
    ⟨s.count 2,by omega⟩ ⟨s.count 3 + (s.count 4 + s.count 5 + s.count 6 + s.count 7),by omega⟩ hc
  dsimp only at ht'
  rw [← Article169.BQ16.hits] at ht'
  have hb' := Int.cast_le (R:=ℝ) |>.mpr ht'
  dsimp only at ht
  rw [← Article169.BQ16.hits] at ht
  have hb := Int.cast_le (R:=ℝ) |>.mpr ht
  dsimp only
  unfold Article169.A80N06.Early.ticket Article169.A79N10.coupon
  dsimp only [s] at hb hb'
  rw [ite_eq_right h]
  push_cast at hb hb' ⊢
  rw [← le_sub_iff_add_le',max_le_iff]
  split_ifs at hb hb' ⊢ <;> constructor <;> linarith only [hb,hb']

open A79N10 (singles thirds)
private theorem outside_eq (N : ℕ) : outside N = ∑ p ∈ V20.survivors N,
    if p ∈ rest N then 0 else 5.8301887 * (countAt N p 3:ℝ) := by
  rw [outside,show V20.survivors N \ rest N = (V20.survivors N).filter fun p ↦ p ∉ rest N by
    ext; simp, sum_filter]
  simp only [ite_not]

private theorem expand (hn : threshold ≤ N) :
    Article169.A80N06.Early.spent N + allocated N + boost N ≤ singles N - Article169.A80N06.Early.pairs N + 3.899034 * thirds N +
      2.1107525 * BQ14.sideTriples N + 5.6103996 * Base58.triples N +
      6.4025939 * tri N 1 0 + 5.0579735 * cube N 1 + 7.1953057 * tri N 2 0 +
      0.4380627 * tri N 2 1 + payment N + outside N := by
  rw [outside_eq]
  unfold boost allocated Article169.A80N06.Early.spent A79N10.singles Article169.A80N06.Early.pairs A79N10.thirds BQ16.diag cross
  simp only [Article169.A76N18.counts,BQ14.sideTriples,Base58.triples,tri,cube,payment,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have h := row hp
  dsimp only at h
  simp only [Base60.b,Base60.h,Base60.a,countAt,BN01.card hn hp,
    BN01.band_card hp (by decide : 0 < 16),BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16), BN01.band_card hp (by decide : 3 < 16),
    BN01.band_card hp (by decide : 4 < 16),
    BN01.band_card hp (by decide : 5 < 16),
    BN01.band_card hp (by decide : 6 < 16),
    BN01.band_card hp (by decide : 7 < 16)]
  unfold quoteRow Article169.A79N10.one at h
  push_cast at h ⊢
  linarith only [h]

private theorem actual (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N - Ledger77.refund N + 18 * shortCount N + bandSlack N + allocated N + boost N +
      12.6792452 * A78N17.plus00 N + 3.899034 * tripleSlack N +
      5.6103996 * (Next75A17.cap N - Base58.triples N + pureErr N) ≤
    A79N10.bill N + outside N + payment N + 16.57346727969160 * H N +
      11.8867925 * singleErr N + 7.9245284 * pairErr N +
      11.0943397 * tripleErr N - 1.5849061 * pureErr N := by
  have hp := Article169.A80N06.Early.pair_price hn he
  have hx := expand hn
  unfold Article169.A79N10.scale at hp
  unfold A79N10.thirds at hx
  unfold tripleSlack Next75A17.cap bandSlack
  linarith only [A79N10.accounting hn,Article169.A80N06.Early.incidence hn,hx,hp,Article169.A80N06.Early.losses N,
    Article169.Side75A17.side_explicit_local hn he,Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he,Article169.Side75A17.tri20_local hn he,
    Article169.Side75A17.tri21_local hn he,R66A10.scale hn he,P13.hpos (above hn)]

end Split

open Split (allocated outside)

theorem boost_nonneg (N : ℕ) : 0 ≤ Split.boost N :=
  sum_nonneg fun _ _ ↦ le_max_left _ _

open private Article169.B76N06.pr Article169.B76N06.cross_eq Article169.B76N06.fits
  Article169.B76N06.support Article169.B76N06.hd Article169.B76N06.mixed_eq
  Article169.B76N06.coeff Article169.B76N06.mulFee Article169.B76N06.prices
  Article169.B76N06.fee Article169.B76N06.unitsDue
  Article169.B76N06.point from B76N06
open private Article169.BQ12.counts from Route60.Q12
open private Article169.BQ12.single Article169.BQ12.labels
  Article169.BQ12.incl from Route60.Q12
open R66A20

open private Article169.R66A20.label from R66A20
open private Article169.A78N06.block_cross Article169.A78N06.fee_nonneg Article169.A78N06.one_nn
  Article169.A78N06.local_pool Article169.A78N06.singleton_cost Article169.A78N06.prefix_le
  Article169.A78N06.log_upper Article169.A78N06.reprice Article169.A78N06.net from A78N06
open B76N06

open private Article169.A77N06.boundQ Article169.A77N06.blocks Article169.A77N06.doubles
  Article169.A77N06.triples Article169.A77N06.separate Article169.A77N06.loss_mono
  Article169.A77N06.unique_cell Article169.A77N06.grid Article169.A77N06.fibers
  Article169.A77N06.cross_charge Article169.A77N06.support_dynamic Article169.A77N06.diag_charge
  Article169.A77N06.mid_charge Article169.A77N06.sectionLoss Article169.A77N06.middle_sum from A77N06


private def reduction (i j : ℕ) : ℚ :=
  if j = 3 then [1.9433962,1.2955974,1.0796645].getD i 0 else 0

private def net (i j : ℕ) := Article169.A80N06.net i j - reduction i j

private theorem limits : ∀ i ∈ range 3, ∀ j ∈ Ico 3 12,
    0 ≤ net i j ∧ 0 ≤ reduction i j := by decide +kernel

def saved (N : ℕ) : ℝ := ∑ i ∈ range 3, ∑ j ∈ Ico 3 12,
    (reduction i j:ℝ) * A77N06.loss N (Article169.BQ16.keys N i j)

theorem saved_nonneg (N : ℕ) : 0 ≤ saved N := by
  refine sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦ mul_nonneg ?_ ?_
  · exact_mod_cast (limits i hi j hj).2
  · unfold A77N06.loss
    exact sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem mixed (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (Article169.A80N06.net i j:ℝ) * cross N i j) - allocated N ≤
      0.97993465092314 * H N + (mixedError N - saved N) := by
  have ha : allocated N = ∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (reduction i j:ℝ) * cross N i j := by
    rw [show range 3 = ({0,1,2} : Finset ℕ) by decide,
      show Ico 3 12 = ({3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
    norm_num [sum_insert,reduction,allocated,List.getD]
    ring
  rw [ha]
  have h : (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, net i j * Article169.A77N06.boundQ i j) ≤
      0.97993465092314 := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h1
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h1 (P13.hpos (above hn)).le) le_rfl)
  unfold mixedError saved
  simp only [sum_mul,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
  have hh := mul_le_mul_of_nonneg_left (Article169.A77N06.cross_charge hn he hi hj)
    (show 0 ≤ (net i j:ℝ) by exact_mod_cast (limits i hi j hj).1)
  rw [mul_add,← mul_assoc] at hh
  unfold net at hh ⊢
  rw [Rat.cast_sub] at hh ⊢
  unfold A77N06.loss
  linarith only [hh]

private theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, due N p) - common N - A79N06.Reserve.returned N - A80N06.Reserve.returned N + 1.5849056 * oneErr N + (upperSaving N + rowCredit N + cellCredit N + (saved N - allocated N)) ≤
      3.658411814124192141363 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  have eq : (∑ p ∈ V20.survivors N, due N p) = tariff Article169.B76N06.prices (10^7) N +
      (∑ p ∈ V20.survivors N, Article169.BQ12.single (Article169.B76N06.fee ∘ BG12.bin) (Article169.BQ12.labels N p)) +
        1.146204 * Duo55.moments N + 0.3396227 * Base60.sidePairs N +
        (∑ p ∈ V20.survivors N, (Article169.B76N06.mulFee (word N p):ℝ) / 10^7) := by
    rw [← sum_price,Duo55.moments,Base60.sidePairs,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hh : Duo55.hits (word N p) = Base60.h N p := (Article169.BQ12.counts _).1
    have ha : (word N p).count 0 = Base60.a N p :=
      Article169.R66A20.label hp (by decide : 0 < 8)
    rw [due,Article169.B76N06.unitsDue,hh,ha]
    simp only [Base60.b,Base60.h,word,Article169.BQ12.single,Article169.BQ12.labels,
      List.map_map,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [eq]
  have h33 := Article169.A77N06.diag_charge hn he (by decide : 3 ∈ Ico 3 7)
    (B := 0.0318441432791) (by decide +kernel)
  have h34 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516254061) (by decide +kernel)
  have h35 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1112169099745) (by decide +kernel)
  have h36 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1244715089469) (by decide +kernel)
  have h44 := Article169.A77N06.diag_charge hn he (by decide : 4 ∈ Ico 3 7)
    (B := 0.0364166838088) (by decide +kernel)
  have h45 := Article169.A77N06.mid_charge hn he (by decide : 4 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1193395074008) (by decide +kernel)
  have h46 := Article169.A77N06.mid_charge hn he (by decide : 4 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1340894113131) (by decide +kernel)
  have h55 := Article169.A77N06.diag_charge hn he (by decide : 5 ∈ Ico 3 7)
    (B := 0.0981721468833) (by decide +kernel)
  have h56 := Article169.A77N06.mid_charge hn he (by decide : 5 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.2220103335908) (by decide +kernel)
  have h66 := Article169.A77N06.diag_charge hn he (by decide : 6 ∈ Ico 3 7)
    (B := 0.1267595576599) (by decide +kernel)
  push_cast at h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  have hn0 (i j : ℕ) : 0 ≤ Article169.A77N06.sectionLoss N i j := by
    unfold Article169.A77N06.sectionLoss Article169.A77N06.loss
    exact sum_nonneg fun _ _ ↦ abs_nonneg _
  have hd : 0 ≤ Article169.A77N06.loss N (Article169.A77N06.doubles N) := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm := mixed hn he
  rw [← Article169.A80N06.reprice N] at hm
  have hu := Article169.A78N06.local_pool hn he
  unfold upperSaving tripleSlack rowCredit pricedErr cellCredit room
  unfold room at hu
  norm_num [A79N06.Reserve.returned,A79N06.Reserve.middlePart,A80N06.Reserve.returned,A80N06.Reserve.middlePart,tariff,Article169.B76N06.prices]
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,hm,R66A10.scale hn he,
    Article169.A77N06.middle_sum N, hu,hd,Article169.A78N06.one_nn N,
    hn0 3 3,hn0 3 4,hn0 3 5,hn0 3 6,hn0 4 4,hn0 4 5,hn0 4 6,hn0 5 5,hn0 5 6,hn0 6 6,
     Article169.A78N06.singleton_cost hn he, P13.hpos (above hn)]

private theorem ranks (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 5 8, reduced N (charge N) i) + refund N + rankSaving N +
      B76N06.unused N - common N - A79N06.Reserve.returned N - A80N06.Reserve.returned N + 1.5849056 * oneErr N + (upperSaving N + rowCredit N + cellCredit N + (saved N - allocated N)) ≤
      3.658411814124192141363 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  have hs : rows N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  refine le_trans (add_le_add (add_le_add (sub_le_sub (sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) (budget hn he)
  rw [← sum_sdiff hs,add_comm (∑ p ∈ V20.survivors N \ rows N, due N p)]
  refine add_le_add ?_ le_rfl
  unfold reduced
  rw [sum_fiberwise_eq_sum_filter (live N) (Ico 5 8) (fun p ↦ (N-p).primeFactorsList.length)
    (fun p ↦ max (W N (N-p) - pay (charge N) (N-p)) 0)]
  change (∑ p ∈ rows N, U20.residual N (N-p)) + refund N + rankSaving N ≤ _
  rw [refund,rankSaving,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← add_assoc (U20.residual N (N-p)),V17.residual_add_min,add_sub_cancel]

/-- Joint price for ranks at least five. Both reserves appear in
the lower sieve account as well, so they are spent only once. -/
theorem high (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + B76N06.credits N - common N - A79N06.Reserve.returned N - A80N06.Reserve.returned N + (upperSaving N + rowCredit N + cellCredit N + (saved N - allocated N)) + rankSaving N ≤
      5.005410280894192141363 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total,← hv,← sum_Ico_consecutive _ (by decide : 3 ≤ (5:ℕ)) (by decide : 5 ≤ (8:ℕ))]
  unfold low Next75A10.low B76N06.credits
  linarith only [ranks hn he,R70A11.all_fees_local hn he,Article169.A78N06.prefix_le hn]

private theorem bill (hn : threshold ≤ N) (he : Even N) :
    Sharp54.bill N + B76N06.credits N - common N - A79N06.Reserve.returned N - A80N06.Reserve.returned N + (upperSaving N + rowCredit N + cellCredit N + (saved N - allocated N)) + rankSaving N ≤ low N + 18 * (OffDiagonal.count N : ℝ) -
      J07a.credit N - V17.saving N + 5.005410280894192141363 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  unfold Sharp54.bill
  linarith only [high hn he]

/-- The shifted amount occurs with opposite signs in the two bills. -/
theorem settled (hn : threshold ≤ N) (he : Even N) :
    8.692678725262233378637 * H N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N - 9.5094336 * tripleErr N -
      A79N10.bill N - outside N + 18 * shortCount N + A80N06.Early.gain N + bandSlack N + saved N + Split.boost N <
      18 * (Article169.D b170 N:ℝ) := by
  have h := bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  have ht := Ledger77.account hn
  unfold Pool76.bill at ht
  have ha := Split.actual hn he
  unfold Sieve76.marked at ha
  unfold A80N06.Early.gain A77N10.bonus A78N06.saving
  linarith only [A80N06.joint hn he,A77N10.empty_local hn he,ht,h,ha,
    P13.hpos (above hn),Article169.A78N06.log_upper hn]

open A79N10 (singles labelRate)
private theorem six_bands (hn : threshold ≤ N) (he : Even N) :
    singles N + (∑ i ∈ ({3,8,9} : Finset ℕ), labelRate i * J12a.bandCount N i) ≤
      2.326262079609 * Article169.A79N10.scale N + 8.7169811 * singleErr N := by
  have h0 : singles N = ∑ i ∈ range 3, labelRate i * J12a.bandCount N i := by
    norm_num [singles,sum_range_succ,labelRate,Article169.A79N10.ticket,V20.debits,List.getD]
  rw [h0,← sum_union (by decide : Disjoint (range 3) ({3,8,9} : Finset ℕ)),
    show range 3 ∪ ({3,8,9} : Finset ℕ) = {0,1,2,3,8,9} by decide]
  have hi16 : ∀ i ∈ ({0,1,2,3,8,9} : Finset ℕ), i < 16 := by decide
  have hc : (∑ i ∈ ({0,1,2,3,8,9} : Finset ℕ), (Article169.A79N10.ticket i:ℚ) / 10^7 * BE15.budget i) ≤
      2.326262079609 := by decide +kernel
  have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at hc'
  have hl : ∀ i ∈ ({0,1,2,3,8,9} : Finset ℕ), Article169.A79N10.ticket i ≤ 87169811 := by decide +kernel
  have ht : (∑ i ∈ ({0,1,2,3,8,9} : Finset ℕ), Article169.A79N10.localErr N i) ≤ singleErr N := by
    unfold Article169.A79N10.localErr J12a.band singleErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hc' (Article169.A79N10.scale_nn he))
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8.7169811)))
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hn' : 0 ≤ labelRate i := by unfold labelRate; positivity
  have hu : labelRate i ≤ 8.7169811 := by
    have hr := (Nat.cast_le (α:=ℝ)).mpr (hl i hi)
    unfold labelRate
    push_cast at hr
    linarith only [hr]
  have hb : 0 ≤ Article169.A79N10.localErr N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (mul_le_mul_of_nonneg_left (Article169.A79N10.local_single hn he (hi16 i hi)) hn').trans ?_
  rw [mul_add]
  exact add_le_add (by unfold labelRate Article169.A79N10.scale; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right hu hb)


private theorem move (hn : threshold ≤ N) :
    remaining N {8,9} + outside N ≤ remaining N {3,8,9} +
      labelRate 3 * J12a.bandCount N 3 := by
  have hr : labelRate 3 = 5.8301887 := by
    norm_num [labelRate,Article169.A79N10.ticket,V20.debits,List.getD]
  rw [hr,Article169.A76N18.counts,mul_sum,← sum_sdiff (Article169.A79N10.surv hn)]
  unfold outside
  rw [add_comm (∑ p ∈ V20.survivors N \ rest N, _),← add_assoc]
  refine add_le_add ?_ le_rfl
  unfold remaining
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hx : (0:ℝ) ≤ 5.8301887 * countAt N p 3 := by positivity
  by_cases h : avoids N {8,9} p
  · rw [ite_eq_left h]
    by_cases ht : 3 ∈ V20.low N (N-p)
    · have ha : ¬ avoids N {3,8,9} p := fun ha ↦ ha 3 (by simp) ht
      rw [ite_eq_right ha,zero_add]
      have hz := A79N10.label_price hp ht
      rw [hr] at hz
      have hc : (1:ℝ) ≤ countAt N p 3 := by
        exact_mod_cast (show 1 ≤ countAt N p 3 from Article169.A79N10.positive_count hn hp ht)
      linarith only [hc,hz]
    · have ha : avoids N {3,8,9} p := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact ht
        · exact h i hi
      rw [ite_eq_left ha]
      exact le_add_of_nonneg_right hx
  · have ha : ¬ avoids N {3,8,9} p := fun ha ↦ h (fun i hi ↦ ha i (mem_insert_of_mem hi))
    rw [ite_eq_right ha,ite_eq_right h,zero_add]
    exact hx

/-- Level three is removed in addition to eight and nine. The same
deductions, full window refund and singleton discount remain available. -/
theorem cut389 (hn : threshold ≤ N) (he : Even N) :
    0.390155729128138059606 * H N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N - 9.5094336 * tripleErr N -
      remaining N {3,8,9} - 18 * (OffDiagonal.count N:ℝ) +
      B76N10.refund N + deductions N + 18 * shortCount N +
      A80N06.Early.gain N + 3.1698114 * singleErr N + saved N + Split.boost N < 18 * (Article169.D b170 N:ℝ) := by
  have h := settled hn he
  unfold A79N10.bill bandSlack at h
  have hb := six_bands hn he
  rw [sum_insert (by decide : 3 ∉ ({8,9}:Finset ℕ))] at hb
  unfold Article169.A79N10.scale at hb
  linarith only [h,hb,move hn,A79N10.cut_tail hn {8,9},R66A10.scale hn he,P13.hpos (above hn)]

open private Article169.A80N10.balance_raw Article169.A80N10.toll_sum
  Article169.A80N10.toll_nn Article169.A80N10.live_row from A80N10

/-- Keep negative rows, and use only the window payment on this very row. -/
def thirdGap (N : ℕ) : ℝ :=
  ∑ p ∈ rest N with avoids N {3,8,9} p ∧ (N-p).primeFactorsList.length = 3,
    (A80N10.net N p - B76N10.debit N p)

/-- Window credit on the rows already paid for by a label.
For rank four this supplements the 85 percent kept on every row. -/
def unusedWindow (N : ℕ) : ℝ := ∑ p ∈ rest N,
  if avoids N {3,8,9} p then 0 else
    if (N-p).primeFactorsList.length = 4 then 0.15 * B76N10.debit N p else B76N10.debit N p

theorem unusedWindow_nonneg (N : ℕ) : 0 ≤ unusedWindow N := by
  refine sum_nonneg fun p _ ↦ ?_
  have h := A78N10.debit_nonneg N p
  split_ifs <;> positivity

theorem settle_four (hn : threshold ≤ N) :
    remaining N {3,8,9} + unusedWindow N + 0.85 * (∑ p ∈ A80N10.fours N, B76N10.debit N p) +
      A80N10.otherDebit N ≤ thirdGap N + B76N10.refund N := by
  unfold A80N10.otherDebit
  suffices h : remaining N {3,8,9} + unusedWindow N + 0.85 * (∑ p ∈ A80N10.fours N, B76N10.debit N p) ≤
      thirdGap N + ∑ p ∈ rest N, B76N10.debit N p by linarith only [h]
  unfold remaining unusedWindow A80N10.fours thirdGap
  rw [sum_filter,sum_filter,sum_filter,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hd := A78N10.debit_nonneg N p
  have hk := mem_Ico.mp (Article169.A80N10.live_row hp).2
  by_cases h4 : (N-p).primeFactorsList.length = 4
  · have hf := A80N10.fourth hn hp h4
    have h3 : (N-p).primeFactorsList.length ≠ 3 := by omega
    unfold A80N10.net at hf ⊢
    simp [h4]
    split_ifs <;> linarith only [hf,hd]
  · have h3 : (N-p).primeFactorsList.length = 3 := by omega
    unfold A80N10.net
    simp [h3]
    split_ifs <;> linarith only [hd]

theorem third_only (hn : threshold ≤ N) (he : Even N) :
    0.390155729128138059606 * H N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N - 9.5094336 * tripleErr N -
      thirdGap N - 18 * (OffDiagonal.count N:ℝ) +
      A80N10.otherDebit N + unusedWindow N + 0.85 * (∑ p ∈ A80N10.fours N, B76N10.debit N p) +
      deductions N + 18 * shortCount N +
      A80N06.Early.gain N + 3.1698114 * singleErr N + saved N + Split.boost N < 18 * (Article169.D b170 N:ℝ) := by
  linarith only [cut389 hn he,settle_four hn]

def unresolved (N : ℕ) := (A80N10.pending N).filter fun p ↦ 9 ∉ V20.low N (N-p)
def leftCost (N : ℕ) : ℝ := ∑ p ∈ unresolved N, A80N10.deficit N p
def ninthRefund (N : ℕ) : ℝ :=
  8.7169811 * J12a.bandCount N 9 + leftCost N - A80N10.expense N

theorem support (hn : threshold ≤ N) (hp : p ∈ unresolved N) :
    (N-p).primeFactorsList.length = 3 ∧ 8 ∉ V20.low N (N-p) ∧ 9 ∉ V20.low N (N-p) ∧
    ((∃ i, 3 ≤ i ∧ i ≤ 15 ∧ V20.low N (N-p) = [i]) ∨
     (15 ∈ V20.low N (N-p) ∧ (V20.low N (N-p)).length = 2)) := by
  obtain ⟨hr,h9⟩ := mem_filter.mp hp
  obtain ⟨h3,h8,h⟩ := A80N10.shape hn hr
  refine ⟨h3,h8,h9,?_⟩
  rcases h with ⟨hh,⟨he,_⟩|⟨he,_⟩⟩|⟨i,hi,hj,he,_⟩
  · exact Or.inl ⟨15,by decide,le_rfl,he⟩
  · exact Or.inr ⟨hh,he⟩
  · exact Or.inl ⟨i,hi,hj.le,he⟩

theorem ninthRefund_nonneg (hn : threshold ≤ N) : 0 ≤ ninthRefund N := by
  have hs : A80N10.pending N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.A79N10.surv hn)
  unfold ninthRefund leftCost unresolved A80N10.expense
  rw [sub_nonneg,Article169.A76N18.counts,mul_sum,sum_filter]
  refine le_trans ?_ (add_le_add (sum_le_sum_of_subset_of_nonneg
    (f:=fun p ↦ 8.7169811 * (countAt N p 9:ℝ)) hs (fun _ _ _ ↦ by positivity)) le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  by_cases h : 9 ∈ V20.low N (N-p)
  · rw [ite_eq_right (not_not.mpr h)]
    have hr := (mem_filter.mp hp).1
    have hx := A79N10.label_price hr h
    norm_num [labelRate,Article169.A79N10.ticket,V20.debits,List.getD] at hx
    have hc : (1:ℝ) ≤ countAt N p 9 := by
      exact_mod_cast (show 1 ≤ countAt N p 9 from Article169.A79N10.positive_count hn hr h)
    unfold A80N10.deficit A80N10.net
    linarith only [hx,hc,Article169.A80N10.toll_nn N p,A78N10.debit_nonneg N p]
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_left (by positivity)

private def fee9 (i : ℕ) : ℕ := A80N10.tariff i +
  (if i=0 then 31698113 else if i=1 then 39622642 else if i=2 then 47547170
    else if i=9 then 87169811 else 0)

private theorem price9 (hn : threshold ≤ N) (he : Even N) :
    singles N + (∑ p ∈ V20.survivors N, A80N10.toll N p) + 8.7169811 * J12a.bandCount N 9 ≤
      2.282521646292 * Article169.A79N10.scale N + 8.7169811*singleErr N := by
  have heq : singles N + (∑ p ∈ V20.survivors N, A80N10.toll N p) + 8.7169811 * J12a.bandCount N 9 =
      ∑ i ∈ range 16, (fee9 i:ℝ) / 10^7 * J12a.bandCount N i := by
    rw [Article169.A80N10.toll_sum hn]
    norm_num [singles,fee9,A80N10.tariff,List.getD,sum_range_succ]
    ring
  rw [heq]
  have hc : (∑ i ∈ range 16, (fee9 i:ℚ) / 10^7 * BE15.budget i) ≤
      2.282521646292 := by decide +kernel
  have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at hc'
  have hl : ∀ i ∈ range 16, fee9 i ≤ 87169811 := by decide +kernel
  have ht : (∑ i ∈ range 16, Article169.A79N10.localErr N i) ≤ singleErr N := by
    unfold Article169.A79N10.localErr J12a.band singleErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have h0 : 0 ≤ Article169.A79N10.scale N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hc' h0)
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8.7169811)))
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hu : (fee9 i:ℝ) / 10^7 ≤ 8.7169811 := by
    have hr := (Nat.cast_le (α:=ℝ)).mpr (hl i hi)
    push_cast at hr
    linarith only [hr]
  have hb : 0 ≤ Article169.A79N10.localErr N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (mul_le_mul_of_nonneg_left (Article169.A79N10.local_single hn he (mem_range.mp hi))
    (show 0 ≤ (fee9 i:ℝ) / 10^7 by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (by unfold Article169.A79N10.scale; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right hu hb)


/-- Alternative settlement of the two-label rows with full reimbursement. -/
theorem narrow (hn : threshold ≤ N) (he : Even N) :
    0.33590191659 * H N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N - 9.5094336 * tripleErr N -
      leftCost N - 18 * (OffDiagonal.count N:ℝ) + 18 * shortCount N +
      A80N06.Early.gain N + 3.1698114 * singleErr N + A80N10.reimburse N +
      ninthRefund N < 18 * (Article169.D b170 N:ℝ) := by
  have h := A80N06.Early.count hn he
  unfold bandSlack at h
  have hb := price9 hn he
  unfold Article169.A79N10.scale at hb
  unfold A80N10.reimburse ninthRefund
  linarith only [h,hb,Article169.A80N10.balance_raw hn,R66A10.scale hn he,P13.hpos (above hn)]



open private Article169.A80N10.chargeRow Article169.A80N10.rate
  Article169.A80N10.fullFee Article169.A80N10.leftFee
  Article169.A80N10.row_price Article169.A80N10.global_budget
  Article169.A80N10.middle from A80N10
open A80N10 (pending expense deficit)
open private Article169.A77N17.new04 Article169.A77N17.new05
  Article169.A77N17.new06 Article169.A77N17.new07 from A77N17
open private Article169.Next75A17.fee Article169.Next75A17.tag
  Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17

private theorem row_floor (N p : ℕ) :
    5.8301887 * (countAt N p 3:ℝ) + 6.21 * (Article169.A80N10.middle N p:ℝ) ≤
      Article169.A80N10.chargeRow N p := by
  have hs : ({3,4,5,6,7} : Finset ℕ) ⊆ Ico 3 16 := by decide
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun i ↦ Article169.A80N10.rate i * (countAt N p i:ℝ))
    hs (fun _ _ _ ↦ by unfold Article169.A80N10.rate; positivity))
  norm_num [Article169.A80N10.middle,sum_insert,Article169.A80N10.rate,
    Article169.A80N10.leftFee,Article169.A80N10.fullFee,Article169.A79N10.ticket,
    A80N10.tariff,V20.debits,List.getD]
  linarith only [Nat.cast_nonneg (α:=ℝ) (countAt N p 3),
    Nat.cast_nonneg (α:=ℝ) (countAt N p 4),Nat.cast_nonneg (α:=ℝ) (countAt N p 5),
    Nat.cast_nonneg (α:=ℝ) (countAt N p 6),Nat.cast_nonneg (α:=ℝ) (countAt N p 7)]

/-- Extra mixed price and unused minimum tariff outside the residual rows. -/
def sideReturn (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, if p ∈ rest N then 0 else
  (1.2955974 * (countAt N p 1:ℝ) + 1.0796645 * (countAt N p 2:ℝ) + 0.3798113) *
    ((countAt N p 4 + countAt N p 5 + countAt N p 6 + countAt N p 7:ℕ):ℝ)

theorem sideReturn_nonneg (N : ℕ) : 0 ≤ sideReturn N := by
  refine sum_nonneg fun p _ ↦ ?_
  split <;> positivity

private theorem pooled_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (if p ∈ pending N then deficit N p else 0) +
      (if p ∈ rest N then 0 else 5.8301887 * (countAt N p 3:ℝ)) +
      1.9433962 * ((countAt N p 0:ℝ) * Article169.A80N10.middle N p) +
      (if p ∈ rest N then 0 else
       (1.2955974 * (countAt N p 1:ℝ) + 1.0796645 * (countAt N p 2:ℝ) + 0.3798113) *
        (Article169.A80N10.middle N p:ℝ)) ≤
    Article169.A80N10.chargeRow N p + max 0 ((1.9433962 * (countAt N p 0:ℝ) + 1.2955974 * (countAt N p 1:ℝ) +
      1.0796645 * (countAt N p 2:ℝ) - 5.8301887) *
      (Article169.A80N10.middle N p:ℝ)) := by
  by_cases hh : p ∈ pending N
  · have hz : countAt N p 0 = 0 := by
      rw [countAt,BN01.band_card hp (by decide : 0 < 16),List.count_eq_zero]
      exact fun h ↦ (by have := ((A79N10.rest_labels (mem_filter.mp hh).1).2 0 h).1; omega)
    simp only [hh,(mem_filter.mp hh).1,ite_true,hz,Nat.cast_zero,zero_mul,mul_zero,add_zero]
    exact (Article169.A80N10.row_price hn hh).trans (le_add_of_nonneg_right (le_max_left _ _))
  rw [ite_eq_right hh]
  have hh' := le_max_right (0:ℝ) ((1.9433962 * (countAt N p 0:ℝ) + 1.2955974 * (countAt N p 1:ℝ) +
      1.0796645 * (countAt N p 2:ℝ) - 5.8301887) *
      (Article169.A80N10.middle N p:ℝ))
  split_ifs <;> linarith only [row_floor N p,hh',Nat.cast_nonneg (α:=ℝ) (countAt N p 3),
    show (0:ℝ) ≤ (1.2955974 * (countAt N p 1:ℝ) + 1.0796645 * (countAt N p 2:ℝ) + 0.3798113) *
        (Article169.A80N10.middle N p:ℝ) by positivity]

private def middleMix (N : ℕ) := BQ16.cross N 0 4 + BQ16.cross N 0 5 +
    BQ16.cross N 0 6 + BQ16.cross N 0 7

private theorem pooled_sum (hn : threshold ≤ N) :
    expense N + outside N + 1.9433962 * middleMix N + sideReturn N ≤
      (∑ p ∈ V20.survivors N, Article169.A80N10.chargeRow N p) + Split.boost N := by
  have hm : middleMix N = ∑ p ∈ V20.survivors N, (countAt N p 0:ℝ) * Article169.A80N10.middle N p := by
    simp only [middleMix,BQ16.cross,Article169.A80N10.middle,Nat.cast_add,mul_add,sum_add_distrib]
  have hs : pending N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.A79N10.surv hn)
  have hx : expense N = ∑ p ∈ V20.survivors N, if p ∈ pending N then deficit N p else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]; rfl
  rw [hx,Split.outside_eq,hm,mul_sum,← sum_add_distrib,← sum_add_distrib,sideReturn,← sum_add_distrib,Split.boost,← sum_add_distrib]
  exact sum_le_sum fun _ hp ↦ pooled_row hn hp

private theorem pooled (hn : threshold ≤ N) (he : Even N) :
    expense N + outside N + 1.0249294090726 * H N + sideReturn N ≤
      (∑ p ∈ V20.survivors N, Article169.A80N10.chargeRow N p) + Split.boost N + 1.9433962 * pairErr N := by
  have hf : (∑ k ∈ ({14,15,16,17} : Finset ℕ), Article169.Next75A17.fee N k)
      ≤ pairErr N := by
    unfold Article169.Next75A17.fee pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at hf
  have h := pooled_sum hn
  rw [middleMix,← Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 6 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 7 ∈ Ico 3 12)] at h
  have h0 := P13.hpos (above hn)
  linarith only [h,hf,Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,
    Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,
    Article169.Next75A17.base_id N,R71A08.base_tight hn he,h0,
    div_nonneg h0.le (Real.log_natCast_nonneg N)]

/-- All remaining marked levels, including the expensive last level.
The same early price is used once, and every unused debit is returned. -/
theorem all_levels (hn : threshold ≤ N) (he : Even N) :
    A79N10.bill N + outside N + A80N10.reimburse N + sideReturn N ≤
      105.015332115137 * H N + 18 * (OffDiagonal.count N:ℝ) + bandSlack N +
      Split.boost N + 1.1169358 * singleErr N + 1.9433962 * pairErr N := by
  have hg := Article169.A80N10.global_budget hn he
  unfold Article169.A79N10.scale at hg
  unfold bandSlack A80N10.reimburse
  linarith only [hg,pooled hn he,Article169.A80N10.balance_raw hn,
    R66A10.scale hn he,P13.hpos (above hn)]


#print axioms boost_nonneg
#print axioms saved_nonneg
#print axioms high
#print axioms settled
#print axioms cut389
#print axioms unusedWindow_nonneg
#print axioms settle_four
#print axioms third_only
#print axioms support
#print axioms ninthRefund_nonneg
#print axioms narrow
#print axioms sideReturn_nonneg
#print axioms all_levels
end Article169.A81N06
