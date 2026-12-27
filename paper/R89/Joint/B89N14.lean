import Close88
import A88N12
import A88N14
import A88N17

/-! Couple the rank and side accounts before estimating pair moments.
The common pair incidence cancels. What remains on the receipt side
has coefficients 0.0845, 0.070, and 0.0555 on the three actual cells. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.B89N14
open Finset Real Charge55
open Close86 (gap)
open A81N07 (stage)
open C86N01 (blank)
open Cut87 (bill)
open A88N11 (signedSaving)
open A88N14 (unusedError)
open private Article169.A88N11.paid from A88N11
open private Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open private Article169.Next75A17.base_id Article169.Next75A17.fee from Next75A17
open private Article169.A85N06.mixed_loss from A85N06
variable {N : ℕ}

/-- On the full account the unused error itself cannot be the source
of a macroscopic gain. It is kept in the final inequalities. -/
theorem error_upper (hn : threshold ≤ N) (he : Even N) :
    unusedError N ≤ 0.000000000003222 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hj := A85N12.joint_fine a hn he
  have h4 : 0 ≤ A85N12.net a 4 := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at hj
  unfold unusedError
  linarith only [hj,ha,h4,A85N12.split_net a,A79N13.sideErr_nonneg N,
    A79N13.anchorErr_nonneg N,P13.hpos (above hn)]

def price (N : ℕ) :=
  0.0845 * BQ16.diag N 1 + 0.070 * BQ16.cross N 1 2 + 0.0555 * BQ16.diag N 2

theorem cancel (N : ℕ) :
    (∑ p ∈ V20.survivors N, A85N11.pair N p) + 0.0221 * A86N11.countPairs N +
      price N = 0.178 * A86N11.countPairs N := by
  simp only [A85N11.pair,price,A86N11.countPairs,BQ16.diag,BQ16.cross,sum_add_distrib,← mul_sum]
  ring

theorem price_lower (hn : threshold ≤ N) (he : Even N) :
    0.023054958478978157 * H N + 0.02307081879095508 * (H N / log N) ≤ price N := by
  have hf : (∑ k ∈ ({2,5,8} : Finset ℕ), Article169.Next75A17.fee N k) ≤
      Next75A17.pairErr N := by
    unfold Article169.Next75A17.fee Next75A17.pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  norm_num [sum_insert] at hf
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hx : 0 ≤ B81N10.extraErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  unfold price
  linarith only [hf,hs,ht,hx,hfee 5,hfee 8,Article169.A85N06.mixed_loss hn he,
    Article169.A77N17.new11 hn he,Article169.A77N17.new12 hn he,
    Article169.A77N17.new22 hn he,Article169.Next75A17.base_id N,R71A08.base_tight hn he,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

/-- Positive terms surviving the cancellation of the two ledgers. -/
def rest (N : ℕ) := price N - 0.023054958478978157 * H N +
  (0.084813365674 * H N - ∑ p ∈ stage N, C86N02.debit N p)

theorem rest_ge (hn : threshold ≤ N) (he : Even N) :
    0.02307081879095508 * (H N / log N) ≤ rest N := by
  unfold rest
  linarith only [price_lower hn he,A88N14.stage_price hn he]

theorem rest_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ rest N :=
  le_trans (mul_nonneg (by norm_num) (div_nonneg (P13.hpos (above hn)).le
    (log_natCast_nonneg N))) (rest_ge hn he)

theorem coupled (hn : threshold ≤ N) (he : Even N) :
    0.383352280616626937 * H N + unusedError N + rest N <
      Close87.left N + 0.178 * A86N11.countPairs N + 0.178 * gap N := by
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  unfold Close87.left Panel87.credit rest
  linarith only [hs,C86N02.net_identity hn,cancel N,A88N12.direct hn he,error_upper hn he]

theorem side (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + signedSaving N + 0.178 * A86N11.countPairs N ≤
      bill N (blank N) + 0.46757365117645895 * H N := by
  have h3 := (sum_le_sum_of_subset_of_nonneg (s:=stage N) (t:=V20.survivors N)
    (f:=fun p => ((Base60.b N p).choose 3:ℝ)) (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
    (C86N03.cube_upper hn he)
  have h := Article169.A88N11.paid hn
  simp only [A88N11.cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  have hu := C86N08.singles_upper hn he
  have hl := C86N08.stage_lower hn he
  unfold C86N08.singles at hu
  unfold C86N08.stagePairs at hl
  linarith only [h,hu,hl,h3,A86N11.incidence hn he]

theorem blank_only (hn : threshold ≤ N) (he : Even N) :
    signedSaving N + unusedError N + rest N <
      bill N (blank N) + 0.084221370559832013 * H N + 0.178 * gap N := by
  linarith only [side hn he,coupled hn he]

section Clipped
open private Article169.A80N13.paid Article169.A80N13.clippedPaid Article169.A80N13.localErr
  Article169.A80N13.discount Article169.A80N13.residual Article169.A80N13.err
  Article169.A80N13.fixedErr Article169.A80N13.signed_triples from A80N13
open private Article169.A79N13.tariff Article169.A79N13.basePrice Article169.A79N13.nonneg
  Article169.A79N13.local_debits from A79N13
open private Article169.A78N13.debit Article169.A78N13.same Article169.A78N13.mixed
  Article169.A78N13.nn from A78N13
open private Article169.BQ16.acts Article169.BQ16.apart Article169.BQ16.keys from Route60.Q16
open private Article169.BP15.location Article169.BP15.edge from Route59.P15
open private Article169.A81N13.current from A81N13
local notation "tariff" => Article169.A79N13.tariff
local notation "same" => Article169.A78N13.same
local notation "mixed" => Article169.A78N13.mixed
local notation "charge" => Article169.A78N13.debit
local notation "diff" => Article169.A80N13.err
local notation "resid" => Article169.A80N13.residual
local notation "reduction" => Article169.A80N13.discount

private theorem tariff11 (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ same N 1) :
    tariff N t ≤ 0.0845 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  have ha := Article169.BP15.location hn (by decide : 1 < 16) (hs (mem_insert_self _ _))
  have hb := Article169.BP15.location hn (by decide : 1 < 16)
    (hs (mem_insert_of_mem (mem_singleton_self _)))
  norm_num [Article169.BP15.edge,Tables.edges,List.getD] at ha hb
  rw [Article169.A79N13.tariff,sum_pair hab]
  exact max_le (by unfold Article169.A79N13.basePrice; split_ifs <;> norm_num)
    (by linarith only [ha,hb])

private theorem tariff12 (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ mixed N) :
    tariff N t ≤ 0.070 := by
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have hab := Article169.BQ16.apart (by decide : 1 ≠ 2) ha hb
  have ha' := Article169.BP15.location hn (by decide : 1 < 16) ha
  have hb' := Article169.BP15.location hn (by decide : 2 < 16) hb
  norm_num [Article169.BP15.edge,Tables.edges,List.getD] at ha' hb'
  change tariff N {a,b} ≤ _
  rw [Article169.A79N13.tariff,sum_pair hab]
  exact max_le (by unfold Article169.A79N13.basePrice; split_ifs <;> norm_num)
    (by linarith only [ha',hb'])

private theorem tariff22 (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ same N 2) :
    tariff N t ≤ 0.0555 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  have ha := Article169.BP15.location hn (by decide : 2 < 16) (hs (mem_insert_self _ _))
  have hb := Article169.BP15.location hn (by decide : 2 < 16)
    (hs (mem_insert_of_mem (mem_singleton_self _)))
  norm_num [Article169.BP15.edge,Tables.edges,List.getD] at ha hb
  rw [Article169.A79N13.tariff,sum_pair hab]
  exact max_le (by unfold Article169.A79N13.basePrice; rw [ite_eq_left hs]; split <;> norm_num)
    (by linarith only [ha,hb])

/-- The clipped branch cannot spend both the weighted projection and
the unweighted price. Only their difference can enter the early return. -/
private theorem clipped (hn : threshold ≤ N) {s : Finset (Finset ℕ)} {w r z : ℝ}
    (hw : 0 ≤ w) (hz : z ≤ w*r) (ht : ∀ t ∈ s, tariff N t ≤ w) :
    max 0 (reduction N s w r z) - w * resid N s ≤
      (w*r-z)*H N + w * charge N s := by
  have h0 : 0 ≤ (w*r-z)*H N := mul_nonneg (sub_nonneg.mpr hz) (P13.hpos (above hn)).le
  have h1 : -resid N s ≤ charge N s := by
    rw [Article169.A80N13.residual,← sum_neg_distrib]
    exact sum_le_sum fun t _ => neg_le_abs (diff N t)
  have h2 : Article169.A80N13.clippedPaid N s ≤ w * Article169.A80N13.paid N s := by
    rw [Article169.A80N13.paid,mul_sum]
    refine sum_le_sum fun t h => mul_le_mul_of_nonneg_right (ht _ h) ?_
    rw [Article169.BQ16.acts,← Prime55.count_eq]
    exact Nat.cast_nonneg _
  have h3 : -Article169.A80N13.localErr N s ≤ w * charge N s := by
    rw [Article169.A80N13.localErr,← sum_neg_distrib,Article169.A78N13.debit,mul_sum]
    refine sum_le_sum fun t h => ?_
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs (diff N t))
      (Article169.A79N13.nonneg N t)).trans (mul_le_mul_of_nonneg_right (ht t h) (abs_nonneg _))
  rw [sub_le_iff_le_add]
  refine max_le ?_ ?_
  · linarith only [h0,mul_le_mul_of_nonneg_left h1 hw]
  unfold Article169.A80N13.discount
  linarith only [h2,h3]

theorem clipped_price (hn : threshold ≤ N) (he : Even N) :
    A80N13.fixedCredit N + Article169.A81N13.current N + 0.0115 * Fine66.cube N 2 ≤
      0.006090665352550697 * H N + 0.169 * A79N13.sideErr N +
        0.0115 * (Next75A17.tripleErr N - A79N13.anchorErr N) := by
  have h1 := clipped hn (s:=same N 1) (w:=0.0845) (r:=0.12229558493764149)
    (z:=0.008653690431512845) (by norm_num) (by norm_num) (fun _ => tariff11 hn)
  have h2 := clipped hn (s:=mixed N) (w:=0.070) (r:=0.234711285534009131)
    (z:=0.013538104489437802) (by norm_num) (by norm_num) (fun _ => tariff12 hn)
  have h3 := clipped hn (s:=same N 2) (w:=0.0555) (r:=0.113659859950814815)
    (z:=0.004896070657204736) (by norm_num) (by norm_num) (fun _ => tariff22 hn)
  unfold A80N13.fixedCredit Article169.A80N13.fixedErr Article169.A81N13.current
  linarith only [h1,h2,h3,Article169.A79N13.local_debits N,Article169.A78N13.nn N (mixed N),
    Article169.A78N13.nn N (same N 2),(Article169.A80N13.signed_triples hn he).2.2,
    P13.hpos (above hn)]
end Clipped

open private Article169.A81N13.current from A81N13
open private Article169.A79N13.side_le from A79N13

def balanceReturn (N : ℕ) :=
  0.006090665352550697 * H N + 0.169 * A79N13.sideErr N +
    0.0115 * (Next75A17.tripleErr N - A79N13.anchorErr N) -
    (A80N13.fixedCredit N + Article169.A81N13.current N + 0.0115 * Fine66.cube N 2)

/-- Both the coarse and the fine early partition can be used with the
same clipped return. The full 11, 12, 22 fee disappears here. -/
theorem early (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    0.9839503991354292796 * H N + 0.99004106448698993551 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (Window79.extra N + A80N13.uplift N + B81N20.recovered N) -
      0.17800000000000178 * (A85N12.full a + (A85N12.fee a 1 + A85N12.fee a 2 + A85N12.fee a 3)) +
      0.178 * A85N12.hard a - 0.178 * Base58.triples N +
      0.0115 * Fine66.cube N 2 + balanceReturn N ≤
      Exact78.total N + A79N04.refund N + 0.0845 * A79N13.sideErr N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold B81N20.recovered balanceReturn
  rcases max_choice (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
    (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N) with h|h
  · rw [h]
    unfold B81N20.margin A81N13.extra Window79.extra A80N13.uplift A79N13.returned
    linarith only [A85N12.net_lower a hn he,A79N04.reserve_identity hn,hh,hp]
  rw [h]
  unfold A81N13.extra A80N04.extra A80N13.uplift A79N13.returned B81N20.delta
  linarith only [A85N12.fine_net a hn he,A80N04.reserve_identity hn,hh,hp]

def rebate (N : ℕ) :=
  balanceReturn N + (0.084813365674 * H N - ∑ p ∈ stage N, C86N02.debit N p)

theorem rebate_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ rebate N :=
  add_nonneg (sub_nonneg.mpr (clipped_price hn he)) (sub_nonneg.mpr (A88N14.stage_price hn he))

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.387385187715294163 * H N + unusedError N + rebate N <
      Close87.left N + 0.178 * A86N11.countPairs N + 0.178 * gap N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  have hd := (Article169.A79N13.side_le N).trans (A86N14.debit_upper a hn he)
  unfold A86N14.pad at hd
  have h2 : A85N12.net a 2 ≤ Bias79.error N (Sift.modulus a.B) a.Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have hx := early a hn he
  unfold Close87.left Panel87.credit Balance87.credit Balance87.productSlack C86N18.retained
    B81N20.margin gap rebate
  linarith only [hx,hd,h2,ha,hs,C86N02.net_identity hn,A88N17.sum_fee N,
    A88N12.tight_account a hn he ha,A79N04.book hn,Balance78.separate hn,error_upper hn he,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem unmarked (hn : threshold ≤ N) (he : Even N) :
    signedSaving N + unusedError N + rebate N <
      bill N (blank N) + 0.080188463461164787 * H N + 0.178 * gap N := by
  linarith only [side hn he,direct hn he]

section Region
open V04 (size)
open private Article169.A81N07.side_cnt Article169.A81N07.cnt Article169.A81N07.facts from A81N07

private theorem part_zero (hn : threshold ≤ N) {p : ℕ}
    (hp : p ∈ C86N05.part N (C86N05.node 39000)) : Base60.b N p = 0 := by
  obtain ⟨ht,r,s,t,pr,ps,pt,hrs,hst,heq,hl,_⟩ := mem_filter.mp hp
  have hf := (mem_filter.mp (mem_filter.mp ht).1).1
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  rw [← Article169.A81N07.side_cnt hn hs,Article169.A81N07.cnt,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hq,hd⟩ := mem_filter.mp hq
  obtain ⟨pq,_,_,hq'⟩ := Article169.A81N07.facts hn hq
  rw [heq] at hd
  have hle : r ≤ q := by
    rcases pq.dvd_mul.mp hd with h|h
    · rcases pq.dvd_mul.mp h with h|h
      · exact ((Nat.prime_dvd_prime_iff_eq pq pr).mp h).symm.le
      exact hrs.le.trans ((Nat.prime_dvd_prime_iff_eq pq ps).mp h).symm.le
    exact (hrs.trans hst).le.trans ((Nat.prime_dvd_prime_iff_eq pq pt).mp h).symm.le
  have hsize : size N r ≤ size N q :=
    div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr hle))
      (log_natCast_nonneg N)
  unfold C86N05.lo at hl
  linarith only [hl,hsize,hq']

/-- All three other cuts miss every marked plain row. -/
theorem removed_eq (hn : threshold ≤ N) : A88N11.removed N = C86N04.peak N := by
  ext p
  constructor
  · intro h
    obtain ⟨hm,hr⟩ := mem_sdiff.mp h
    obtain ⟨hp,hb⟩ := mem_sdiff.mp hm
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hp
    have hside : Base60.b N p ≠ 0 := by
      intro h0
      have h1 : A81N07.u N p ≤ 1 := by have := (mem_filter.mp ht).2; omega
      by_cases hu : A81N07.u N p = 0
      · exact hb (mem_filter.mpr ⟨ht,h0,hu⟩)
      exact hs (mem_filter.mpr ⟨ht,h0,by omega⟩)
    by_contra hpeak
    apply hr
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨ht,hs⟩,fun g => hside (part_zero hn g)⟩,hpeak⟩,
      fun g => hb (mem_filter.mp g).1⟩,fun g => hside (mem_filter.mp g).2.1⟩
  intro h
  obtain ⟨ht,h1,_⟩ := mem_filter.mp (mem_filter.mp h).1
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht,fun g => ?_⟩,fun g => ?_⟩,
    fun g => (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp g).1).1).2 h⟩
  · have := (mem_filter.mp g).2.1
    omega
  have := (mem_filter.mp g).2.1
  omega

theorem combined (hn : threshold ≤ N) (he : Even N) :
    Bill88.saved N + unusedError N + rebate N <
      0.552642361261164787 * H N + 0.178 * gap N := by
  have hp : bill N (C86N04.peak N) ≤ 0.00994 * H N := C86N04.peak_bound hn he
  rw [Bill88.saved,removed_eq hn]
  linarith only [hp,unmarked hn he,A88N11.bare hn he]

/-- The other margin is useful for a direct estimate on the remaining
rows, without needing an estimate of the side count separately. -/
theorem survivor (hn : threshold ≤ N) (he : Even N) :
    0.169152128044191947 * H N + rebate N <
      Bill88.net N (Reduce88.survivor N) + 0.178 * A86N11.countPairs N + 0.178 * gap N := by
  have hu := direct hn he
  unfold Bill88.net Bill88.reserve
  linarith only [hu,Reduce88.separate hn he,A88N10.central hn he,A88N04.quartic hn he,
    Reduce88.remove_prefix hn he]

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : 0.552642361261164787 * H N ≤ Bill88.saved N + unusedError N + rebate N ∨
      Bill88.net N (Reduce88.survivor N) + 0.178 * A86N11.countPairs N ≤
        0.169152128044191947 * H N + rebate N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  rcases h with h|h
  · linarith only [h,combined hn he]
  linarith only [h,survivor hn he]
end Region

#print axioms error_upper
#print axioms price_lower
#print axioms coupled
#print axioms clipped_price
#print axioms early
#print axioms rebate_nn
#print axioms direct
#print axioms removed_eq
#print axioms combined
#print axioms survivor
#print axioms sufficient
end Article169.B89N14
