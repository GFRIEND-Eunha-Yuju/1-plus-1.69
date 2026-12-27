import Close90
import A90N16

/-! Couple the early tangent estimate with the common signed error account.
The full observed pair charge cancels against the marked upper bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.B90N14
open Finset Real Charge55
open Close86 (gap)
open A86N11 (countPairs)
open A88N14 (unusedError)
open A90N14 (credit prefixCredit)
open Reduce88 (survivor)
open Ledger90 (receipts)
variable {N : ℕ}

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.39022184865716597759 * H N + unusedError N + credit N <
      Close87.left N + 0.178 * countPairs N + 0.178 * gap N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  unfold Close87.left Panel87.credit Balance87.credit Balance87.productSlack C86N18.retained
    B81N20.margin gap credit B89N14.rebate
  linarith only [A90N12.early a hn he,A90N14.charged a hn he ha,hs,C86N02.net_identity hn,
    A88N17.sum_fee N,A88N12.tight_account a hn he ha,A79N04.book hn,Balance78.separate hn,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem receipt_bound (hn : threshold ≤ N) (he : Even N) :
    receipts N < 0.50247936280447685341 * H N + 0.178 * gap N := by
  unfold receipts
  linarith only [A90N04.left_pairs hn he,direct hn he]

theorem survivor_pairs (hn : threshold ≤ N) (he : Even N) :
    0.17694944577937991659 * H N + credit N + prefixCredit N <
      Bill88.net N (survivor N) + 0.178 * countPairs N + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [A90N14.joint hn he,A90N14.cut hn he,A88N04.quartic hn he,direct hn he]

theorem survivor_bound (hn : threshold ≤ N) (he : Even N) :
    0.097253078882213939 * H N + Tight89.extra N + prefixCredit N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [A90N14.joint hn he,A90N14.cut hn he,A88N04.quartic hn he,A90N12.lower hn he]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : 0.50247936280447685341 * H N ≤ receipts N ∨
      Bill88.net N (survivor N) + 0.178 * countPairs N ≤
        0.17694944577937991659 * H N + credit N + prefixCredit N ∨
      Bill88.net N (survivor N) ≤
        0.097253078882213939 * H N + Tight89.extra N + prefixCredit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  rcases h with h|h|h
  · linarith only [h,receipt_bound hn he]
  · linarith only [h,survivor_pairs hn he]
  linarith only [h,survivor_bound hn he]

#print axioms direct
#print axioms receipt_bound
#print axioms point

section Corrected
open Sift Base57 Duo55
open private Article169.A77N04.coreFee Article169.A77N04.early_pairs from A77N04
open private Article169.Next75A17.fee Article169.Next75A17.base_id from Next75A17
open private Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open private Article169.C86N08.excluded from C86N08
open private Article169.Side75A17.side_explicit_local from Side75A17
open private Article169.R70A16.loss Article169.R70A16.cube1_local
  Article169.R70A16.tri12_local Article169.R70A16.tri21_local from R70A16
open private Article169.A78N13.triple_debits Article169.A78N13.codeErr
  Article169.A78N13.cube2_local from A78N13

/-- Localize the lower test on the pair support, separately from the upper
test on triples. Both estimates use the same corrected account. -/
theorem errors (hn : threshold ≤ N) (he : Even N) :
    Article169.A77N04.coreFee N ≤ 6.033e-12 * H N ∧
      Next75A17.tripleErr N ≤ 6.033e-12 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h2 : Article169.A77N04.coreFee N ≤ 1.00000000000001 * A85N12.fee a 2 :=
    A85N12.localized a (s:=duo N) (k:=2) (D:=BE07.radius N) (c:=ordinary)
      hn he (by norm_num [ordinary]) le_rfl (fun _ ht => BD08.fits_some hn ht)
      (fun _ ht => (mem_powersetCard.mp ht).2)
      (fun _ ht => BE07.support hn ht) false
  have h3 := (le_max_left _ _).trans (A85N15.triples_le hn (A86N07.schedule a hn he))
  have hu (i : ℕ) : A85N12.net a i ≤ Bias79.error N (modulus a.B) a.Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  unfold A86N07.f A85N12.fee at h3
  unfold A85N12.fee at h2
  constructor <;> linarith only [ha,h2,h3,hu 2,hu 3,P13.hpos (above hn)]

theorem pairs (hn : threshold ≤ N) (he : Even N) :
    0.32432058 * H N ≤ countPairs N ∧
    0.00190996 * H N + 0.044 * A79N13.sideErr N ≤ B89N14.balanceReturn N := by
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  have hc := A90N14.clipped_return hn he
  unfold B89N14.price countPairs at hc
  unfold countPairs
  constructor <;> linarith only [hc,(errors hn he).1,Article169.A77N04.early_pairs N,
    hfee 0,hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N17.new11 hn he,
    Article169.A77N17.new12 hn he,Article169.A77N17.new22 hn he,
    Article169.Next75A17.base_id N,R71A08.base_tight hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem stage (hn : threshold ≤ N) (he : Even N) :
    countPairs N ≤ C86N08.stagePairs N + 0.13961570 * H N := by
  have hl : Article169.R70A16.loss N (fun k => 4 ≤ k ∧ k ≤ 6) ≤ Next75A17.tripleErr N := by
    unfold Article169.R70A16.loss Next75A17.tripleErr
    refine sum_le_sum fun t _ => ?_
    split
    · exact le_rfl
    exact abs_nonneg _
  linarith only [hl,Article169.C86N08.excluded N,Article169.Side75A17.side_explicit_local hn he,
    R71A10.scale_sharp hn he,(errors hn he).2,P13.hpos (above hn)]

theorem cube (hn : threshold ≤ N) (he : Even N) :
    B76N18.cube N ≤ 0.0718191 * H N := by
  have hg : Article169.A78N13.codeErr N 3 + Article169.A78N13.codeErr N 2 +
      Article169.A78N13.codeErr N 1 + Article169.A78N13.codeErr N 0 ≤
      6.033e-12 * H N := (Article169.A78N13.triple_debits N).trans (errors hn he).2
  unfold Article169.A78N13.codeErr at hg
  rw [B76N18.cube_eq]
  change Fine66.cube N 1 + Fine66.tri N 1 2 + Fine66.tri N 2 1 + Fine66.cube N 2 ≤ _
  linarith only [hg,Article169.R70A16.cube1_local hn he,Article169.R70A16.tri12_local hn he,
    Article169.R70A16.tri21_local hn he,Article169.A78N13.cube2_local hn he,P13.hpos (above hn)]
end Corrected

#print axioms pairs
#print axioms stage
#print axioms cube

section Incidence
open Sift BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open A81N07 (actual paid selected missed u)
open private Article169.A81N07.free_sub from A81N07
open private Article169.A85N11.Shift.transfer from A85N11
open private Article169.BQ16.side_eq from Route60.Q16

theorem actual_lower (hn : threshold ≤ N) (he : Even N) :
    0.15280989299999 * H N ≤ actual N := by
  obtain ⟨a,hb⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  rcases a.spec with h|⟨hm,_⟩
  · have ht : totalErr N ≤ 1.011e-61 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    linarith only [A86N11.main_lower hn he,A81N07.transfer hn he,
      A81N07.localErr_le N 0.1345 0.185,ht,hp]
  linarith only [A86N11.main_lower hn he,Article169.A85N11.Shift.transfer hn he hm,hb,hp]

private theorem paid_lower (hn : threshold ≤ N) (he : Even N) :
    0.1528098929999 * H N ≤ paid N := by
  have hs : selected N ⊆ A81N07.stage N := inter_subset_left
  have hex : A81N07.stage N \ selected N ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hc => h' (mem_inter.mpr ⟨h,hc⟩)⟩
  have hb : actual N - paid N ≤ 121 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    rw [actual,paid,← sum_sdiff_eq_sub hs]
    refine (sum_le_sum_of_subset_of_nonneg hex (fun _ _ _ => by unfold A81N07.hits; positivity)).trans ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hs := (mem_sdiff.mp hp).1
    have h := Clip76.cap hs
    rw [A81N07.hits,Article169.BQ16.side_eq hs,u]
    exact_mod_cast (show (countAt N p 1 + countAt N p 2) *
      (countAt N p 3 + countAt N p 4 + countAt N p 5) ≤ 121 from
      Nat.mul_le_mul (show countAt N p 1 + countAt N p 2 ≤ 11 by omega)
        (show countAt N p 3 + countAt N p 4 + countAt N p 5 ≤ 11 by omega))
  linarith only [BN09.exceptional_card hn,hb,actual_lower hn he,P13.hpos (above hn)]

/-- Actual side by medium incidences, after removing both exceptional
rows and semiprime rows. The debit is independent of the Page alternative. -/
theorem incidence (hn : threshold ≤ N) (he : Even N) :
    0.152809892999 * H N ≤ ∑ p ∈ Unified77.free N, A81N07.hits N p := by
  let S := (missed N).filter fun p => 0 < A81N07.hits N p
  have hc : S.card ≤ (Icc 1 (Side75A09.cutoff N)).card := by
    have psmall (p : ℕ) (hp : p ∈ S) : 1 < N-p :=
      (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_sdiff.mp
        (mem_filter.mp hp).1).1).1).1).2.1
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      exact mem_Icc.mpr ⟨(psmall p hp).le,A85N11.tiny hn (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩
    intro p hp q hq eq
    have := psmall p hp
    have := psmall q hq
    dsimp only at eq
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ht : (S.card:ℝ) ≤ H N / 10^150 :=
    (Nat.cast_le.mpr hc).trans ((Nat.floor_le (show 0 ≤ Sector.tiny N by
      unfold Sector.tiny; positivity)).trans (Sector.tiny_bound hn))
  have hsum : (∑ p ∈ missed N, A81N07.hits N p) ≤ S.card := by
    rw [show (S.card:ℝ) = ∑ _p ∈ S, (1:ℝ) by simp]
    unfold S
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    split
    · have h := (A81N07.two_only hp).2
      rw [A81N07.hits,← Nat.cast_mul]
      exact_mod_cast (show Base60.b N p * u N p ≤ 1 by
        have : Base60.b N p ≤ 2 := by omega
        interval_cases (Base60.b N p) <;> omega)
    linarith
  have h := paid_lower hn he
  rw [paid,← sum_sdiff (Article169.A81N07.free_sub hn)] at h
  unfold missed at hsum
  linarith only [h,hsum,ht,P13.hpos (above hn)]

#print axioms incidence
end Incidence

open Cut87 (bill)
open C86N03 (single triple)
open B89N15 (retained)
open A90N04 (gain)

def surplus (N : ℕ) : ℝ :=
  0.040 * (C86N08.stagePairs N - 0.18470488 * H N) +
    0.02934 * (0.0718191 * H N - B76N18.cube N)

theorem surplus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ surplus N := by
  unfold surplus
  linarith only [stage hn he,(pairs hn he).1,cube hn he]

theorem marked_pairs (hn : threshold ≤ N) (he : Even N) :
    bill N (single N) - Panel87.credit N + retained N + gain N +
      0.178 * countPairs N + surplus N ≤ 0.433254334719392271 * H N := by
  have ht : triple N = A88N15.triples N := by
    ext p
    simp only [triple,single,A88N15.triples,mem_filter,and_assoc]
  have h := sum_sdiff (f:=A90N04.Ordered.excess N) (B89N04.four_single N)
  rw [B89N04.side_partition hn,ht] at h
  unfold gain surplus
  linarith only [A90N04.projection hn,h,A90N04.Ordered.triple_excess hn he,
    A90N04.four_excess hn he,B89N20.singles hn he,incidence hn he,
    B89N08.collected_lower hn he]

def zeroExtra (N : ℕ) : ℝ :=
  max 0 (0.001752886933 * H N - Tight89.margin N)

theorem zero (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N10.target N) + Tight89.margin N + zeroExtra N ≤
      0.397422462 * H N := by
  rw [zeroExtra,add_max,max_le_iff]
  constructor
  · linarith only [Tight89.zero hn he]
  linarith only [A90N16.zero_bill hn he]

/-- Choose the stronger whole lower bound before cancelling the common pair charge. -/
def directExtra (N : ℕ) : ℝ :=
  max 0 (A90N12.bonus N + 0.178 * countPairs N - credit N - 0.07968246624870250659 * H N)

theorem strongest (hn : threshold ≤ N) (he : Even N) :
    0.39022184865716597759 * H N + unusedError N + credit N + directExtra N <
      Close87.left N + 0.178 * countPairs N + 0.178 * gap N := by
  rw [directExtra,add_max,max_lt_iff]
  constructor
  · linarith only [direct hn he]
  linarith only [A90N12.sharp hn he]

def improved (N : ℕ) : ℝ := receipts N + surplus N + zeroExtra N + directExtra N

theorem exact_bound (hn : threshold ≤ N) (he : Even N) :
    improved N < 0.50245655204862629341 * H N + 0.178 * gap N := by
  have hh := A90N04.split_peak hn he
  unfold Close87.net at hh
  unfold improved receipts Tight89.credit
  linarith only [hh,B89N17.separate hn,A90N04.account hn,marked_pairs hn he,zero hn he,
    strongest hn he]

theorem strict_receipt_bound (hn : threshold ≤ N) (he : Even N) :
    receipts N < 0.50245655204862629341 * H N + 0.178 * gap N := by
  have h := exact_bound hn he
  unfold improved at h
  linarith only [h,surplus_nn hn he,show 0 ≤ zeroExtra N from le_max_left _ _,
    show 0 ≤ directExtra N from le_max_left _ _]

#print axioms marked_pairs
#print axioms exact_bound
#print axioms strict_receipt_bound

theorem sharp_pairs (hn : threshold ≤ N) (he : Even N) :
    0.17697159398215007659 * H N + A90N12.room N + 0.082 * A79N13.sideErr N +
      0.178 * A79N13.anchorErr N + prefixCredit N + directExtra N <
      Bill88.net N (survivor N) + 0.178 * countPairs N + 0.178 * gap N := by
  have hd := strongest hn he
  unfold credit A90N14.returned B89N14.rebate at hd
  unfold A90N12.room B89N12.medium Bill88.net Bill88.reserve
  linarith only [hd,(pairs hn he).2,A90N14.joint hn he,A90N14.cut hn he,A88N04.quartic hn he]

theorem sharp_survivor (hn : threshold ≤ N) (he : Even N) :
    0.097266979530677410 * H N + A90N12.bonus N + prefixCredit N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [A90N14.joint hn he,A90N14.cut hn he,A88N04.quartic hn he,A90N12.sharp hn he]

def Remaining (N : ℕ) : Prop :=
  0.50245655204862629341 * H N ≤ improved N ∨
  Bill88.net N (survivor N) + 0.178 * countPairs N ≤
    0.17697159398215007659 * H N + A90N12.room N + 0.082 * A79N13.sideErr N +
      0.178 * A79N13.anchorErr N + prefixCredit N + directExtra N ∨
  Bill88.net N (survivor N) ≤ 0.097266979530677410 * H N + A90N12.bonus N + prefixCredit N ∨
  Close90.Remaining N

theorem sharp_point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h
  · exact sub_pos.mp (show 0 < gap N by linarith only [h,exact_bound hn he])
  · exact sub_pos.mp (show 0 < gap N by linarith only [h,sharp_pairs hn he])
  · exact sub_pos.mp (show 0 < gap N by linarith only [h,sharp_survivor hn he])
  exact Close90.point hn he h

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := sharp_point hn he h
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩

#print axioms sharp_pairs
#print axioms sharp_survivor
#print axioms public_point
end Article169.B90N14
