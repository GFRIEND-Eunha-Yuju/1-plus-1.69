import Close78
import A78N05
import A78N11
import B76N11

/-! Short-window ordered triples. Recover the discarded ordered rows and
the unused part of the base bill separately, before applying a common
single-anchor bound to the surviving triples. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.A79N03
open Finset Sift Charge55 Anchor57 Base59 R70A01 Panel74
open private Article169.BP03.shape Article169.BP03.recover from Route59.P03
open private Article169.R70A01.primes Article169.R70A01.unique from R70A01
open private Article169.Panel74.three from Panel74
open private Article169.R66A12.row Article169.R66A12.row_sum from R66A12
open private Article169.R70A04.four from R70A04
variable {N p q r i : ℕ} {x : ℕ × ℕ}

def region (N : ℕ) := A77N08.region N 0.22808
def live (N : ℕ) (x : ℕ × ℕ) := BP03.orderedHits N x ∩ Base57.clean N
def reject (N : ℕ) (x : ℕ × ℕ) := BP03.orderedHits N x \ Base57.clean N
def refund (N : ℕ) := ∑ x ∈ region N, residue N x * ((reject N x).card:ℝ)
def ordered (N : ℕ) := ∑ x ∈ region N, residue N x * ((live N x).card:ℝ)

theorem refund_nonneg (N : ℕ) : 0 ≤ refund N :=
  sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

theorem split (N : ℕ) : A78N05.ordered N 0.22808 = ordered N + refund N := by
  unfold A78N05.ordered ordered refund region
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_add,add_comm,← Nat.cast_add]
  exact congrArg (fun k : ℕ => residue N x * (k:ℝ)) (card_sdiff_add_card_inter _ _).symm

def third (N p : ℕ) (x : ℕ × ℕ) := (N-p)/(x.1*x.2)

/-- The moving third-factor interval includes the loss in the clean cut. -/
theorem third_range (hn : threshold ≤ N) (hx : x ∈ region N) (hp : p ∈ live N x) :
    (third N p x).Prime ∧ x.2 < third N p x ∧ x.1*x.2*third N p x = N-p ∧
    x.1*x.2*third N p x < N ∧
    1 - 1/18384000 - level N x < V04.size N (third N p x) ∧
    V04.size N (third N p x) < 1 - level N x ∧
    0.4475099456 < V04.size N (third N p x) ∧ V04.size N (third N p x) < 0.684887799 := by
  obtain ⟨hm,hs,hl⟩ := mem_filter.mp hx
  obtain ⟨hr,hq,_,hne⟩ := Article169.R70A01.primes (mem_filter.mp hm).1
  obtain ⟨hh,hc⟩ := mem_inter.mp hp
  obtain ⟨hv,ho⟩ := mem_filter.mp hh
  obtain ⟨hd,hpr⟩ := mem_filter.mp hv
  obtain ⟨hv',hdv⟩ := mem_filter.mp hd
  rw [modulus,prod_pair hne] at hdv
  have he : x.1*x.2*third N p x = N-p := Nat.mul_div_cancel' hdv
  have pp := (mem_filter.mp (mem_filter.mp (mem_filter.mp hv').1).1).2
  have hu : N-p < N := Nat.sub_lt (zero_lt_one.trans (above hn)) pp.pos
  have hpos : (0:ℝ) < third N p x := by exact_mod_cast hpr.pos
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have eq : V04.size N (N-p) = level N x + V04.size N (third N p x) := by
    conv => lhs; rw [← he]
    unfold level V04.size
    rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (mul_ne_zero
      (by exact_mod_cast hr.ne_zero) (by exact_mod_cast hq.ne_zero)) hpos.ne',
      Real.log_mul (by exact_mod_cast hr.ne_zero) (by exact_mod_cast hq.ne_zero),add_div,add_div]
  have hu' : V04.size N (N-p) < 1 := by
    rw [V04.size,div_lt_one (Real.log_pos hN)]
    exact Real.log_lt_log (by exact_mod_cast (zero_lt_one.trans (mem_filter.mp hv').2.1))
      (by exact_mod_cast hu)
  have lo := Band59.cut hn hc
  have h0 := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).1
  unfold ordinary at h0
  have hs' := le_of_not_gt hs
  refine ⟨hpr,ho,he,he.trans_lt hu,?_,?_,?_,?_⟩
  · linarith only [eq,lo]
  · linarith only [eq,hu']
  · linarith only [eq,hl,lo]
  · unfold level at eq
    linarith only [eq,hu',h0,hs']

/-- The rejected part can be localized on the actual, unrelaxed rank-three bill. -/
private theorem common (hn : threshold ≤ N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + surplus N + unused N + refund N ≤
      R66A12.bill N (R70A04.price N) + ∑ x ∈ panel N, residue N x * BP03.orderedActual N x := by
  have h := sum_le_sum (s := active N 3) (fun _ hp ↦ Article169.Panel74.three hn hp)
  rw [sum_add_distrib,← R66A11.rankWeight,sum_comm (s := active N 3) (t := panel N)] at h
  have hw : (∑ x ∈ panel N, ∑ p ∈ active N 3,
      if p ∈ BP03.orderedHits N x then residue N x else 0) + refund N ≤
      ∑ x ∈ panel N, residue N x * BP03.orderedActual N x := by
    have sub : region N ⊆ panel N := filter_subset _ _
    have h' : refund N ≤ ∑ x ∈ panel N, residue N x * ((reject N x).card:ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
    refine (add_le_add le_rfl h').trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,← mul_add,← Nat.cast_add]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (le_max_left _ _)
    rw [add_comm,← card_sdiff_add_card_inter (BP03.orderedHits N x) (Base57.clean N)]
    refine Nat.add_le_add_left (card_le_card ?_) _
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact mem_inter.mpr ⟨hb,(mem_filter.mp (mem_filter.mp (R64A06.active_positive ha)).1).1⟩
  have hd := sum_le_sum (s := active N 4) (fun _ hp ↦ Article169.R70A04.four hp)
  rw [sum_add_distrib,← R66A11.rankWeight] at hd
  have hs : R66A13.both N ⊆ V20.survivors N := by
    intro p hp
    have ha : p ∈ BQ19.positive N := (mem_union.mp hp).elim
      R64A06.active_positive R64A06.active_positive
    exact (mem_inter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have ht : unused N = R66A12.bill N (R70A04.price N) -
      ∑ p ∈ R66A13.both N, Article169.R66A12.row N p (R70A04.price N) := by
    rw [unused,sum_sdiff_eq_sub hs,Article169.R66A12.row_sum]
  rw [R66A13.split_both] at ht
  unfold surplus
  linarith only [h,hw,hd,ht]

theorem priced (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N +
      Panel74.unused N + refund N ≤ Reduction74.cost N +
      0.000244380801652 * H N + (41/566) * totalErr N := by
  have h := common hn
  rw [← sum_filter_add_sum_filter_not (R70A01.panel N)
    (fun x => V04.size N x.2 < 0.1165)] at h
  unfold Reduction74.cost Panel74.tail
  linarith only [h,Next75A04.strip hn he]


#print axioms third_range
#print axioms priced

/-! The rank credit uses the five early side bands only.  This releases
the remaining base rows without spending the ordered residue a second time. -/
section Credits
open Real
open BQ16 (countAt)
open Base60 (b off)
open A78N16 (rebate)
open private Article169.A78N16.cover Article169.A78N16.mixed_exact from A78N16
open private Article169.A77N16.loss Article169.A77N16.loss_nn
  Article169.A77N16.shared Article169.A77N16.exact0 Article169.A77N16.shared_nn from A77N16
open private Article169.A76N13.family Article169.A76N13.loss from A76N13
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open A77N16 (mixed incidence incidence_eq gap gap_bounds)
open R70A15
open B76N16 (demand)
open Side75A15 (collisions)
open private Article169.B76N16.sides Article169.B76N16.Y Article169.B76N16.d5
  Article169.B76N16.js Article169.B76N16.limits Article169.B76N16.paid
  Article169.B76N16.panel Article169.B76N16.actual Article169.B76N16.bounds
  Article169.B76N16.mass Article169.B76N16.revenue Article169.B76N16.dense4
  Article169.B76N16.engel from B76N16
open private Article169.A76N16.sides Article169.A76N16.hit Article169.A76N16.d12
  Article169.A76N16.d34 Article169.A76N16.limits Article169.A76N16.pair11
  Article169.A76N16.kept11 Article169.A76N16.choose_cap from A76N16
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
open private Article169.Incidence75.cap Article169.Incidence75.kept
  Article169.Incidence75.bound Article169.Incidence75.separate Article169.Incidence75.margin
  Article169.Incidence75.paid_rows Article169.Incidence75.item Article169.Incidence75.core
  Article169.Incidence75.price from Incidence75
open private Article169.R70A15.budget from R70A15

local notation "sideSet" => Article169.B76N16.sides

open private Article169.A77N16.w_max from A77N16

local notation "pair11" => Article169.A76N16.pair11
local notation "item" => Article169.Incidence75.item

private theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    incidence N p + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) +
      A78N16.refund (start N p).card (sideSet N p).card (countAt N p 1) ≤
        Recovery67.extra N p + A78N11.used N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  rw [incidence_eq hv,Article169.B76N16.js hv]
  unfold Article169.Incidence75.item Article169.A76N16.pair11 A78N11.used
  by_cases hk : 2 ≤ (start N p).card
  · have hr := Article169.A78N16.cover hn hv hk
    rw [Article169.B76N16.js hv,demand,Article169.B76N16.revenue] at hr
    push_cast at hr
    simp only [← Article169.B76N16.actual,sum_add_distrib] at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦ sub_le_sub_left (Article169.B76N16.paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [hr,hi,h]
  · have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
    have hz : (start N p).card = 0 := by omega
    have hpos : 0 ≤ ∑ r ∈ start N p, ∑ q ∈ sideSet N p, R70A04.price N (r,q) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (le_max_left _ _)
        (add_nonneg (by norm_num) (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
    norm_num [hz,Nat.choose,A78N16.refund]
    exact add_nonneg (Recovery67.nonnegative hn hc) hpos

theorem aggregate (hn : threshold ≤ N) :
    mixed N - 1210 * (H N / 10^150) +
      (2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + rebate N + A78N11.release N ≤
      Finish67.spill N + Panel74.unused N := by
  have hw : mixed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, incidence N p := by
    refine Article169.Incidence75.kept hn (incidence N) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      refine le_trans ?_ (Article169.Incidence75.bound hp (show b N p ≤ 11 by omega))
      unfold incidence
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := sum_le_sum (s := off N p) fun q hq =>
        (Article169.A77N16.w_max (mem_filter.mp hq).1).2.trans (show (0.6142:ℝ) ≤ 1 by norm_num)
      simpa only [sum_const,nsmul_eq_mul,mul_one,← BQ01.card hp] using h
    · simp [incidence,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  change Side75A13.missed003 N - _ ≤ _ at h3
  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have ht := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at ht
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    point hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold rebate A78N11.release
  have hs' := A76N16.single_refund hn
  unfold outside at hs'
  linarith only [hw,h3,h04,h05,ht,h4,hv,Article169.A76N16.kept11 hn,hs']

private theorem raw (hn : threshold ≤ N) (he : Even N) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / log N) +
      3 * Base58.triples N - (698232547/28300000) * totalErr N -
      0.6142 * Article169.A77N16.shared N - Short76.cost N + rebate N + A78N11.release N + refund N <
      ((Band59.short N).card:ℝ) := by
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold Article169.A77N16.shared
  linarith only [ha,aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),Next75A19.mixed_lower_log hn he,
    QuarticEnvelope74.bound hn he,priced hn he,P13.hpos (above hn),hq]


end Credits

def net (N : ℕ) := Window78.shortNet N - refund N - A78N11.release N

theorem net_le (N : ℕ) : net N ≤ Window78.shortNet N := by
  unfold net
  linarith only [refund_nonneg N,A78N11.cold_nonneg N,A78N11.cold_le N]

theorem net_eq (N : ℕ) :
    net N = A78N05.net N 0.22808 + ordered N - Window78.shortCredit N -
      A78N03.credit N 0.22808 - A78N11.release N := by
  rw [net,Window78.shortNet,A78N05.strip_eq,split]
  ring

open private Article169.A77N16.exact0 Article169.A77N16.shared_nn
  Article169.A77N16.shared from A77N16
theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.528529 * totalErr N - net N < ((Band59.short N).card:ℝ) := by
  unfold net Window78.shortNet Window78.shortCredit A78N16.saved
  linarith only [raw hn he,Article169.A77N16.exact0 hn he,
    Article169.A77N16.shared_nn N,A78N15.lower_error hn he,A78N03.strip_price hn he,Band55.total_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.528529 * totalErr N - net N < (D b170 N:ℝ) :=
  (short hn he).trans_le (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))

#print axioms aggregate
#print axioms net_eq
#print axioms count

/-! The isolated rows give a second, independent bound.  Use the same
marked error sum for singles, pairs (including 06,07), and triples. -/
section Isolate
open Next75A17 (pairErr tripleErr pureErr)
open private Article169.Next75A17.tag Article169.Next75A17.fee Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.pair01 Article169.Next75A17.pair02 from Next75A17
open private Article169.B76N17.lower Article169.B76N17.improvedRate from B76N17
open private Article169.R70A16.loss Article169.R70A16.local_sieve
  Article169.R70A16.code Article169.R70A16.code_band Article169.R70A16.digit from R70A16
open private Article169.Side75A17.side_explicit_local from Side75A17
open private Article169.BQ17.marks Article169.BQ17.pack from Route60.Q17
local notation "feeAt" => Article169.Next75A17.fee
local notation "err3" => Article169.R70A16.loss
local notation "code3" => Article169.R70A16.code
local notation "digit3" => Article169.R70A16.digit

private theorem first (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 0 ≤ 2.43306866168 * H N + B76N17.singleErr N := by
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr : (∑ q ∈ J12a.band N 0, excess N (R70A12.wide N) q) ≤ B76N17.singleErr N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  have hm : (∑ q ∈ J12a.band N 0, R70A12.mult N q / ((q:ℝ)-1)) ≤ (BE15.budget 0:ℝ) := by
    refine le_trans ?_ (BE15.band_mass hn (by decide : 0 < 16))
    refine sum_le_sum fun q hq => div_le_div_of_nonneg_right ?_
      (sub_nonneg.mpr (by exact_mod_cast (Prime55.facts hn (hs hq)).1.one_le))
    have h0 : (0:ℝ) ≤ R70A12.gain 0 := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ R70A12.gain 0)
    exact le_trans (le_add_of_nonneg_right h0) (R70A12.factor_gain hn (by decide : 0 < 16) hq)
  have hc : (0:ℝ) ≤ (BE15.budget 0:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ BE15.budget 0)
  have ht : (12.90233953981291:ℝ) * (BE15.budget 0:ℝ) ≤ 2.43306866168 := by
    have h : (1290233953981291:ℚ)/10^14 * BE15.budget 0 ≤ 243306866168/10^11 := by decide +kernel
    have r := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at r
    linarith only [r]
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine le_trans ?_ (add_le_add ((mul_le_mul_of_nonneg_left hm hp).trans
    ((mul_le_mul_of_nonneg_right (R71A10.scale_sharp hn he) hc).trans ?_)) herr)
  · rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun q hq =>
      (Charge55.pointwise hn he (hs hq) (R70A12.wide N)).trans (add_le_add ?_ le_rfl)
    unfold scalar R70A12.mult
    exact le_of_eq (by ring)
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ht (P13.hpos (above hn)).le

private theorem mixed_upper (hn : threshold ≤ N) (he : Even N) :
    Base60.missed N ≤ 0.007172039043021 * (T09.X N * Q11.density (small N ordinary)) +
      err3 N (fun k => 8 ≤ k ∧ k ≤ 9) := by
  rw [BQ17.missed_eq hn]
  refine le_trans (Article169.R70A16.local_sieve hn he (BQ17.family_sub N) ?_)
    (add_le_add (BQ17.main_missed hn he) le_rfl)
  intro t ht
  obtain ⟨⟨s,q⟩,h,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  have hq := (mem_sdiff.mp hb).2
  have hne : q ∉ s := fun e => hq (hs e)
  have hz : Tables.level N q ≠ 0 := fun e => hq (mem_filter.mpr
    ⟨(mem_filter.mp (mem_sdiff.mp hb).1).1,e⟩)
  have eq := Article169.R70A16.code_band hs
  rw [hc] at eq
  change 8 ≤ code3 N (insert q s) ∧ code3 N (insert q s) ≤ 9
  unfold Article169.R70A16.code at eq ⊢
  rw [sum_insert hne,eq,show digit3 0 = 4 by decide]
  unfold Article169.R70A16.digit
  rw [ite_eq_right hz]
  split <;> decide

private theorem pair_loss (N : ℕ) :
    2 * feeAt N 0 + feeAt N 1 + feeAt N 4 +
      0.1475872 * feeAt N 16 + 0.2117304 * feeAt N 17 ≤ 2 * pairErr N := by
  simp only [Article169.Next75A17.fee,Next75A17.pairErr,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  have h : 0 ≤ BG08.loss N (BE07.radius N) t := abs_nonneg _
  split_ifs <;> first | omega | linarith only [h]

private theorem triple_loss (N : ℕ) :
    3 * pureErr N + 2 * err3 N (fun k => 8 ≤ k ∧ k ≤ 9) +
      err3 N (fun k => 4 ≤ k ∧ k ≤ 6) ≤ 3 * tripleErr N := by
  simp only [Next75A17.pureErr,Article169.R70A16.loss,Next75A17.tripleErr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  have h : 0 ≤ BG17.err N t := abs_nonneg _
  split_ifs <;> first | omega | linarith only [h]

theorem isolated_cost (hn : threshold ≤ N) (he : Even N) :
    ((B76N11.isolated N).card:ℝ) + BQ14.correction N + 4 * A78N17.plus00 N -
      0.1475872 * Anchor57.block N 6 - 0.2117304 * Anchor57.block N 7 +
      0.61384652058 * (H N / Real.log N) ≤
    1.819222141092 * H N + 3.00000000000003 * R70A12.markedErr N := by
  have h := B76N11.moments N
  rw [BQ16.mixed_eq] at h
  have hp := P13.hpos (above hn)
  have h0 := A78N17.price00 hn he
  rw [show BQ16.diag N 0 = (∑ p ∈ V20.survivors N, ((start N p).card.choose 2 : ℝ)) by rfl] at h0
  have h1 := Article169.Next75A17.pair01 hn he
  have h2 := Article169.Next75A17.pair02 hn he
  have h6 := Article169.B76N17.lower hn he (by decide : 4 ≤ 6) (by decide)
  have h7 := Article169.B76N17.lower hn he (by decide : 4 ≤ 7) (by decide)
  norm_num [Article169.B76N17.improvedRate,Pair74.rate,List.getD] at h6 h7
  have hbase := Article169.Next75A17.base_id N
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have he0 : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have he1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hbase,h,first hn he,hp,h0,h1,h2,h6,h7,ht,he0,he1,pair_loss N,triple_loss N,
    B76N17.joint_error hn he,R71A08.base_tight hn he,mixed_upper hn he,
    Article169.Side75A17.side_explicit_local hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem isolated_uniform (hn : threshold ≤ N) (he : Even N) :
    ((B76N11.isolated N).card:ℝ) + BQ14.correction N + 4 * A78N17.plus00 N +
      0.573850163715 * (H N / Real.log N) ≤
    1.859218497964 * H N + 3.00000000000003 * R70A12.markedErr N := by
  have h := B76N11.moments N
  rw [BQ16.mixed_eq] at h
  have hp := P13.hpos (above hn)
  have h0 := A78N17.price00 hn he
  rw [show BQ16.diag N 0 = (∑ p ∈ V20.survivors N, ((start N p).card.choose 2 : ℝ)) by rfl] at h0
  have h1 := Article169.Next75A17.pair01 hn he
  have h2 := Article169.Next75A17.pair02 hn he
  have h6 : 0 ≤ feeAt N 16 := sum_nonneg fun _ _ => abs_nonneg _
  have h7 : 0 ≤ feeAt N 17 := sum_nonneg fun _ _ => abs_nonneg _
  have hbase := Article169.Next75A17.base_id N
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have he0 : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have he1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hbase,h,first hn he,hp,h0,h1,h2,h6,h7,ht,he0,he1,pair_loss N,triple_loss N,
    B76N17.joint_error hn he,R71A08.base_tight hn he,mixed_upper hn he,
    Article169.Side75A17.side_explicit_local hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

end Isolate
#print axioms isolated_cost

/-! Retain the un-ordered mass on each adjacent strip.  The ordered
incidences in these strips cannot recur in the target region. -/
section Lower
open private Article169.Next75A18.limits from Next75A18
open private Article169.A78N03.slab Article169.A78N03.bill Article169.A78N03.Earn
  Article169.A78N03.piece1 Article169.A78N03.piece2 Article169.A78N03.piece3
  Article169.A78N03.piece4 Article169.A78N03.piece5 Article169.A78N03.piece6
  Article169.A78N03.piece7 Article169.A78N03.piece8 from A78N03
local notation "slab" => Article169.A78N03.slab
local notation "earned" => Article169.A78N03.Earn

def debit (N : ℕ) (S : Finset (ℕ × ℕ)) := ∑ z ∈ S, residue N z * Anchor57.actual N z

private theorem block_sub (hn : threshold ≤ N) (hi : i = 6 ∨ i = 7) :
    pairs N i ⊆ slab N (Range52.edge i) (Range52.edge (i+1)) := by
  intro z hz
  obtain ⟨hm,hne⟩ := mem_filter.mp hz
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  obtain ⟨hl,hu⟩ := Article169.Next75A18.limits hn (by omega : i < 16) hq
  have h1 : 0.16675 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.1953125 := by
    rcases hi with rfl|rfl <;> norm_num [Range52.edge,Tables.edges,List.getD] at hl hu <;>
      constructor <;> linarith only [hl,hu]
  have hf := F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hqN : z.2 < N := hf.2.2.trans_le (show Cut.z N 0.2945 ≤ N from
    Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hN
      (by norm_num : (0.2945:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨hr,V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqN,hf.1⟩,
      (mem_filter.mp (mem_filter.mp hq).1).2,?_,?_⟩⟩,hne⟩,?_⟩,hl,hu⟩
  · unfold shifted
    linarith only [h1]
  · linarith only [h1]
  · unfold level
    linarith only [(BM19.band_size hr).2,h1]

private theorem residue_low {a b c : ℝ} (hx : x ∈ slab N a b) (hb : b ≤ 0.2945)
    (hc : c ≤ 1) (h : c*(0.178+0.087032) ≤ 0.087032+a-161/750) :
    c ≤ residue N x := by
  obtain ⟨hm,hl,hu⟩ := mem_filter.mp hx
  have hv := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).1
  unfold ordinary at hv
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hv]
  have hq := hu.le.trans hb
  refine le_trans ?_ (le_max_right _ _)
  unfold R70A01.fee R70A04.price R70A04.share R66A12.high BN11.price Base57.pay Base57.y
  rw [max_eq_left (sub_nonpos.mpr hq),max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),
    max_eq_right (sub_nonneg.mpr hq),← sub_div,le_div_iff₀ hd]
  linarith only [h,hl,mul_nonneg (sub_nonneg.mpr hc)
    (show 0 ≤ V04.size N x.1 - 0.087032 by linarith only [hv])]

private theorem pay_block (hn : threshold ≤ N) (hi : i = 6 ∨ i = 7) {a b c : ℝ}
    (hs : Range52.edge i = a) (ht : Range52.edge (i+1) = b) (hb : b ≤ 0.2945)
    (hc : c ≤ 1) (h : c*(0.178+0.087032) ≤ 0.087032+a-161/750) :
    c * Anchor57.block N i ≤ debit N (slab N a b) := by
  have hsub := block_sub hn hi
  rw [hs,ht] at hsub
  rw [Anchor57.block,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun z => Panel74.residue N z * Anchor57.actual N z) ?_)
  · refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (residue_low (hsub hz) hb hc h) ?_
    rw [Anchor57.actual,← Prime55.count_eq]
    exact Nat.cast_nonneg _
  · intro z hz _
    refine mul_nonneg (le_max_left _ _) ?_
    rw [Anchor57.actual,← Prime55.count_eq]
    exact Nat.cast_nonneg _

theorem earlier (hn : threshold ≤ N) :
    0.1475872 * Anchor57.block N 6 + 0.2117304 * Anchor57.block N 7 ≤
      A76N11.mass N true + A76N11.missed N true + B76N03.mass N + B76N03.missed N := by
  have h6 := pay_block hn (i := 6) (Or.inl rfl) (a := 0.16675) (b := 0.18375)
    (c := 0.1475872) (by norm_num [Range52.edge,Tables.edges,List.getD])
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by norm_num) (by norm_num) (by norm_num)
  have h7 := pay_block hn (i := 7) (Or.inr rfl) (a := 0.18375) (b := 0.1953125)
    (c := 0.2117304) (by norm_num [Range52.edge,Tables.edges,List.getD])
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by norm_num) (by norm_num) (by norm_num)
  have e : A76N11.strip N true = slab N 0.16675 0.18375 := by
    ext z
    simp [A76N11.strip,Article169.A78N03.slab]
  rw [add_assoc (A76N11.mass N true + _),A76N11.actual_eq,B76N03.actual_eq,e]
  exact add_le_add h6 h7

private def Cost (N : ℕ) (a b c : ℝ) : Prop :=
  c * H N ≤ debit N (slab N a b) + 0.523 * A78N03.refund N (slab N a b)

private theorem cell {a b m e d : ℝ} (h : earned N a b m e) (hb : b ≤ 0.2945)
    (hd : 0 ≤ d) (hm : d ≤ 0.523*m) (hd' : d*(0.2945/3) ≤ 0.087032+a-161/750) :
    Cost N a b (d*e) := by
  have h0 : d * Article169.A78N03.bill N a b ≤ debit N (slab N a b) := by
    rw [Article169.A78N03.bill,mul_sum]
    refine sum_le_sum fun z hz => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · obtain ⟨hx,hl,hu⟩ := mem_filter.mp hz
      have hv := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1
      unfold ordinary at hv
      have hd0 : 0 < 0.178 + V04.size N z.1 := by linarith only [hv]
      have hq := hu.le.trans hb
      refine le_trans ?_ (le_max_right _ _)
      unfold R70A01.fee R70A04.price R70A04.share R66A12.high BN11.price Base57.pay Base57.y
      rw [max_eq_left (sub_nonpos.mpr hq),max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),
        max_eq_right (sub_nonneg.mpr hq),← sub_div,← mul_div_assoc,div_le_div_iff_of_pos_right hd0]
      linarith only [hd',hl,hv]
    · rw [Anchor57.actual,← Prime55.count_eq]
      exact Nat.cast_nonneg _
  unfold Cost
  unfold Article169.A78N03.Earn at h
  rcases le_total (e*H N) (Article169.A78N03.bill N a b) with hl|hl
  · linarith only [mul_le_mul_of_nonneg_left hl hd,h0,A78N03.refund_nonneg N (slab N a b)]
  linarith only [h,h0,mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hl)]

private theorem splice {a b c x y : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : Cost N a b x) (g : Cost N b c y) : Cost N a c (x+y) := by
  have split (f : ℕ × ℕ → ℝ) :
      (∑ z ∈ slab N a c, f z) = (∑ z ∈ slab N a b, f z) + ∑ z ∈ slab N b c, f z := by
    rw [← sum_filter_add_sum_filter_not _ (fun z => V04.size N z.2 < b)]
    congr 1
    · refine sum_congr ?_ (fun _ _ => rfl)
      ext z
      simp only [Article169.A78N03.slab,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h =>
        ⟨⟨h.1,h.2.1,h.2.2.trans_le hbc⟩,h.2.2⟩⟩
    · refine sum_congr ?_ (fun _ _ => rfl)
      ext z
      simp only [Article169.A78N03.slab,mem_filter,not_lt]
      exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h =>
        ⟨⟨h.1,hab.trans h.2.1,h.2.2⟩,h.2.1⟩⟩

  unfold Cost debit A78N03.refund at *
  rw [split,split]
  linarith only [h,g]

theorem forced (hn : threshold ≤ N) :
    0.17699260660 * H N ≤ B76N08.amount N true + A77N08.amount N 0.22808 true +
      0.523 * A78N03.credit N 0.22808 := by
  have h1 := cell (Article169.A78N03.piece1 hn) (d := 0.689417657045)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := cell (Article169.A78N03.piece2 hn) (d := 0.742102292020)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := cell (Article169.A78N03.piece3 hn) (d := 0.794786926994)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := cell (Article169.A78N03.piece4 hn) (d := 0.847471561969)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := cell (Article169.A78N03.piece5 hn) (d := 0.900156196943)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := cell (Article169.A78N03.piece6 hn) (d := 0.930716468590)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := cell (Article169.A78N03.piece7 hn) (d := 0.961276740237)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := cell (Article169.A78N03.piece8 hn) (d := 0.992244482173)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha := splice (by norm_num) (by norm_num)
    (splice (by norm_num) (by norm_num) h1 h2) (splice (by norm_num) (by norm_num) h3 h4)
  have hb := splice (by norm_num) (by norm_num)
    (splice (by norm_num) (by norm_num) h5 h6) (splice (by norm_num) (by norm_num) h7 h8)
  change _ ≤ debit N (slab N 0.1953125 0.216) + debit N (slab N 0.216 0.22808) +
    0.523 * (A78N03.refund N (slab N 0.1953125 0.216) + A78N03.refund N (slab N 0.216 0.22808))
  unfold Cost at ha hb
  linarith only [ha,hb,P13.hpos (above hn)]

end Lower
#print axioms earlier
#print axioms forced

/-! For a retained order, the larger side is too large to occur on the
base panel. Its entire base row is therefore the single smaller side. -/
open private Article169.R70A04.upper from R70A04
local notation "rows" => R66A12.panel
local notation "rowCost" => Article169.R66A12.row

theorem only_paid_side (hn : threshold ≤ N) (hx : x ∈ region N) (hp : p ∈ live N x)
    {y : ℕ × ℕ} (hy : y ∈ rows N (R70A04.price N)) (hd : modulus {y.1,y.2} ∣ N-p) :
    y = x := by
  obtain ⟨hm,hf⟩ := mem_filter.mp hy
  obtain ⟨hprod,hne⟩ := mem_filter.mp hm
  obtain ⟨hr,hq⟩ := mem_product.mp hprod
  obtain ⟨hl,hs⟩ := Article169.BP03.shape (mem_filter.mp (mem_filter.mp hx).1).1
    (mem_inter.mp hp).1
  rw [modulus,prod_pair hne] at hd
  have hr' : y.1 ∈ start N p := mem_filter.mpr ⟨hr,dvd_trans (dvd_mul_right _ _) hd⟩
  rw [hs,mem_singleton] at hr'
  have hpos := (mem_filter.mp (mem_inter.mp (mem_inter.mp hp).2).1).2.1
  have hq' : y.2 ∈ (N-p).primeFactorsList := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp
    (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (V04.mem_band.mp hq).1).2,
      dvd_trans (dvd_mul_left _ _) hd,(zero_lt_one.trans hpos).ne'⟩)
  rw [hl] at hq'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq'
  refine Prod.ext hr' ?_
  rcases hq' with e|e|e
  · exact (hne (hr'.trans e.symm)).elim
  · exact e
  · have h := Article169.R70A04.upper N y.1 y.2 hf
    change y.2 = third N p x at e
    rw [e] at h
    linarith only [h,(third_range hn hx hp).2.2.2.2.2.2.1]

private theorem price_nn (N : ℕ) (x : ℕ × ℕ) : 0 ≤ R70A04.price N x :=
  div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))

theorem row_eq (hn : threshold ≤ N) (hx : x ∈ region N) (hp : p ∈ live N x) :
    rowCost N p (R70A04.price N) = R70A04.price N x := by
  have hd := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_inter.mp hp).1).1).1).2
  unfold Article169.R66A12.row
  rw [sum_eq_single x]
  · exact ite_eq_left hd
  · intro y hy hne
    exact ite_eq_right fun h => hne (only_paid_side hn hx hp hy h)
  · intro h
    rw [ite_eq_left hd]
    refine le_antisymm (le_of_not_gt fun hf => h ?_) (price_nn N x)
    obtain ⟨hw,hne⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1
    obtain ⟨hr,hq⟩ := mem_product.mp hw
    obtain ⟨hq',hnd,hlo,_⟩ := V04.mem_band.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,V04.mem_band.mpr
      ⟨hq',hnd,hlo,Article169.R70A04.upper N x.1 x.2 hf⟩⟩,hne⟩,hf⟩

def occupied (N : ℕ) := (region N).biUnion (live N)
def paid (N : ℕ) := ∑ p ∈ occupied N, rowCost N p (R70A04.price N)

theorem occupied_active (hn : threshold ≤ N) : occupied N ⊆ active N 3 := by
  intro p hp
  obtain ⟨x,hx,hh⟩ := mem_biUnion.mp hp
  exact Article169.BP03.recover hn (mem_filter.mp (mem_filter.mp hx).1).1
    (mem_inter.mp hh).1 (mem_inter.mp hh).2

theorem paid_eq (hn : threshold ≤ N) :
    paid N = ∑ x ∈ region N, R70A04.price N x * ((live N x).card:ℝ) := by
  have hd : Set.PairwiseDisjoint (↑(region N) : Set (ℕ × ℕ)) (live N) := by
    intro x hx y hy he
    exact disjoint_left.mpr fun p hp hq ↦ he
      (Article169.R70A01.unique (mem_filter.mp hx).1 (mem_inter.mp hp).1
        (mem_filter.mp hy).1 (mem_inter.mp hq).1)
  rw [paid,occupied,sum_biUnion hd]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_congr rfl (fun _ hp => row_eq hn hx hp),sum_const,nsmul_eq_mul,mul_comm]

private theorem region_sub (N : ℕ) : region N ⊆ B76N11.window N := by
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by linarith only [le_of_not_gt (mem_filter.mp hx).2.1]⟩

/-- The complement is measurable on the actual isolated pool. -/
def unoccupied (N : ℕ) := B76N11.isolated N \ B76N11.pool N
def discount (N : ℕ) := ∑ x ∈ B76N11.window N,
  (1 - Panel74.residue N x) * BP03.orderedActual N x

theorem distribution (N : ℕ) :
    Next75A18.tailFrom N 0.1345 + discount N + ((unoccupied N).card:ℝ) =
      ((B76N11.isolated N).card:ℝ) := by
  have hd : Set.PairwiseDisjoint (↑(B76N11.window N) : Set (ℕ × ℕ)) (BP03.orderedHits N) := by
    intro x hx y hy he
    exact disjoint_left.mpr fun p hp hq ↦ he
      (Article169.R70A01.unique (mem_filter.mp hx).1 hp (mem_filter.mp hy).1 hq)
  have hw : Next75A18.tailFrom N 0.1345 + discount N = ((B76N11.pool N).card:ℝ) := by
    rw [B76N11.pool,card_biUnion hd,Nat.cast_sum,discount,Next75A18.tailFrom]
    simp only [not_lt]
    change (∑ x ∈ B76N11.window N, Panel74.residue N x * BP03.orderedActual N x) + _ = _
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold BP03.orderedActual
    ring
  rw [hw,add_comm,← Nat.cast_add,unoccupied,card_sdiff_add_card_eq_card (B76N11.isolate N)]

private theorem residue_cap (hx : x ∈ panel N) :
    residue N x + R70A04.price N x ≤ 1 := by
  have hl := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1
  unfold ordinary at hl
  have hb : R70A04.price N x ≤ 1 := by
    rw [R70A04.price,div_le_one (by linarith only [hl])]
    unfold R70A04.share
    have hhigh : 0 ≤ R66A12.high N x.2 := le_max_left _ _
    exact max_le (by linarith only [hl]) (by linarith only [hl,hhigh])
  unfold Panel74.residue
  rw [← le_sub_iff_add_le]
  exact max_le (by linarith only [hb]) (by linarith only [(fee_bounds hx).2])

theorem paid_le (hn : threshold ≤ N) : paid N ≤ discount N := by
  rw [paid_eq hn]
  have h (x : ℕ × ℕ) (hx : x ∈ B76N11.window N) :
      R70A04.price N x ≤ 1 - residue N x := by
    linarith only [residue_cap (mem_filter.mp hx).1]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (region_sub N)
    (f := fun x => (1 - Panel74.residue N x) * BP03.orderedActual N x)
    (fun x hx _ => mul_nonneg ((price_nn _ _).trans (h x hx)) (Nat.cast_nonneg _)))
  refine sum_le_sum fun x hx => mul_le_mul (h x (region_sub N hx))
    (Nat.cast_le.mpr (card_le_card inter_subset_left)) (Nat.cast_nonneg _)
    ((price_nn _ _).trans (h x (region_sub N hx)))

#print axioms only_paid_side
#print axioms paid_le

def previous (N : ℕ) := A76N11.missed N true + B76N03.missed N + B76N08.missed N +
  A77N08.missed N 0.22808

def reserve (N : ℕ) := Next75A18.mass N + A76N03.mass N + A78N05.corner N +
  discount N + ((unoccupied N).card:ℝ) + BQ14.correction N + 4 * A78N17.plus00 N

theorem reserve_le (hn : threshold ≤ N) : paid N ≤ reserve N := by
  have h1 : 0 ≤ Next75A18.mass N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
  have h2 : 0 ≤ A76N03.mass N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
  have h3 : 0 ≤ A78N05.corner N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
  unfold reserve
  linarith only [paid_le hn,h1,h2,h3,BQ14.correction_nonneg N,A78N17.plus_nonneg N,
    Nat.cast_nonneg (α:=ℝ) (unoccupied N).card]

/-- A common bound for the ordered region and all the unspent mass.
The four earlier missing charges cancel when this is used in the short window. -/
theorem region_upper (hn : threshold ≤ N) (he : Even N) :
    A78N05.ordered N 0.22808 + reserve N + 0.61384652058 * (H N / Real.log N) ≤
      1.642229534492 * H N + 3.00000000000003 * R70A12.markedErr N +
      previous N + 0.523 * A78N03.credit N 0.22808 := by
  have hs : A78N05.ordered N 0.216 = A77N08.ordered N 0.22808 + A78N05.ordered N 0.22808 :=
    A77N08.split_ordered (show A77N08.Valid 0.22808 by norm_num [A77N08.Valid]) N
  have h := distribution N
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,B76N03.split] at h
  unfold reserve previous
  linarith only [h,hs,B76N08.split_tail N,A78N05.exact_ordered N
    (show A77N08.Valid 0.216 by norm_num [A77N08.Valid]),A77N08.ordered_eq N 0.22808,
    earlier hn,forced hn,isolated_cost hn he]

def balance (N : ℕ) :=
  A77N08.outside N 0.22808 - Rank75.credit N - 0.10597 * Next75A15.singlePairs N -
    Next75A01.missed N 0.1345 - A78N05.saved N - (409/566) * B76N08.error N -
    Window78.shortCredit N - A78N11.release N - 0.477 * A78N03.credit N 0.22808 -
    refund N - reserve N

theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    net N + 0.61384652058 * (H N / Real.log N) ≤
      balance N + 1.642229534492 * H N + 3.00000000000003 * R70A12.markedErr N := by
  have h := region_upper hn he
  unfold previous at h
  rw [net_eq]
  unfold A78N05.net A78N05.base balance
  linarith only [h,split N]

theorem reduced_count (hn : threshold ≤ N) (he : Even N) :
    (-1.64036724674358766) * H N + 1.25129652470080076 * (H N / Real.log N) -
      29.528529 * totalErr N - 3.00000000000003 * R70A12.markedErr N -
      balance N < (D b170 N:ℝ) := by
  linarith only [count hn he,net_upper hn he]

#print axioms reserve_le
#print axioms region_upper
#print axioms net_upper
#print axioms reduced_count

def outsidePairs (N : ℕ) :=
  (rows N (R70A04.price N) \ B76N08.strip N) \ A77N08.strip N 0.22808

def outsideRow (N p : ℕ) := ∑ x ∈ outsidePairs N,
  if modulus {x.1,x.2} ∣ N-p then R70A04.price N x else 0

def other (N : ℕ) := ∑ p ∈ V20.survivors N \ occupied N, outsideRow N p

theorem exact_outside (hn : threshold ≤ N) :
    A77N08.outside N 0.22808 = other N + paid N := by
  have hs : occupied N ⊆ V20.survivors N := by
    intro p hp
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hp
    exact (mem_inter.mp (mem_inter.mp h).2).1
  have ht : (∑ p ∈ V20.survivors N, outsideRow N p) = A77N08.outside N 0.22808 := by
    unfold outsideRow outsidePairs A77N08.outside
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Anchor57.actual,← Prime55.count_eq,S14.count,mul_comm,← nsmul_eq_mul,
      ← sum_const,sum_filter]
  rw [← ht,other,sum_sdiff_eq_sub hs,sub_add_eq_add_sub]
  have hw : (∑ p ∈ occupied N, outsideRow N p) = paid N := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨x,hx,hh⟩ := mem_biUnion.mp hp
    have hl := le_of_not_gt (mem_filter.mp hx).2.1
    have sub : outsidePairs N ⊆ rows N (R70A04.price N) := sdiff_subset.trans sdiff_subset
    unfold outsideRow Article169.R66A12.row
    refine sum_subset sub fun y hy h => ite_eq_right fun hd => ?_
    have e := only_paid_side hn hx hh hy hd
    subst y
    exact h (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy,
      fun h1 => by linarith only [hl,(mem_filter.mp h1).2.2]⟩,
      fun h2 => by linarith only [hl,(mem_filter.mp h2).2.2]⟩)
  rw [hw,add_sub_cancel_right]

/-- No positive part is needed in this region. -/
theorem price_exact (hx : x ∈ region N) :
    residue N x + R70A04.price N x = R70A01.fee N x := by
  have hl := (BM19.band_size (mem_product.mp (mem_filter.mp
    (mem_filter.mp (mem_filter.mp hx).1).1).1).1).1
  unfold ordinary at hl
  have hs := le_of_not_gt (mem_filter.mp hx).2.1
  have he : Base57.pay N x.2 ≤ 0.06642 :=
    max_le (by norm_num) (by unfold Base57.y; linarith only [hs])
  have hh : 0 ≤ R66A12.high N x.2 := le_max_left _ _
  have hm : R70A04.price N x ≤ R70A01.fee N x := by
    unfold R70A04.price R70A01.fee R70A04.share BN11.price
    exact div_le_div_of_nonneg_right (max_le (by linarith only [hl,he])
      (by linarith only [hl,he,hh])) (by linarith only [hl])
  rw [Panel74.residue,max_eq_right (sub_nonneg.mpr hm),sub_add_cancel]

def gross (N : ℕ) :=
  ∑ x ∈ region N, R70A01.fee N x * ((live N x).card:ℝ)

theorem gross_eq (hn : threshold ≤ N) : gross N = ordered N + paid N := by
  rw [paid_eq hn,ordered,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← add_mul,price_exact hx]

def otherNet (N : ℕ) :=
  other N - Rank75.credit N - 0.10597 * Next75A15.singlePairs N -
    Next75A01.missed N 0.1345 - A78N05.saved N - (409/566) * B76N08.error N -
    Window78.shortCredit N - A78N11.release N - A78N03.credit N 0.22808 - previous N

/-- Only one fee per retained triple. Every base row in otherNet is disjoint
from these triples, and no rejected ordered row remains. -/
theorem exact_net (hn : threshold ≤ N) : net N = otherNet N + gross N := by
  rw [net_eq,gross_eq hn]
  unfold otherNet previous A78N05.net A78N05.base
  rw [exact_outside hn]
  ring

theorem gross_upper (hn : threshold ≤ N) (he : Even N) :
    gross N + refund N + 0.61384652058 * (H N / Real.log N) ≤
      1.642229534492 * H N + 3.00000000000003 * R70A12.markedErr N +
      previous N + 0.523 * A78N03.credit N 0.22808 := by
  linarith only [split N,region_upper hn he,reserve_le hn,gross_eq hn]

#print axioms exact_outside
#print axioms exact_net
#print axioms gross_upper

/-- Count every actual ordered incidence, with no missing-charge or
credit term on the right. The earlier and upper corner rows are retained. -/
def offRegion (N : ℕ) :=
  ∑ x ∈ B76N11.window N \ region N, BP03.orderedActual N x

def rejectedCount (N : ℕ) := ∑ x ∈ region N, ((reject N x).card:ℝ)

theorem all_rows (N : ℕ) :
    ((occupied N).card:ℝ) + rejectedCount N + offRegion N + ((unoccupied N).card:ℝ) =
      ((B76N11.isolated N).card:ℝ) := by
  have hd : Set.PairwiseDisjoint (↑(region N) : Set (ℕ × ℕ)) (live N) := by
    intro x hx y hy he
    exact disjoint_left.mpr fun p hp hq ↦ he
      (Article169.R70A01.unique (mem_filter.mp hx).1 (mem_inter.mp hp).1
        (mem_filter.mp hy).1 (mem_inter.mp hq).1)
  have h : ((occupied N).card:ℝ) + rejectedCount N =
      ∑ x ∈ region N, BP03.orderedActual N x := by
    rw [occupied,card_biUnion hd,Nat.cast_sum,rejectedCount,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [add_comm,← Nat.cast_add,live,reject,card_sdiff_add_card_inter]
    rfl
  rw [h,offRegion,sum_sdiff_eq_sub (region_sub N),← add_sub_assoc,add_comm (∑ x ∈ region N, BP03.orderedActual N x),add_sub_cancel_right]
  have hw : Set.PairwiseDisjoint (↑(B76N11.window N) : Set (ℕ × ℕ)) (BP03.orderedHits N) := by
    intro x hx y hy he
    exact disjoint_left.mpr fun p hp hq ↦ he
      (Article169.R70A01.unique (mem_filter.mp hx).1 hp (mem_filter.mp hy).1 hq)
  have he : (∑ x ∈ B76N11.window N, BP03.orderedActual N x) = ((B76N11.pool N).card:ℝ) := by
    rw [B76N11.pool,card_biUnion hw,Nat.cast_sum]
    rfl
  rw [he,add_comm,← Nat.cast_add,unoccupied,card_sdiff_add_card_eq_card (B76N11.isolate N)]

theorem uniform (hn : threshold ≤ N) (he : Even N) :
    ((occupied N).card:ℝ) + rejectedCount N + offRegion N + ((unoccupied N).card:ℝ) +
      BQ14.correction N + 4 * A78N17.plus00 N + 0.573850163715 * (H N / Real.log N) ≤
      1.859218497964 * H N + 3.00000000000003 * R70A12.markedErr N := by
  rw [all_rows]
  exact isolated_uniform hn he

#print axioms uniform
/-- Exact logarithmic saving on the live rows below size 0.2945. -/
def saving (N : ℕ) := ∑ x ∈ region N,
  (Base57.pay N x.2 / (0.178 + V04.size N x.1)) * ((live N x).card:ℝ)

theorem full_price (N : ℕ) : gross N + saving N = ((occupied N).card:ℝ) := by
  have hd : Set.PairwiseDisjoint (↑(region N) : Set (ℕ × ℕ)) (live N) := by
    intro x hx y hy he
    exact disjoint_left.mpr fun p hp hq ↦ he
      (Article169.R70A01.unique (mem_filter.mp hx).1 (mem_inter.mp hp).1
        (mem_filter.mp hy).1 (mem_inter.mp hq).1)
  rw [occupied,card_biUnion hd,Nat.cast_sum,gross,saving,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hl := (BM19.band_size (mem_product.mp (mem_filter.mp
    (mem_filter.mp (mem_filter.mp hx).1).1).1).1).1
  unfold ordinary at hl
  have hpos : 0 < 0.178 + V04.size N x.1 := by linarith only [hl]
  rw [← add_mul,R70A01.fee,BN11.price,← add_div,sub_add_cancel,div_self hpos.ne',one_mul]

theorem standalone (hn : threshold ≤ N) (he : Even N) :
    A78N05.ordered N 0.22808 + paid N + saving N + offRegion N +
      ((unoccupied N).card:ℝ) + BQ14.correction N + 4 * A78N17.plus00 N +
      0.573850163715 * (H N / Real.log N) ≤
      1.859218497964 * H N + 3.00000000000003 * R70A12.markedErr N := by
  have h : refund N ≤ rejectedCount N := by
    refine sum_le_sum fun x hx => mul_le_of_le_one_left (Nat.cast_nonneg _) ?_
    linarith only [residue_cap (mem_filter.mp hx).1,price_nn N x]
  linarith only [h,full_price N,split N,gross_eq hn,uniform hn he]

#print axioms standalone
end Article169.A79N03
