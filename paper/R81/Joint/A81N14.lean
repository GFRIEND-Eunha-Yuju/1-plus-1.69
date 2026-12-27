import Close80
import A80N03

/-! Work before the two ranks are projected to different panels.
Every small side pays its actual residue, and the central strip also
pays its base. Keep the resulting signed row and all unused incidences. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A81N14
open Finset Sift Charge55 Base59 Anchor57 R70A01 Panel74
open R66A13 (both)
open private Article169.R66A12.hit from R66A12
open private Article169.A79N01.factors Article169.A79N01.divisor
  Article169.A79N01.cofactor from A79N01
open private Article169.A80N03.key_panel from A80N03
variable {N p j q r : ℕ} {x : ℕ × ℕ}

def paidKeys (N : ℕ) := (panel N).filter fun x => V04.size N x.2 < 0.222

def paid (N : ℕ) (x : ℕ × ℕ) :=
  if V04.size N x.2 < 0.1953125 then residue N x else A79N08.weight N x

def incidence (N p : ℕ) := ∑ x ∈ paidKeys N,
  if modulus {x.1,x.2} ∣ N-p then paid N x else 0

def gross (N : ℕ) := ∑ x ∈ paidKeys N, paid N x * Anchor57.actual N x

def unused (N : ℕ) := ∑ p ∈ V20.survivors N \ both N, incidence N p

def toll (N p q : ℕ) :=
  if V04.size N q < 0.1953125 then max (Base57.pay N q / R66A11.cap N p)
    (1 - (589/6000) / R66A11.cap N p)
  else if V04.size N q < 0.222 then 1 else Base57.pay N q / R66A11.cap N p

def row (N p : ℕ) := 1 - ∑ q ∈ rest N p, toll N p q

private theorem surv (hp : p ∈ both N) : p ∈ V20.survivors N := by
  have ha : p ∈ BQ19.positive N :=
    (mem_union.mp hp).elim R64A06.active_positive R64A06.active_positive
  exact (mem_inter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1

private theorem side_low (hp : p ∈ active N j) (hq : q ∈ rest N p) : shifted ≤ V04.size N q := by
  obtain ⟨hpool,hr⟩ := mem_filter.mp
    (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  obtain ⟨hm,ha⟩ := mem_sdiff.mp hq
  have he : start N p = (N-p).primeFactors.filter fun t ↦ Tables.level N t = 0 :=
    (J12a.band_hits (by decide) hpool hr).symm
  apply le_of_not_gt
  intro hl
  apply ha
  rw [he]
  exact mem_filter.mpr ⟨hm,(Q01.level_zero_iff N q).mpr hl⟩

private theorem cap_pos (N p : ℕ) : 0 < R66A11.cap N p :=
  add_pos_of_pos_of_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))

private theorem key (hx : x ∈ paidKeys N) : x ∈ A79N01.keys N := by
  obtain ⟨ha,hu⟩ := mem_filter.mp hx
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  obtain ⟨hp,hd,hl,_⟩ := V04.mem_band.mp hs
  have h := (BM19.band_size hr).1
  unfold ordinary at h
  have hpos : 0 < R70A04.price N x := by
    unfold R70A04.price R70A04.share R66A12.high
    rw [max_eq_left (show V04.size N x.2 - 0.2945 ≤ 0 by linarith only [hu])]
    exact div_pos (lt_max_of_lt_right (by norm_num)) (by linarith)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨hr,V04.mem_band.mpr ⟨hp,hd,hl,by linarith only [hu]⟩⟩,hne⟩,hpos⟩

private theorem paid_nn (hx : x ∈ paidKeys N) : 0 ≤ paid N x := by
  unfold paid
  split
  · exact le_max_left _ _
  exact add_nonneg (mem_filter.mp (key hx)).2.le (le_max_left _ _)

theorem unused_nn (N : ℕ) : 0 ≤ unused N :=
  sum_nonneg fun _ _ => sum_nonneg fun _ hx => ite_nonneg (paid_nn hx) le_rfl

private theorem toll_eq (hr : start N p = {r}) (hq : V04.size N q < 0.222) :
    toll N p q = Base57.pay N q / R66A11.cap N p + paid N (r,q) := by
  have hd := cap_pos N p
  rw [R66A11.cap,hr,sum_singleton] at hd
  have he : R70A01.fee N (r,q) = 1 - Base57.pay N q / (0.178 + V04.size N r) := by
    unfold R70A01.fee BN11.price
    dsimp only
    rw [sub_div,div_self hd.ne']
  have hf : R70A04.price N (r,q) = (589/6000) / (0.178 + V04.size N r) := by
    unfold R70A04.price R70A04.share R66A12.high
    dsimp only
    rw [max_eq_left (show V04.size N q - 0.2945 ≤ 0 by linarith only [hq])]
    norm_num
  unfold toll paid A79N08.weight Panel74.residue
  dsimp only
  rw [R66A11.cap,hr,sum_singleton,he,hf]
  by_cases hs : V04.size N q < 0.1953125
  · rw [ite_eq_left hs,ite_eq_left hs,add_max,add_zero]
    congr 1
    ring
  rw [ite_eq_right hs,ite_eq_right hs,ite_eq_left hq]
  have hr' : r ∈ start N p := by simp [hr]
  have hl := (BM19.start_size hr').1
  unfold ordinary at hl
  have hpos : Base57.pay N q / (0.178 + V04.size N r) +
      (589/6000) / (0.178 + V04.size N r) ≤ 1 := by
    rw [← add_div,div_le_one hd,Base57.pay,Base57.y]
    rw [max_eq_right (by linarith only [hq] : (0:ℝ) ≤ 0.2945 - V04.size N q)]
    linarith only [hl,hs]
  rw [max_eq_right (by linarith only [hpos])]
  ring

private theorem row_exact (hn : threshold ≤ N) (hp : p ∈ active N j) :
    BM19.boosted N p / R66A11.cap N p = row N p + incidence N p := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  let T := (rest N p).filter fun q => V04.size N q < 0.222
  let K := (paidKeys N).filter fun x => modulus {x.1,x.2} ∣ N-p
  have he : K = {r} ×ˢ T := by
    ext x
    constructor
    · intro hx
      obtain ⟨hk,hd⟩ := mem_filter.mp hx
      have hm := key hk
      have ha : x.1 ∈ start N p := mem_filter.mpr ⟨(Article169.A79N01.factors hm).1,
        dvd_trans (dvd_mul_right _ _) (Article169.A79N01.divisor hm hd)⟩
      rw [hr] at ha
      exact mem_product.mpr ⟨ha,mem_filter.mpr
        ⟨(Article169.A79N01.cofactor hm hp hd).1,(mem_filter.mp hk).2⟩⟩
    · intro hx
      obtain ⟨ha,hb⟩ := mem_product.mp hx
      obtain ⟨hs,hu⟩ := mem_filter.mp hb
      have ha' : x.1 ∈ start N p := hr.symm ▸ ha
      obtain ⟨hm,hd⟩ := Article169.R66A12.hit hp ha' hs (side_low hp hs)
        (by linarith only [hu])
      have ht : x ∈ A79N01.keys N := by
        refine mem_filter.mpr ⟨hm,?_⟩
        unfold R70A04.price R70A04.share R66A12.high
        rw [max_eq_left (show V04.size N x.2 - 0.2945 ≤ 0 by linarith only [hu])]
        exact div_pos (lt_max_of_lt_right (by norm_num))
          (add_pos_of_pos_of_nonneg (by norm_num)
            (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Article169.A80N03.key_panel ht,hu⟩,hd⟩
  have hi : incidence N p = ∑ q ∈ T, paid N (r,q) := by
    rw [incidence,← sum_filter]
    change ∑ x ∈ K, paid N x = _
    rw [he,sum_product,sum_singleton]
  have ht : (∑ q ∈ rest N p, toll N p q) =
      (∑ q ∈ rest N p, Base57.pay N q) / R66A11.cap N p + incidence N p := by
    rw [hi,sum_div]
    unfold T
    rw [sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : V04.size N q < 0.222
    · rw [ite_eq_left h,toll_eq hr h]
    rw [toll,ite_eq_right (by linarith only [h] : ¬ V04.size N q < 0.1953125),
      ite_eq_right h,ite_eq_right h,add_zero]
  have h := R66A11.normalized hn (R64A06.active_positive hp)
  rw [R66A11.slack,ite_eq_left (R64A06.active_positive hp),h.1] at h
  unfold row
  linarith only [h.2,ht]

def signed (N : ℕ) := ∑ p ∈ both N, row N p

theorem exact_ranks (hn : threshold ≤ N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + unused N = gross N + signed N := by
  have hm : (∑ p ∈ V20.survivors N, incidence N p) = gross N := by
    unfold incidence gross
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Anchor57.actual,← Prime55.count_eq,S14.count,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  rw [unused,sum_sdiff_eq_sub (show both N ⊆ V20.survivors N from fun _ hp => surv hp),hm,
    R66A13.split_both,signed,R66A13.split_both]
  have h3 := sum_congr (s₁ := active N 3) rfl fun _ hp => row_exact hn hp
  have h4 := sum_congr (s₁ := active N 4) rfl fun _ hp => row_exact hn hp
  rw [sum_add_distrib] at h3 h4
  unfold R66A11.rankWeight
  linarith only [h3,h4]

#print axioms exact_ranks

section Evaluation
open A79N08 (slice bill)
open A78N03 (gap)
open private Article169.A80N03.first_actual Article169.A80N03.second_actual from A80N03
open private Article169.A76N03.err from A76N03

private def lower (N : ℕ) (u : ℝ) :=
  ∑ x ∈ panel N with V04.size N x.2 < u, Panel74.residue N x * Anchor57.actual N x

private def part (N : ℕ) (a b : ℝ) :=
  ∑ x ∈ A79N08.slice N a b, Panel74.residue N x * Anchor57.actual N x

private theorem add_part {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    lower N b = lower N a + part N a b := by
  simp only [lower,part,A79N08.slice,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : V04.size N x.2 < a
  · simp [h,h.trans_le hab,h.not_ge]
  simp [h,le_of_not_gt h]

private theorem part_eq (N : ℕ) (a b : ℝ) :
    part N a b = A77N14.ordered N a b + A77N14.missed N a b := by
  change _ = (∑ x ∈ A79N08.slice N a b, Panel74.residue N x * BP03.orderedActual N x) +
    ∑ x ∈ A79N08.slice N a b, Panel74.residue N x * (Anchor57.actual N x - BP03.orderedActual N x)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

def shortfall (N : ℕ) := ∑ x ∈ A79N08.slice N 0.1345 0.1953125,
    Panel74.residue N x * gap N x

private theorem early (hn : threshold ≤ N) (he : Even N) :
    lower N 0.1345 ≤ 0.011396420801652 * H N +
      (249/1698) * 1.00000000000001 * A79N16.fee N 2 := by
  have ha := Article169.A80N03.first_actual hn he
  have hb := Article169.A80N03.second_actual hn he
  have hc := A79N16.second_saved hn he
  have h₂ : part N 0.1165 0.1195 =
      ∑ x ∈ Side75A01.strip N, Panel74.residue N x * Anchor57.actual N x := by
    simp only [part,A79N08.slice,Side75A01.strip,not_lt]
  have h₃ : part N 0.1195 0.1345 =
      (∑ x ∈ Next75A01.strip N 0.1345, Panel74.residue N x * BP03.orderedActual N x) +
        Next75A01.missed N 0.1345 := by
    rw [part_eq]
    simp only [A77N14.ordered,A77N14.missed,A77N14.strip,Next75A01.missed,Next75A01.strip,not_lt]
  change lower N 0.1165 ≤ _ at ha
  rw [add_part (by norm_num : (0.1195:ℝ) ≤ 0.1345),
    add_part (by norm_num : (0.1165:ℝ) ≤ 0.1195),h₂,h₃]
  linarith only [ha,hb,hc]

private theorem middle (hn : threshold ≤ N) (he : Even N) :
    part N 0.1345 0.1953125 + shortfall N ≤ 0.19387602645408 * H N +
      A79N08.earlyPrice N - 0.370396 * B76N03.bandError N := by
  have h : part N 0.1345 0.1953125 =
      part N 0.1345 0.15175 + (part N 0.15175 0.16675 +
        (part N 0.16675 0.18375 + part N 0.18375 0.1953125)) := by
    unfold part
    rw [A79N08.split_sum (by norm_num : (0.1345:ℝ) ≤ 0.15175)
          (by norm_num : (0.15175:ℝ) ≤ 0.1953125),
        A79N08.split_sum (by norm_num : (0.15175:ℝ) ≤ 0.16675)
          (by norm_num : (0.16675:ℝ) ≤ 0.1953125),
        A79N08.split_sum (by norm_num : (0.16675:ℝ) ≤ 0.18375)
          (by norm_num : (0.18375:ℝ) ≤ 0.1953125)]
  have h6 : part N 0.16675 0.18375 = A76N11.mass N true + A76N11.missed N true := by
    rw [part_eq]
    simp only [A77N14.ordered,A77N14.missed,A77N14.strip,A76N11.mass,A76N11.missed,
      A76N11.strip,true_or,true_and]
  have h7 : part N 0.18375 0.1953125 = B76N03.mass N + B76N03.missed N := part_eq _ _ _
  rw [h,h6,h7,part_eq,part_eq,shortfall,A79N08.split_sum (by norm_num : (0.1345:ℝ) ≤ 0.15175)
    (by norm_num : (0.15175:ℝ) ≤ 0.1953125)]
  rw [show A77N14.ordered N 0.1345 0.15175 = Next75A18.mass N from rfl,
      show A77N14.ordered N 0.15175 0.16675 = A76N03.mass N from rfl]
  have h1 := A80N14.Head.price hn he
  have h2 := A80N14.left_actual hn he
  unfold A80N14.Head.returned at h1
  unfold A80N14.leftCredit A80N14.gapLeft at h2
  unfold A79N08.earlyPrice
  linarith only [h1,h2]

private theorem gross_eq (N : ℕ) :
    gross N + A78N03.credit N 0.222 =
      lower N 0.1953125 + (bill N 0.1953125 0.216 + bill N 0.216 0.222) := by
  have hx : gross N = lower N 0.1953125 +
      ∑ x ∈ A79N08.slice N 0.1953125 0.222, A79N08.weight N x * Anchor57.actual N x := by
    simp only [gross,paidKeys,lower,A79N08.slice,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : V04.size N x.2 < 0.1953125
    · simp [paid,h,h.not_ge,show V04.size N x.2 < 0.222 by linarith only [h]]
    simp [paid,h,le_of_not_gt h]
  rw [hx,A79N08.split_sum (by norm_num : (0.1953125:ℝ) ≤ 0.216)
    (by norm_num : (0.216:ℝ) ≤ 0.222),A78N03.credit,add_assoc,add_add_add_comm]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) ?_ ?_)
  · unfold A78N03.refund B76N08.strip bill A79N08.slice
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => (mul_add _ _ _).symm
  unfold A78N03.refund A77N08.strip bill A79N08.slice
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => (mul_add _ _ _).symm

def reserve (N : ℕ) := 0.370396 * B76N03.bandError N + (409/566) * B76N08.error N

theorem gross_price (hn : threshold ≤ N) (he : Even N) :
    gross N + A78N03.credit N 0.222 + A79N08.choice N + shortfall N + reserve N ≤
      0.543175838065732 * H N + A80N14.paid N + (41/1698) * 1.00000000000001 * A79N16.fee N 2 := by
  have hc := A79N08.bill_common hn he
  rw [show A77N08.jointFee 0.216 = 409/566 by norm_num [A77N08.jointFee]] at hc
  change bill N 0.1953125 0.216 ≤ _ + (409/566) * B76N08.error N at hc
  rw [gross_eq,add_part (by norm_num : (0.1345:ℝ) ≤ 0.1953125)]
  unfold reserve A80N14.paid
  linarith only [early hn he,middle hn he,hc,A80N14.all_cuts hn he]

#print axioms gross_price
end Evaluation

section Count
open private Article169.A80N14.Exclusion.narrow Article169.A80N14.Exclusion.aggregate
  Article169.A80N14.settle from A80N14
open private Article169.A77N16.loss_nn Article169.A77N16.shared
  Article169.A77N16.loss Article169.A77N16.exact0 from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.A76N13.family from A76N13
open A79N16 (short_raw debit lower011 fourth orient)
open Window78 (credit shortCredit)

def multi (N : ℕ) := ∑ p ∈ Base57.clean N \ single N, Article169.A80N14.Exclusion.narrow N p

def cost (N : ℕ) := signed N + multi N -
  0.13074 * ((Side75A15.collisions N).card:ℝ) - 0.10597 * Next75A15.singlePairs N +
  (500/89) * (Balance78.charge N - Balance78.rebate N)

def extra (N : ℕ) := unused N + shortfall N + reserve N + A80N14.unused N +
  (A80N14.simultaneous N - Window79.pairGain N)

theorem extra_lower (hn : threshold ≤ N) (he : Even N) :
    unused N + shortfall N + reserve N + A80N14.unused N + A80N14.unspent N +
      min (0.00006804140458 * H N + A79N08.choice N) (0.318 * totalErr N) ≤ extra N := by
  unfold extra
  linarith only [A80N14.keep hn he]

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N := by
  have hs : 0 ≤ shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hr : 0 ≤ reserve N := add_nonneg
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
  exact le_trans (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (unused_nn N) hs) hr) (A80N14.unused_nn N)) (A80N14.unspent_nn N))
    (le_min (add_nonneg (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)
      (A79N08.choice_nonneg N)) (mul_nonneg (by norm_num) (Band55.total_nonneg N)))) (extra_lower hn he)

private theorem raw (hn : threshold ≤ N) (he : Even N) :
    0.06452369338524234 * H N + 0.61495043238485576 * (H N / Real.log N) +
      3 * Base58.triples N - debit N - 0.6142 * Article169.A77N16.shared N -
      (signed N + multi N - 0.13074 * ((Side75A15.collisions N).card:ℝ) -
        0.10597 * Next75A15.singlePairs N) + A78N16.rebate N + orient N +
      unused N + shortfall N + reserve N + A78N03.credit N 0.222 + A79N08.choice N -
      A80N14.paid N < ((Band59.short N).card:ℝ) := by
  have ha := short_raw hn he
  unfold Finish67.charge at ha
  have hb := Article169.A80N14.Exclusion.aggregate hn
  unfold A80N14.Exclusion.released at hb
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold debit Article169.A77N16.shared multi
  linarith only [ha,hb,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),lower011 hn he,
    fourth hn he,exact_ranks hn,gross_price hn he,P13.hpos (above hn),hq]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.1993806083305187624 * H N + 6.18971045742329664 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - cost N + Select80.refunds N + extra N <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Select80.refunds cost credit shortCredit A78N16.saved extra A80N14.simultaneous
  linarith only [Select80.balance hn he,A79N04.book hn,Balance78.separate hn,raw hn he,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,
    A80N19.off_diagonal hn he,hp,hh]

#print axioms extra_nn
#print axioms effective
end Count

section Support
/- Re-index the only positive rows without using a rank or a primality
test on any cofactor. All remaining debits are signed. -/
def candidates (N : ℕ) := (single N).filter fun p => 2 ≤ (rest N p).card
def small (N p : ℕ) := (rest N p).filter fun q => V04.size N q < 0.222
def rough (N : ℕ) := (candidates N).filter fun p => (small N p).card = 0
def edge (N : ℕ) := (candidates N).filter fun p =>
  (small N p).card = 1 ∧ ∀ q ∈ small N p, V04.size N q < 0.1953125
def returned (N : ℕ) := ∑ p ∈ both N, max 0 (-row N p)
def residual (N : ℕ) :=
  (∑ p ∈ rough N, max 0 (row N p)) + ∑ p ∈ edge N, max 0 (row N p)

private theorem single_card (hp : p ∈ single N) :
    (N-p).primeFactorsList.length = (rest N p).card + 1 := by
  obtain ⟨hc,hk⟩ := mem_filter.mp hp
  obtain ⟨hv,he⟩ := mem_inter.mp hc
  obtain ⟨_,hlt,_,_,hsf⟩ := Exceptions.conditions he (mem_filter.mp hv).2
  have h := card_sdiff_add_card_eq_card (BM19.start_subset hlt)
  rw [hk] at h
  exact (List.toFinset_card_of_nodup hsf.nodup_primeFactorsList).symm.trans h.symm

private theorem single_bound (hp : p ∈ single N) :
    row N p ≤ BM19.boosted N p / R66A11.cap N p := by
  obtain ⟨hc,hk⟩ := mem_filter.mp hp
  have hlt : p < N := (Exceptions.conditions (mem_inter.mp hc).2
    (mem_filter.mp (mem_inter.mp hc).1).2).2.1
  obtain ⟨r,hr⟩ := card_eq_one.mp hk
  have hm : r ∈ start N p := by simp [hr]
  have eq : BM19.boosted N p = R66A11.cap N p - ∑ q ∈ rest N p, Base57.pay N q := by
    rw [BM19.boosted_eq hlt,R66A11.cap,rest,sum_sdiff_eq_sub (BM19.start_subset hlt),
      hr,sum_singleton,sum_singleton,sum_singleton,BM19.side_eq hlt hm,Base57.cost]
  rw [eq,sub_div,div_self (cap_pos N p).ne',sum_div,row]
  refine sub_le_sub_left (sum_le_sum fun q _ => ?_) _
  rw [toll]
  split
  · exact le_max_left _ _
  rename_i h
  split
  · refine (div_le_one (cap_pos N p)).mpr ?_
    rw [Base57.pay,Base57.y,R66A11.cap,hr,sum_singleton]
    have h1 := (BM19.start_size hm).1
    unfold ordinary at h1
    exact max_le (by linarith only [h1]) (by linarith only [h1,h])
  exact le_rfl

theorem toll_floor (hp : p ∈ single N) (hq : q ∈ small N p) :
    0.629604757 ≤ toll N p q := by
  rw [toll]
  split
  · refine le_max_of_le_right ?_
    have hl : 589/6000 / R66A11.cap N p ≤ 0.370395243 := by
      rw [div_le_iff₀ (cap_pos N p)]
      obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hp).2
      have h1 := (BM19.start_size (show r ∈ start N p by simp [hr])).1
      unfold ordinary at h1
      rw [R66A11.cap,hr,sum_singleton]
      linarith only [h1]
    linarith only [hl]
  rw [ite_eq_left (mem_filter.mp hq).2]
  norm_num

private theorem toll_nn (N p q : ℕ) : 0 ≤ toll N p q := by
  have h := div_nonneg (BG01.pay_nonneg N q) (cap_pos N p).le
  unfold toll
  split
  · exact le_max_of_le_left h
  split <;> first | exact h | exact zero_le_one

theorem row_bound (hp : p ∈ single N) :
    row N p + 0.629604757 * (small N p).card +
      (∑ q ∈ rest N p \ small N p, Base57.pay N q) / R66A11.cap N p ≤ 1 := by
  have h := sum_le_sum (s := small N p) fun q hq => toll_floor hp hq
  rw [sum_const,nsmul_eq_mul] at h
  have h' : (∑ q ∈ rest N p \ small N p, toll N p q) =
      (∑ q ∈ rest N p \ small N p, Base57.pay N q) / R66A11.cap N p := by
    rw [sum_div]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨ht,hu⟩ := mem_sdiff.mp hq
    have hx : ¬ V04.size N q < 0.222 := fun hs => hu (mem_filter.mpr ⟨ht,hs⟩)
    rw [toll,ite_eq_right (by linarith only [hx] : ¬ V04.size N q < 0.1953125),ite_eq_right hx]
  rw [row,← sum_sdiff (show small N p ⊆ rest N p from filter_subset _ _),h']
  linarith only [h]

theorem double_refund (hp : p ∈ single N) (hh : 2 ≤ (small N p).card) :
    row N p ≤ -0.259209514 := by
  have hs : (2:ℝ) ≤ (small N p).card := by exact_mod_cast hh
  have h := div_nonneg (sum_nonneg (s := rest N p \ small N p) fun q _ => BG01.pay_nonneg N q)
    (cap_pos N p).le
  linarith only [hs,h,row_bound hp]

theorem central_free (hq : q ∈ rest N p) (hs : 0.1953125 ≤ V04.size N q)
    (hu : V04.size N q < 0.222) : row N p ≤ 0 := by
  have h := single_le_sum (f := toll N p) (fun q _ => toll_nn N p q) hq
  rw [show toll N p q = 1 by rw [toll,ite_eq_right hs.not_gt,ite_eq_left hu]] at h
  exact sub_nonpos.mpr h

private theorem actual_sub (hp : p ∈ both N) : p ∈ candidates N := by
  rcases mem_union.mp hp with h|h
  · exact mem_filter.mpr ⟨(mem_filter.mp (R64A06.active_positive h)).1,by rw [BP01.rest_card h]⟩
  exact mem_filter.mpr ⟨(mem_filter.mp (R64A06.active_positive h)).1,by rw [BP01.rest_card h]; decide⟩

theorem supported (hp : p ∈ candidates N) (hr : 0 < row N p) :
    p ∈ both N ∧ p ∈ rough N ∪ edge N := by
  obtain ⟨hs,hc⟩ := mem_filter.mp hp
  have hb := (div_pos_iff_of_pos_right (cap_pos N p)).mp (hr.trans_le (single_bound hs))
  have hl := (mem_filter.mp (BQ19.positive_subset N (mem_filter.mpr ⟨hs,hb⟩))).2
  have h3 : 3 ≤ (N-p).primeFactorsList.length := by rw [single_card hs]; omega
  have ho : p ∈ Single58.once N := by
    rw [BP13.once_eq]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,h3⟩,hb⟩
  constructor
  · rcases (show (N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4 by omega)
      with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ho,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ho,h⟩)
  by_cases h : (small N p).card = 0
  · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
  have hu : ¬ 2 ≤ (small N p).card := fun hh => by linarith only [hr,double_refund hs hh]
  refine mem_union_right _ (mem_filter.mpr ⟨hp,by omega,fun q hq => ?_⟩)
  exact lt_of_not_ge fun hv => hr.not_ge
    (central_free (mem_filter.mp hq).1 hv (mem_filter.mp hq).2)

theorem signed_eq (N : ℕ) : signed N + returned N = residual N := by
  let f := fun p => max 0 (row N p)
  have h : (∑ p ∈ both N, f p) = ∑ p ∈ candidates N, f p :=
    sum_subset (fun _ hp => actual_sub hp)
      (fun _ hp hn => max_eq_left (le_of_not_gt fun hr => hn (supported hp hr).1))
  have h' : (∑ p ∈ rough N ∪ edge N, f p) = ∑ p ∈ candidates N, f p :=
    sum_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (fun _ hp hn => max_eq_left (le_of_not_gt fun hr => hn (supported hp hr).2))
  have hd : Disjoint (rough N) (edge N) := disjoint_left.mpr fun _ hp hq =>
    Nat.zero_ne_one ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2.1)
  rw [sum_union hd] at h'
  change _ = (∑ p ∈ rough N, f p) + ∑ p ∈ edge N, f p
  rw [h',← h,signed,returned,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold f
  rcases le_total 0 (row N p) with hh|hh
  · rw [max_eq_left (neg_nonpos.mpr hh),max_eq_right hh,add_zero]
  rw [max_eq_right (neg_nonneg.mpr hh),max_eq_left hh,add_neg_cancel]

theorem residual_bound (N : ℕ) :
    residual N ≤ ((rough N).card:ℝ) + 0.370395243 * (edge N).card := by
  have h1 := sum_le_sum (s := rough N) fun p _ => show max 0 (row N p) ≤ 1 from
    max_le zero_le_one (sub_le_self _ (sum_nonneg fun q _ => toll_nn N p q))
  have h2 := sum_le_sum (s := edge N) fun p hp => show max 0 (row N p) ≤ 0.370395243 from by
    obtain ⟨hs,hc,_⟩ := mem_filter.mp hp
    have h := row_bound (mem_filter.mp hs).1
    rw [hc,Nat.cast_one] at h
    have hl := div_nonneg (sum_nonneg (s := rest N p \ small N p) fun q _ => BG01.pay_nonneg N q)
      (cap_pos N p).le
    exact max_le (by norm_num) (by linarith only [hl,h])
  rw [sum_const,nsmul_eq_mul,mul_one] at h1
  rw [sum_const,nsmul_eq_mul,mul_comm] at h2
  exact add_le_add h1 h2

#print axioms signed_eq
#print axioms residual_bound
end Support

section Comparison
open private Article169.Panel74.three from Panel74
open private Article169.R70A04.four from R70A04
open private Article169.R66A12.row_sum Article169.R66A12.row from R66A12
open A80N03 (losses before)

def offRank (N : ℕ) := ∑ x ∈ panel N,
  Panel74.residue N x * ((BP03.orderedHits N x \ active N 3).card:ℝ)

def overcharge (N : ℕ) := R66A12.bill N (R70A04.price N) +
  (∑ x ∈ panel N, Panel74.residue N x * BP03.orderedActual N x) -
  (R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N + Panel74.unused N)

theorem offRank_le (hn : threshold ≤ N) : offRank N ≤ overcharge N := by
  have h := sum_le_sum (s := active N 3) (fun _ hp ↦ Article169.Panel74.three hn hp)
  rw [sum_add_distrib,← R66A11.rankWeight,sum_comm (s := active N 3) (t := panel N)] at h
  have hw : (∑ x ∈ panel N, ∑ p ∈ active N 3,
      if p ∈ BP03.orderedHits N x then Panel74.residue N x else 0) + offRank N =
      ∑ x ∈ panel N, Panel74.residue N x * BP03.orderedActual N x := by
    rw [offRank,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,← mul_add,add_comm,← Nat.cast_add]
    have he : (active N 3).filter (fun p => p ∈ BP03.orderedHits N x) =
        BP03.orderedHits N x ∩ active N 3 := by ext; simp [and_comm]
    rw [he,card_sdiff_add_card_inter]
    rfl
  have hd := sum_le_sum (s := active N 4) (fun _ hp ↦ Article169.R70A04.four hp)
  rw [sum_add_distrib,← R66A11.rankWeight] at hd
  have eq := sum_sdiff (f := fun p => Article169.R66A12.row N p (R70A04.price N))
    (show both N ⊆ V20.survivors N from fun _ hp => surv hp)
  rw [R66A13.split_both,Article169.R66A12.row_sum] at eq
  unfold overcharge Panel74.surplus Panel74.unused
  linarith only [eq,h,hd,hw]

def saved (N : ℕ) := overcharge N + losses N (before N) + losses N (Side75A01.strip N)

theorem saved_lower (hn : threshold ≤ N) :
    offRank N + losses N (before N) + losses N (Side75A01.strip N) ≤ saved N :=
  add_le_add (add_le_add (offRank_le hn) le_rfl) le_rfl

theorem saved_nn (hn : threshold ≤ N) : 0 ≤ saved N :=
  le_trans (add_nonneg (add_nonneg (sum_nonneg fun _ _ =>
    mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)) (A80N03.losses_nn _ _))
    (A80N03.losses_nn _ _)) (saved_lower hn)

private theorem gross_panel (hn : threshold ≤ N) :
    gross N + A77N08.outside N 0.222 + A78N05.ordered N 0.222 + A78N05.corner N =
      R66A12.bill N (R70A04.price N) +
        (∑ x ∈ panel N, Panel74.residue N x * BP03.orderedActual N x) +
        losses N (paidKeys N) := by
  have hv : A77N08.Valid 0.222 := by norm_num [A77N08.Valid]
  have hg : gross N = (∑ x ∈ paidKeys N, Panel74.residue N x * Anchor57.actual N x) +
      B76N08.amount N false + A77N08.base N 0.222 := by
    simp only [gross,paidKeys,B76N08.amount,B76N08.strip,B76N08.charge,A77N08.base,
      A77N08.strip,sum_filter,← sum_add_distrib,Bool.false_eq_true,ite_false]
    refine sum_congr rfl fun x _ => ?_
    unfold paid A79N08.weight
    rcases lt_or_ge (V04.size N x.2) 0.1953125 with h|h
    · simp [h,h.not_ge,show ¬ 0.216 ≤ V04.size N x.2 by linarith only [h]]
    rcases lt_or_ge (V04.size N x.2) 0.216 with hs|hs
    · simp [h,h.not_gt,hs,hs.not_ge,show V04.size N x.2 < 0.222 by linarith only [hs]]
      ring
    by_cases hu : V04.size N x.2 < 0.222
    · simp [h,h.not_gt,hs,hs.not_gt,hu]
      ring
    simp [hu,hs.not_gt]
  have hs : (∑ x ∈ panel N, Panel74.residue N x * BP03.orderedActual N x) =
      (∑ x ∈ paidKeys N, Panel74.residue N x * BP03.orderedActual N x) +
        Next75A18.tailFrom N 0.222 := (sum_filter_add_sum_filter_not _ _ _).symm
  rw [hs,A78N05.exact_ordered N hv,hg,B76N08.split_bill hn,A77N08.split_base hn hv]
  unfold A80N03.losses
  simp only [mul_sub,sum_sub_distrib]
  ring

private theorem losses_eq (N : ℕ) :
    losses N (paidKeys N) = losses N (before N) + losses N (Side75A01.strip N) +
      Next75A01.missed N 0.1345 + A77N14.missed N 0.1345 0.15175 +
      A77N14.missed N 0.15175 0.16675 + A76N11.missed N true + B76N03.missed N +
      B76N08.missed N + A77N08.missed N 0.222 := by
  rw [← A80N03.losses_eq]
  simp only [A80N03.losses,paidKeys,A80N03.earlyKeys,A77N14.missed,A77N14.strip,A76N11.missed,
    A76N11.strip,B76N03.missed,B76N03.strip,B76N08.missed,B76N08.strip,A77N08.missed,
    A77N08.strip,true_or,true_and,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  let y := V04.size N x.2
  let z := Panel74.residue N x * (Anchor57.actual N x - BP03.orderedActual N x)
  have cut {a b : ℝ} (hab : a ≤ b) :
      (if y < a then z else 0) + (if a ≤ y ∧ y < b then z else 0) =
        (if y < b then z else 0) := by
    by_cases h : y < a
    · simp [h,h.not_ge,h.trans_le hab]
    simp [h,le_of_not_gt h]
  rw [cut (by norm_num : (0.1345:ℝ) ≤ 0.15175),cut (by norm_num : (0.15175:ℝ) ≤ 0.16675),
    cut (by norm_num : (0.16675:ℝ) ≤ 0.18375),cut (by norm_num : (0.18375:ℝ) ≤ 0.1953125),
    cut (by norm_num : (0.1953125:ℝ) ≤ 0.216),cut (by norm_num : (0.216:ℝ) ≤ 0.222)]


def misses (N : ℕ) := Next75A01.missed N 0.1345 + A77N14.missed N 0.1345 0.15175 +
  A77N14.missed N 0.15175 0.16675 + A76N11.missed N true + B76N03.missed N +
  B76N08.missed N + A77N08.missed N 0.222

private theorem transpose (hn : threshold ≤ N) :
    A77N08.outside N 0.222 + A78N05.ordered N 0.222 + A78N05.corner N -
      Panel74.surplus N - Panel74.unused N - misses N =
    signed N - unused N + saved N := by
  unfold misses saved overcharge
  linarith only [gross_panel hn,losses_eq N,exact_ranks hn]

private theorem left_eq (N : ℕ) :
    A80N14.leftTotal N = shortfall N + A77N14.missed N 0.1345 0.15175 +
      A77N14.missed N 0.15175 0.16675 := by
  rw [shortfall,A79N08.split_sum (by norm_num : (0.1345:ℝ) ≤ 0.15175)
    (by norm_num : (0.15175:ℝ) ≤ 0.1953125)]
  unfold A80N14.leftTotal A80N14.leftCredit A80N14.gapLeft A80N14.Head.returned
  ring

theorem improvement (hn : threshold ≤ N) (he : Even N) :
    cost N - extra N + saved N ≤
      Window78.cost N - A80N14.bonus N + 0.000000170770001 * H N := by
  have benefit : max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
      0.370396 * B76N03.bandError N + 0.000000000000001 * H N := by
    refine max_le (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) ?_
    have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
    linarith only [A77N03.Left.base_price hn he,hb,P13.hpos (above hn)]
  have h := transpose hn
  unfold A78N05.ordered misses at h
  unfold cost extra reserve multi Window78.cost Pair77.rest A77N08.remaining Rank75.credit
    A80N14.bonus A80N14.cornerGain A80N14.Exclusion.released
  linarith only [h,benefit,left_eq N]
#print axioms improvement
end Comparison

section Restricted
open private Article169.A80N14.Exclusion.keys from A80N14

/-- The part of the old outside bill on excluded rows only. -/
def excludedBase (N : ℕ) :=
  ∑ x ∈ Article169.A80N14.Exclusion.keys N with 0.16675 ≤ V04.size N x.2,
    ∑ p ∈ V20.survivors N \ both N,
      if modulus {x.1,x.2} ∣ N-p then R70A04.price N x else 0

theorem outside_eq (N : ℕ) :
    A77N08.outside N 0.222 = A80N14.Exclusion.restricted N + excludedBase N := by
  change (∑ x ∈ Article169.A80N14.Exclusion.keys N, R70A04.price N x * Anchor57.actual N x) = _
  unfold A80N14.Exclusion.restricted excludedBase
  rw [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Anchor57.actual,← Prime55.count_eq,S14.count,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  by_cases h : 0.16675 ≤ V04.size N x.2
  · rw [ite_eq_left h,ite_eq_left h,add_comm,sum_sdiff
      (show both N ⊆ V20.survivors N from fun _ hp => surv hp)]
  rw [ite_eq_right h,ite_eq_right h,add_zero]

theorem excluded_le (N : ℕ) : excludedBase N ≤ A80N14.Exclusion.released N := by
  linarith only [outside_eq N,A80N14.Exclusion.outside_reduced N]

/-- Exact removal of the restricted bill, including all ordered terms
in the .222 window. The early losses and the overcharge are returned
by the new direct proof, independently of the unused incidences. -/
theorem restricted_eq (hn : threshold ≤ N) :
    A80N14.Exclusion.restricted N + A78N05.ordered N 0.222 + A78N05.corner N -
      Panel74.surplus N - (589/1698) * Side75A15.unusedHits N - misses N -
      (A80N14.Exclusion.released N - excludedBase N) - saved N =
    residual N + multi N - returned N - unused N := by
  unfold A80N14.Exclusion.released multi
  linarith only [transpose hn,outside_eq N,signed_eq N]

theorem improved_excluded (hn : threshold ≤ N) (he : Even N) :
    0.1993804375605177624 * H N + 6.18971045742329664 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - Window78.cost N + Select80.refunds N +
      A80N14.bonus N + saved N < (D b170 N:ℝ) := by
  linarith only [improvement hn he,effective hn he]

/-- The first argument of the minimum absorbs the old excluded branch.
The tilted alternative remains available with its original normalization. -/
def selected (N : ℕ) := min (cost N - extra N + 4.00000000000005 * totalErr N -
    0.00000017077003 * H N)
  (Window78.cost N + A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N +
    0.00047498456662 * H N)

theorem selected_le (hn : threshold ≤ N) (he : Even N) :
    selected N + min (saved N + 0.000000000000029 * H N)
      (Window78.cost N + A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N +
        0.00047498456662 * H N - selected N) ≤ Window78.cost N + Select80.charge N := by
  rw [Select80.charge,add_min]
  have h1 := min_le_left (cost N - extra N + 4.00000000000005 * totalErr N -
      0.00000017077003 * H N) (Window78.cost N + A80N16.pairErr N +
        0.00000000000001 * R70A12.markedErr N + 0.00047498456662 * H N)
  change selected N ≤ _ at h1
  rw [add_min]
  apply le_min
  · exact (min_le_left _ _).trans (by linarith only [improvement hn he,h1])
  exact (min_le_right _ _).trans (by linarith)

theorem select (hn : threshold ≤ N) (he : Even N) :
    0.1993804375604887624 * H N + 6.18971045742329664 * (H N / Real.log N) -
      selected N + Select80.refunds N < (D b170 N:ℝ) := by
  unfold selected
  rcases min_choice (cost N - extra N + 4.00000000000005 * totalErr N -
    0.00000017077003 * H N) (Window78.cost N + A80N16.pairErr N +
    0.00000000000001 * R70A12.markedErr N + 0.00047498456662 * H N) with h|h <;> rw [h]
  · linarith only [effective hn he]
  linarith only [Select80.tilted hn he]

#print axioms restricted_eq
#print axioms improved_excluded
#print axioms selected_le
#print axioms select
end Restricted

section Rates
/-- Pointwise rebates on ordered hits not belonging to an active triple. -/
def rate (y : ℝ) : ℝ :=
  if 0.2945 ≤ y then 0.629604757 else if 0.222 ≤ y then 0.356053093 else
  if 0.1953125 ≤ y then 0.255357782 else if 0.16675 ≤ y then 0.147587859 else 0

private theorem fee_min (hx : x ∈ panel N) {a b : ℝ}
    (ha : a ≤ V04.size N x.2) (hu : a ≤ 0.2945) (hb : b ≤ 1)
    (hc : 0.2945 - a + 589/6000 ≤ (1-b) * (0.178 + 100/1149)) :
    b ≤ Panel74.residue N x := by
  have hl := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1
  unfold ordinary at hl
  have h1 : Base57.pay N x.2 ≤ 0.2945 - a :=
    max_le (sub_nonneg.mpr hu) (sub_le_sub_left ha _)
  have h2 : R70A04.share N x.2 ≤ 589/6000 :=
    max_le (by norm_num) (by linarith only [show 0 ≤ R66A12.high N x.2 from le_max_left _ _])
  have h := mul_le_mul_of_nonneg_left (add_le_add (le_refl (0.178:ℝ)) hl) (sub_nonneg.mpr hb)
  apply le_max_of_le_right
  rw [R70A01.fee,R70A04.price,← sub_div,le_div_iff₀ (by linarith only [hl])]
  unfold BN11.price
  linarith only [h,h1,h2,hc]

theorem rate_le (hx : x ∈ panel N) : rate (V04.size N x.2) ≤ Panel74.residue N x := by
  unfold rate
  split_ifs with h1 h2 h3 h4
  · exact fee_min hx h1 (by norm_num) (by norm_num) (by norm_num)
  · exact fee_min hx h2 (by norm_num) (by norm_num) (by norm_num)
  · exact fee_min hx h3 (by norm_num) (by norm_num) (by norm_num)
  · exact fee_min hx h4 (by norm_num) (by norm_num) (by norm_num)
  exact le_max_left _ _

theorem saved_numeric (hn : threshold ≤ N) :
    (∑ x ∈ panel N, rate (V04.size N x.2) * ((BP03.orderedHits N x \ active N 3).card:ℝ)) +
      A80N03.losses N (A80N03.before N) + A80N03.losses N (Side75A01.strip N) ≤ saved N :=
  le_trans (add_le_add (add_le_add (sum_le_sum fun _ hx =>
    mul_le_mul_of_nonneg_right (rate_le hx) (Nat.cast_nonneg _)) le_rfl) le_rfl) (saved_lower hn)

/-- An inactive row is an actual refund even when the quotient is composite. -/
def bandReturn (N p : ℕ) := ∑ x ∈ paidKeys N,
  if modulus {x.1,x.2} ∣ N-p then
    (if 0.1953125 ≤ V04.size N x.2 then (0.625753024:ℝ) else rate (V04.size N x.2))
  else 0

theorem inactive_numeric (N : ℕ) :
    (∑ p ∈ V20.survivors N \ both N, bandReturn N p) ≤ unused N := by
  refine sum_le_sum fun p _ => sum_le_sum fun x hx => ?_
  obtain ⟨hk,hu⟩ := mem_filter.mp hx
  split
  · by_cases hh : 0.1953125 ≤ V04.size N x.2
    · rw [ite_eq_left hh,paid,ite_eq_right hh.not_gt,A79N08.weight]
      have hl := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hk).1).1).1).1
      unfold ordinary at hl
      have hs : Base57.pay N x.2 ≤ 0.0991875 := max_le (by norm_num) (by
        unfold Base57.y
        linarith only [hh])
      have hf : 0.625753024 ≤ R70A01.fee N x := by
        rw [R70A01.fee,BN11.price,le_div_iff₀ (by linarith only [hl])]
        linarith only [hl,hs]
      have hd : R70A01.fee N x - R70A04.price N x ≤ Panel74.residue N x := le_max_right _ _
      linarith only [hd,hf]
    rw [ite_eq_right hh,paid,ite_eq_left (lt_of_not_ge hh)]
    exact rate_le hk
  exact le_rfl

#print axioms saved_numeric
#print axioms inactive_numeric
end Rates
end Article169.A81N14
