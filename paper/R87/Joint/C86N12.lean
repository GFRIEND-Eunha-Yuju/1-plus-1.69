import Rank86
import B86N11
import B86N18

/-! A direct bound on the normalized active ranks.  Only the first
two off-anchor labels use a panel. For non-single rows we use the
original payments, prior to adding any panel residue. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.C86N12
open Finset Real Sift Charge55 Anchor57 Base59
open B81N14 (rows deposit excess demand anchor)
open private Article169.B76N16.sides Article169.B76N16.fee Article169.B76N16.paid
  Article169.B76N16.bounds Article169.B76N16.limits from B76N16
open private Article169.B81N14.excess_row Article169.B81N14.early from B81N14
local notation "sides" => Article169.B76N16.sides
variable {N p r q j : ℕ}

theorem bare (_hp : p ∈ rows N) :
    let k := (start N p).card
    let j := (sides N p).card
    (k:ℝ)*(k-2:ℝ) + 0.4514*k*j ≤ R66A11.slack N p := by
  dsimp only
  have h := sum_le_sum (s := start N p) fun r hr =>
    sub_le_sub_left (Article169.B76N16.paid hr) (1:ℝ)
  rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
  have hi : 0 ≤ (if p ∈ BQ19.positive N then (1:ℝ) else 0) := by split <;> norm_num
  have hf (r : ℕ) (hr : r ∈ start N p) (q : ℕ) (hq : q ∈ sides N p) :
      0.4514 ≤ Article169.B76N16.fee N r q := by
    have hl := (BM19.start_size hr).1
    unfold ordinary at hl
    rw [Article169.B76N16.fee,le_div_iff₀ (by linarith only [hl])]
    refine le_max_of_le_right ?_
    unfold Base57.y
    linarith only [(BM19.start_size hr).2,(Article169.B76N16.limits hq).2]
  have hh := sum_le_sum (s := start N p) fun r hr =>
    sum_le_sum (s := sides N p) fun q hq => hf r hr q hq
  simp only [sum_const,nsmul_eq_mul] at hh
  unfold R66A11.slack
  linarith only [h,hi,hh]

theorem schedule {k j : ℕ} (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148) :
    demand true k j ≤ (k:ℝ)*(k-2:ℝ) + 0.4514*k*j + ((k-1).choose 3:ℝ) +
      3.38*(k.choose 4:ℝ) := by
  have hu : k ≤ 11 := by omega
  have hj : j ≤ (1148-100*k)/120 := by omega
  have h0 := Nat.cast_nonneg (α:=ℝ) j
  interval_cases k <;>
    norm_num [demand,B81N14.third,B81N14.side,B81N14.fourth,Nat.choose] at hj ⊢ <;>
    (first
    | (have hh := (Nat.cast_le (α:=ℝ)).mpr hj; push_cast at hh; linarith only [hh,h0])
    | (have hh : (j:ℝ) ≤ 0 := by simp [hj]
       linarith only [hh,h0]))

theorem cancel (hn : threshold ≤ N) :
    (∑ p ∈ rows N, deposit N p) ≤ excess true N + 3.38 * Quartic70.fourth N := by
  have sub : rows N ⊆ V20.survivors N := fun p hp => (mem_inter.mp (mem_sdiff.mp hp).1).1
  have hf : (∑ p ∈ rows N, ((start N p).card.choose 4:ℝ)) ≤ Quartic70.fourth N :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 3.38)))
  rw [B81N14.excess,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  by_cases hk : 2 ≤ (start N p).card
  · have ht := schedule hk (Article169.B76N16.bounds hn (sub hp)).1
    unfold anchor
    linarith only [ht,bare hp]
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hh : (start N p).card ≠ 1 := fun h => hs (mem_filter.mpr ⟨hc,h⟩)
  have hz : (start N p).card = 0 := by omega
  have hd : deposit N p = 0 := by simp [deposit,card_eq_zero.mp hz]
  linarith only [hd,Article169.B81N14.excess_row true hn hp,
    Nat.cast_nonneg (α:=ℝ) ((start N p).card.choose 4)]

#print axioms cancel

open Base60 (off b)
open R66A13 (both)
open private Article169.B81N14.combine Article169.B81N14.member from B81N14
open private Article169.B76N16.pair from B76N16
open private Article169.A81N14.lower Article169.A81N14.cap_pos from A81N14
open private Article169.R66A13.both_pos from R66A13

def bill (N p : ℕ) : ℝ := ∑ x ∈ R70A01.panel N with V04.size N x.2 < 0.1345,
    if modulus {x.1,x.2} ∣ N-p then Panel74.residue N x else 0

theorem bill_nn (N p : ℕ) : 0 ≤ bill N p :=
  sum_nonneg fun _ _ => ite_nonneg (le_max_left _ _) le_rfl

theorem early_row (hp : p ∈ single N) :
    BM19.boosted N p / R66A11.cap N p ≤ A85N01.weight (b N p) + bill N p := by
  obtain ⟨hc,hk⟩ := mem_filter.mp hp
  have hv := (mem_inter.mp hc).1
  have hlt : p < N := (Exceptions.conditions (mem_inter.mp hc).2
    (mem_filter.mp hv).2).2.1
  obtain ⟨r,hr⟩ := card_eq_one.mp hk
  have hm : r ∈ start N p := by simp [hr]
  have eq : BM19.boosted N p = R66A11.cap N p - ∑ q ∈ rest N p, Base57.pay N q := by
    rw [BM19.boosted_eq hlt,R66A11.cap,rest,sum_sdiff_eq_sub (BM19.start_subset hlt),
      hr,sum_singleton,sum_singleton,sum_singleton,BM19.side_eq hlt hm,Base57.cost]
  have sub : off N p ⊆ sides N p := fun _ h => mem_union_left _ (mem_union_left _ h)
  have h := sum_le_sum (s:=off N p) fun _ hq => Article169.B81N14.combine hm (sub hq)
  rw [sum_const,nsmul_eq_mul,← BQ01.card hv,sum_add_distrib] at h
  have hpay : (∑ q ∈ off N p, Article169.B76N16.fee N r q) ≤
      (∑ q ∈ rest N p, Base57.pay N q) / R66A11.cap N p := by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (BQ03.off_subset_rest hv)
        (fun q _ _ => BG01.pay_nonneg N q)) (Article169.A81N14.cap_pos N p).le)
    rw [R66A11.cap,hr,sum_singleton,sum_div]
    exact le_rfl
  have hinc : (∑ q ∈ off N p, Panel74.residue N (r,q)) ≤ bill N p := by
    let f (x : ℕ × ℕ) := if modulus {x.1,x.2} ∣ N-p then Panel74.residue N x else 0
    have hs : ({r} : Finset ℕ) ×ˢ off N p ⊆
        (R70A01.panel N).filter fun x => V04.size N x.2 < 0.1345 := by
      rintro ⟨a,q⟩ hx
      obtain ⟨ha,hq⟩ := mem_product.mp hx
      rw [mem_singleton] at ha
      change a = r at ha
      subst a
      exact mem_filter.mpr ⟨(mem_filter.mp (Article169.B81N14.member hv hm (sub hq))).1,
        BQ03.off_size hq⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=f) hs
      (fun _ _ _ => ite_nonneg (le_max_left _ _) le_rfl))
    rw [sum_product,sum_singleton]
    exact le_of_eq (sum_congr rfl fun q hq => (ite_eq_left (Article169.B76N16.pair hv hm (sub hq)).2.1).symm)
  rw [eq,sub_div,div_self (Article169.A81N14.cap_pos N p).ne']
  have hh : (1:ℝ) - 0.629604757 * b N p ≤ A85N01.weight (b N p) := by
    unfold A85N01.weight
    split_ifs with h0 h1
    · norm_num [h0]
    · norm_num [h1]
    have hx : (2:ℝ) ≤ b N p := by exact_mod_cast (show 2 ≤ b N p by omega)
    linarith only [hx]
  linarith only [h,hpay,hinc,hh]

theorem ranks (N : ℕ) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 ≤
      A85N01.budget N + Article169.A81N14.lower N 0.1345 := by
  have hs : both N ⊆ single N := fun _ hp => (mem_filter.mp (Article169.R66A13.both_pos N hp)).1
  have hv : both N ⊆ V20.survivors N :=
    fun _ h => (mem_inter.mp (mem_filter.mp (hs h)).1).1
  have h := sum_le_sum (s:=both N) fun _ hp => early_row (hs hp)
  rw [R66A13.split_both N (fun p => BM19.boosted N p / R66A11.cap N p),sum_add_distrib] at h
  refine h.trans (add_le_add (sum_le_sum_of_subset_of_nonneg hs ?_) ?_)
  · intro p _ _
    unfold A85N01.weight
    split_ifs <;> norm_num
  refine le_trans (sum_le_sum_of_subset_of_nonneg hv (fun p _ _ => bill_nn N p)) ?_
  unfold bill Article169.A81N14.lower
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun x _ => by
    rw [Anchor57.actual,← Prime55.count_eq,S14.count,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter])

#print axioms ranks

open A85N12
open private Article169.A85N12.short_raw from A85N12
open private Article169.A81N16.buffer from A81N16
open private Article169.A85N04.widened from A85N04
open private Article169.B81N14.mixed_price from B81N14
open private Article169.A77N16.shared Article169.A77N16.exact0 Article169.A77N16.shared_nn from A77N16

theorem active_cost (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 ≤
      1.902377334295685 * H N + 1.284 * A79N16.orient N + Article169.A81N16.buffer N := by
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have h := A86N18.budget hn he
  unfold Article169.A81N16.buffer
  linarith only [h,ranks N,Article169.B81N14.early hn he,A85N01.recovery_nn N,
    BQ14.correction_nonneg N,A78N17.plus_nonneg N,Article169.A85N04.widened N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N),hb,A79N16.orient_nn N]

theorem before_raw (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    -1.296343656948359 * H N + 0.606033677346720 * (H N / Real.log N) +
      0.6 * Base58.triples N - 1.00000000000001 * A85N12.fee a 1 -
      2.00000000000002 * A85N12.fee a 2 + Finish67.spill N <
        ((Band59.short N).card:ℝ) := by
  have h := Article169.A85N12.short_raw a hn he
  unfold Finish67.charge at h
  linarith only [h,active_cost hn he]

def credits (N : ℕ) :=
  Window79.extra N - B81N14.draw N + A80N13.uplift N + B81N20.recovered N -
  B81N20.margin N + B81N14.singles N + 1.6052 * Article169.A77N16.shared N +
    2 * A81N18.Reserve.third N

theorem credits_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credits N := by
  have hr := B81N14.rent_nn N
  unfold B81N14.rent at hr
  have hj : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ho : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    have hm := le_max_left (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
      (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N)
    linarith only [hm,A81N13.extra_nonneg hn,A81N04.earlyRebate_nonneg N,
      A81N04.retainedRebate_nonneg N]
  unfold credits Window79.extra B81N14.singles
  linarith only [hj,A79N13.returned_nonneg N,A79N13.anchorErr_nonneg N,
    A79N13.gain_nonneg N,hr,A79N04.Estimate.fee_nonneg N,
    A80N13.uplift_nonneg hn he,Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,
    Article169.A77N16.shared_nn N,A81N18.Reserve.third_nn N,ho]

theorem rank (hn : threshold ≤ N) (he : Even N) :
    (2.599328975459101343 - 0.062858989659594 - 1.296343656948359) * H N +
    6.188800375842063396 * (H N / log N) - 0.000558000066730 * H N -
    A79N08.higher N + credits N + B81N20.margin N <
      (D b170 N : ℝ) + 3.38 * Quartic70.fourth N := by
  obtain ⟨a⟩ := exists_account hn he
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have ha := B81N14.aggregate true hn
  norm_num [B81N14.third,B81N14.fourth,B81N14.side,B81N14.free] at ha
  unfold credits A79N08.higher
  linarith only [hp,hh,ha,grouped a hn,before_raw a hn he,cancel hn,
    balance a hn he,Product86.off_diagonal hn he,A79N04.book hn,Balance78.separate hn,
    Article169.B81N14.mixed_price hn he,Article169.A77N16.exact0 hn he,
    lower_error a hn he,quartic a hn he]

#print axioms active_cost
#print axioms credits_nn
#print axioms rank

theorem fourth_bound (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.001998725257773 * H N := by
  obtain ⟨a⟩ := exists_account hn he
  linarith only [quartic a hn he,split_fee a,fee_nn a hn 1,fee_nn a hn 2,fee_nn a hn 3,
    P13.hpos (above hn)]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    1.046417327111482 * H N + 6.189014563191332844 * (H N / log N) + credits N <
      3.38 * Quartic70.fourth N + (500/89) * Rank86.openCost N +
      ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := rank hn he
  unfold B81N20.margin A79N08.higher at h
  unfold Rank86.openCost
  have hp := P13.hpos (above hn)
  linarith only [h,hp,div_nonneg hp.le (log_natCast_nonneg N),A86N11.budget hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.185059771161757 * H N + 0.178 * credits N + 1.101644592248057 * (H N / log N) <
      Rank86.openCost N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hp := P13.hpos (above hn)
  linarith only [combined hn he,fourth_bound hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem thin (hn : threshold ≤ N) (he : Even N) :
    0.106101594161757 * H N + 0.178 * credits N + 1.101644592248057 * (H N / log N) <
      B86N11.due N - B86N11.refund N +
      0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := joint hn he
  unfold Rank86.openCost at h
  linarith only [h,B86N11.net_cap hn he]

#print axioms combined
#print axioms joint
#print axioms thin

/-! Keep the actual short count instead of valuing the active ranks
by an upper sieve. Only the pure triple count remains. -/
theorem triples (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.020946511589176 * H N := by
  have h := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at h
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h,(Next75A17.pure_bounds hn he).2,A85N04.error_budget hn he,hs,hw,
    R71A10.scale_sharp hn he,P13.hpos (above hn)]

theorem one_error (a : Account N) (hn : threshold ≤ N) :
    1.00000000000001 * (full a + (A85N12.fee a 1 + A85N12.fee a 2 + A85N12.fee a 3)) -
      hard a ≤ 0.000186000018474 * H N := by
  have h4 : 0 ≤ net a 4 := sum_nonneg fun _ _ => abs_nonneg _
  unfold full A85N12.fee
  linarith only [a.cost,split_marked a,split_net a,h4,P13.hpos (above hn)]

def retained (N : ℕ) := (Band59.short N).card + Window79.extra N + A80N13.uplift N +
    B81N20.recovered N - B81N20.margin N

theorem retained_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retained N := by
  have ho : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    have hm := le_max_left (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
      (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N)
    linarith only [hm,A81N13.extra_nonneg hn,A81N04.earlyRebate_nonneg N,
      A81N04.retainedRebate_nonneg N]
  unfold retained
  linarith only [ho,Nat.cast_nonneg (α:=ℝ) (Band59.short N).card,
    Window79.extra_nn N,A80N13.uplift_nonneg hn he]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.41062577953794 * H N + 0.178 * retained N + 0.990079189835159 * (H N / log N) <
      Rank86.openCost N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨a⟩ := exists_account hn he
  have hp := P13.hpos (above hn)
  unfold retained Rank86.openCost B81N20.margin
  linarith only [hp,div_nonneg hp.le (log_natCast_nonneg N),one_error a hn,
    balance a hn he,Product86.off_diagonal hn he,A79N04.book hn,Balance78.separate hn,
    triples hn he,A86N11.budget hn he]

theorem direct_thin (hn : threshold ≤ N) (he : Even N) :
    0.33166760253794 * H N + 0.178 * retained N + 0.990079189835159 * (H N / log N) <
      B86N11.due N - B86N11.refund N +
      0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := direct hn he
  unfold Rank86.openCost at h
  linarith only [h,B86N11.net_cap hn he]

#print axioms triples
#print axioms one_error
#print axioms retained_nn
#print axioms direct
#print axioms direct_thin
