import Rank86
import B86N11
import B86N18

/-! Sum signed rows over all seven side bands before projection. Combining the
positive and negative rows charges the pure triple only once. -/


noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.C86N15
open Real Finset Sift Base59 Anchor57 Charge55
open Base60 (b)

open private Article169.A77N16.exact0 Article169.A77N16.shared Article169.A77N16.shared_nn from A77N16
open private Article169.A81N16.pair_price Article169.A81N16.paid from A81N16

open private Article169.Incidence75.kept from Incidence75
open private Article169.R70A15.budget from R70A15
open private Article169.Next75A17.fee Article169.Next75A17.base_id from Next75A17

variable {N p : ℕ}

/-- Product on the pair route. The old off-diagonal refund is removed. -/
theorem product_pair (hn : threshold ≤ N) (he : Even N) :
    2.5999502852509819 * H N + 6.191978599049586524147227031460674157 * (H N / log N) -
      Window78.cost N + A85N15.refunds N - B81N19.combined N < (D b170 N:ℝ) := by
  obtain ⟨f,hf⟩ := A85N15.schedule hn he
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold A85N15.refunds Window78.cost Window78.credit Window78.shortCredit A78N16.saved A81N16.kept
  linarith only [A85N15.balance hn he hf,A79N04.book hn,Balance78.separate hn,A85N15.raw hn he hf,
    Article169.A77N16.exact0 hn he,A85N15.lower_error hn hf,Article169.A81N16.pair_price hn he,
    Product86.off_diagonal hn he,hp,hh,A85N15.saved_le hn hf,hf.cap,hf.nn 1,hf.nn 2,hf.nn 3]

#print axioms product_pair

open R66A13 (both)
open BQ16 (countAt)


open private Article169.A81N14.cap_pos Article169.A81N14.paid_nn from A81N14
open private Article169.A78N06.block_cross from A78N06
open private Article169.A77N17.new01 Article169.A77N17.new02 Article169.A77N17.new04
  Article169.A77N17.new05 Article169.A77N17.new06 Article169.A77N17.new07 from A77N17
open private Article169.A79N03.first from A79N03
open private Article169.A85N04.widened from A85N04

open private Article169.A80N03.key_panel from A80N03
open private Article169.R66A11.spent Article169.R66A11.term_nonneg from R66A11
open private Article169.BQ16.side_eq from Route60.Q16
open A81N14 (paidKeys)
variable {s q r : ℕ}

def hit (N p i : ℕ) := (J12a.band N i).filter fun q => q ∣ N-p
def wide (N p : ℕ) := (Ico 1 8).biUnion (hit N p)

private theorem apart (N p : ℕ) : (↑(Ico 1 8 : Finset ℕ) : Set ℕ).PairwiseDisjoint (hit N p) := by
  intro i _ j _ hij
  exact disjoint_left.mpr fun q hq ht =>
    hij ((mem_filter.mp (mem_filter.mp hq).1).2.symm.trans (mem_filter.mp (mem_filter.mp ht).1).2)

theorem wide_card (hp : p ∈ V20.survivors N) :
    (wide N p).card = b N p + countAt N p 3 + countAt N p 4 + countAt N p 5 +
      countAt N p 6 + countAt N p 7 := by
  rw [wide,card_biUnion (apart N p),Article169.BQ16.side_eq hp]
  change ∑ i ∈ Ico 1 8, countAt N p i = _
  rw [show Ico 1 8 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
  simp [add_assoc]

private theorem data (hs : s ∈ wide N p) :
    s ∈ G19.late N ∧ s ∣ N-p ∧ 1 ≤ Tables.level N s ∧ Tables.level N s < 8 := by
  obtain ⟨i,hi,hq⟩ := mem_biUnion.mp hs
  obtain ⟨hl,hd⟩ := mem_filter.mp hq
  obtain ⟨hg,he⟩ := mem_filter.mp hl
  exact ⟨hg,hd,by rw [he]; exact mem_Ico.mp hi⟩

private theorem limits (hs : s ∈ wide N p) :
    0.105 ≤ V04.size N s ∧ V04.size N s < 0.1953125 := by
  obtain ⟨_,_,hj,hi⟩ := data hs
  have h1 := (V18.le_level_iff (N := N) (q := s) (j := 1) (by decide) (by decide)).mp hj
  have h5 := lt_of_not_ge (fun h ↦ hi.not_ge
    ((V18.le_level_iff (N := N) (q := s) (j := 8) (by decide) (by decide)).mpr h))
  change (((21/200:ℚ):ℝ)) ≤ V04.size N s at h1
  change V04.size N s < ((25/128:ℚ):ℝ) at h5
  norm_num at h1 h5
  exact ⟨by linarith only [h1],by linarith only [h5]⟩

private theorem late_pair (hp : p ∈ V20.survivors N) (hr : r ∈ start N p)
    (hs : s ∈ wide N p) :
    (r,s) ∈ R66A12.panel N (R70A04.price N) ∧ modulus {r,s} ∣ N-p ∧
      (589/1698:ℝ) ≤ R70A04.price N (r,s) := by
  obtain ⟨hl,hd',hj,hi⟩ := data hs
  obtain ⟨h1,h3⟩ := limits hs
  obtain ⟨hm,ha⟩ := mem_filter.mp hp
  have hpp := (mem_filter.mp (mem_filter.mp hm).1).2
  have hN : s < N := (Nat.le_of_dvd (zero_lt_one.trans ha.1) hd').trans_lt
    (Nat.sub_lt (zero_lt_one.trans (ha.1.trans_le (Nat.sub_le N p))) hpp.pos)
  have hb : s ∈ V04.band N shifted (0.311545 + 0.089) :=
    V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hN,
      (F18.mem_late.mp (mem_filter.mp hl).1).1⟩,(mem_filter.mp hl).2,
      by unfold shifted; linarith only [h1],by linarith only [h3]⟩
  have hu : V04.size N s < 0.2945 := by linarith only [h3]
  obtain ⟨h0,hd⟩ := mem_filter.mp hr
  have hne : r ≠ s := by
    intro e
    have hx : Tables.level N s = 0 := (mem_filter.mp (show s ∈ J12a.band N 0 from e ▸ h0)).2
    omega
  have hpr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp h0).1).1).1
  have hps := (mem_filter.mp (V04.mem_band.mp hb).1).2
  have h := BM19.band_size h0
  unfold ordinary at h
  have hpos : 0 < 0.178 + V04.size N r := by linarith only [h.1]
  have hf : (589/1698:ℝ) ≤ R70A04.price N (r,s) := by
    unfold R70A04.price R70A04.share R66A12.high
    dsimp only
    rw [max_eq_left (sub_nonpos.mpr hu.le),le_div_iff₀ hpos]
    exact le_max_of_le_right (by linarith only [h.2])
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h0,hb⟩,hne⟩,
    lt_of_lt_of_le (by norm_num) hf⟩,?_,hf⟩
  rw [modulus,prod_pair hne]
  exact ((Nat.coprime_primes hpr hps).mpr hne).mul_dvd_of_dvd_of_dvd hd (data hs).2.1
private def fee (N r q : ℕ) := Base57.pay N q / (0.178 + V04.size N r)

private theorem paid (hr : r ∈ start N p) :
    ((start N p).card : ℝ) - 1 + (∑ q ∈ wide N p, fee N r q) ≤
      Article169.R66A11.spent N p r := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i,
    if r ≠ q ∧ q ∣ N-p then R66A11.fee N i r q else 0
  have pos (i : ℕ) : 0 ≤ row i := sum_nonneg fun q _ ↦
    Article169.R66A11.term_nonneg hr i q
  have h0 : row 0 = ((start N p).card:ℝ) - 1 := by
    have eq : ((J12a.band N 0).filter fun q ↦ r ≠ q ∧ q ∣ N-p) = (start N p).erase r := by
      ext q
      simp only [start,mem_filter,mem_erase]
      tauto
    simp only [row,R66A11.fee,ite_true,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,
      card_erase_of_mem hr,Nat.cast_sub (card_pos.mpr ⟨r,hr⟩),Nat.cast_one]
  have side (i : ℕ) (hi : i ≠ 0) :
      (∑ q ∈ (J12a.band N i).filter (fun q ↦ q ∣ N-p), fee N r q) ≤ row i := by
    rw [sum_filter]
    refine sum_le_sum fun q hq ↦ ?_
    have hq0 : q ∉ J12a.band N 0 :=
      fun h ↦ hi ((mem_filter.mp hq).2.symm.trans (mem_filter.mp h).2)
    have hne : r ≠ q := fun e ↦ hq0 (e ▸ (mem_filter.mp hr).1)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd,ite_eq_left ⟨hne,hd⟩,R66A11.fee,ite_eq_right hi]
      exact le_rfl
    · simp only [hd,and_false,ite_false,le_refl]
  refine le_trans (b := ∑ i ∈ range 8, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 8 ≤ 16)) (fun i _ _ ↦ pos i))
  rw [wide,sum_biUnion (apart N p),show range 8 = insert 0 (Ico 1 8) by decide,
    sum_insert (by decide : 0 ∉ Ico 1 8),h0]
  refine add_le_add le_rfl (sum_le_sum fun i hi => side i ?_)
  have := (mem_Ico.mp hi).1
  omega

def wideDeposit (N p : ℕ) := ∑ r ∈ start N p, ∑ q ∈ wide N p, Panel74.residue N (r,q)
private theorem member (hv : p ∈ V20.survivors N) (hr : r ∈ start N p) (hq : q ∈ wide N p) :
    (r,q) ∈ paidKeys N := by
  have hz : (r,q) ∈ A79N01.keys N := (late_pair hv hr hq).1
  have hu : V04.size N q < 0.222 := (limits hq).2.trans (by norm_num)
  exact mem_filter.mpr ⟨Article169.A80N03.key_panel hz,hu⟩

private theorem realizes (hv : p ∈ V20.survivors N) (hr : r ∈ start N p) (hq : q ∈ wide N p) :
    Panel74.residue N (r,q) =
      (if Sift.modulus {r,q} ∣ N-p then A81N14.paid N (r,q) else 0) := by
  have hd : Sift.modulus {r,q} ∣ N-p := (late_pair hv hr hq).2.1
  have hu : V04.size N q < 0.1953125 := (limits hq).2
  simp only [ite_eq_left hd,A81N14.paid,ite_eq_left hu]

theorem wideDeposit_le (hv : p ∈ V20.survivors N) :
    wideDeposit N p ≤ A81N14.incidence N p := by
  let S := start N p ×ˢ wide N p
  have hs : S ⊆ paidKeys N := by
    rintro ⟨r,q⟩ hx
    exact member hv (mem_product.mp hx).1 (mem_product.mp hx).2
  let f := fun x : ℕ × ℕ => if Sift.modulus {x.1,x.2} ∣ N-p then A81N14.paid N x else 0
  have eq : wideDeposit N p = ∑ x ∈ S, f x := by
    rw [wideDeposit,show S = start N p ×ˢ wide N p from rfl,sum_product]
    exact sum_congr rfl fun r hr => sum_congr rfl fun q hq => realizes hv hr hq
  rw [eq]
  change (∑ x ∈ S, f x) ≤ ∑ x ∈ paidKeys N, f x
  exact sum_le_sum_of_subset_of_nonneg hs (fun x hx _ =>
    ite_nonneg (Article169.A81N14.paid_nn hx) le_rfl)
private theorem combine (hr : r ∈ start N p) (_hq : q ∈ wide N p) :
    0.629604757 ≤ fee N r q + Panel74.residue N (r,q) := by
  have h1 := (BM19.start_size hr).1
  unfold ordinary at h1
  have hd : 0 < 0.178 + V04.size N r := by linarith only [h1]
  have hp : R70A04.price N (r,q) ≤ 0.370395243 := by
    rw [R70A04.price,div_le_iff₀ hd,R70A04.share]
    dsimp only
    have h0 : 0 ≤ R66A12.high N q := le_max_left _ _
    exact max_le (by linarith only [h1]) (by linarith only [h1,h0])
  have hu : fee N r q + R70A01.fee N (r,q) = 1 := by
    unfold fee R70A01.fee BN11.price
    dsimp only
    rw [← add_div,add_sub_cancel,div_self hd.ne']
  have h : R70A01.fee N (r,q) - R70A04.price N (r,q) ≤ Panel74.residue N (r,q) := le_max_right _ _
  linarith only [hp,hu,h]

private theorem in_single (hp : p ∈ both N) : p ∈ single N :=
  (mem_filter.mp (show p ∈ BQ19.positive N from
    (mem_union.mp hp).elim R64A06.active_positive R64A06.active_positive)).1

private theorem incl (hp : p ∈ V20.survivors N) :
    wide N p ⊆ A81N14.small N p := by
  have hlt : p < N := by have h := (mem_filter.mp hp).2.1; omega
  intro q hq
  obtain ⟨hl,hd,hi,_⟩ := data hq
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨(F18.mem_late.mp (mem_filter.mp hl).1).1,hd,Nat.sub_ne_zero_of_lt hlt⟩,fun h ↦ ?_⟩,
    (limits hq).2.trans (by norm_num)⟩
  have hz := (mem_filter.mp (mem_filter.mp h).1).2
  omega

/-- Signed payment before the rank-three or rank-four projection. -/
def debit (N p : ℕ) : ℝ :=
  2 * ((start N p).card.choose 2:ℝ) - (start N p).card +
    0.629604757 * (start N p).card * (wide N p).card

private theorem single_price (hp : p ∈ both N) :
    debit N p + A81N14.row N p ≤ 0 := by
  have hs := in_single hp
  have hv := (mem_inter.mp (mem_filter.mp hs).1).1
  have ha : ((wide N p).card:ℝ) ≤ (A81N14.small N p).card :=
    Nat.cast_le.mpr (card_le_card (incl hv))
  have hg : 0 ≤ (∑ q ∈ rest N p \ A81N14.small N p, Base57.pay N q) / R66A11.cap N p :=
    div_nonneg (sum_nonneg fun q _ => BG01.pay_nonneg N q) (Article169.A81N14.cap_pos N p).le
  norm_num [debit,(mem_filter.mp hs).2,Nat.choose]
  linarith only [ha,hg,A81N14.row_bound hs]

private theorem outside_price (hp : p ∈ V20.survivors N) :
    debit N p ≤ R66A11.slack N p + A81N14.incidence N p := by
  have h := sum_le_sum (s := start N p) fun r hr => sub_le_sub_left (paid hr) (1:ℝ)
  rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
  have hi : 0 ≤ (if p ∈ BQ19.positive N then (1:ℝ) else 0) := by split <;> norm_num
  have hc := sum_le_sum (s := start N p) fun r hr =>
    sum_le_sum (s := wide N p) fun q hq => combine hr hq
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib] at hc
  unfold R66A11.slack
  have hd := wideDeposit_le hp
  unfold wideDeposit at hd
  rw [debit,Nat.cast_choose_two]
  linarith only [h,hi,hc,hd]

private theorem debit_cap (hp : p ∈ V20.survivors N) :
    debit N p ≤ 605 := by
  have ha := Clip76.cap hp
  have hw := wide_card hp
  have hside := Article169.BQ16.side_eq hp
  have hc := Article169.R70A15.budget hp
  have hk : ((start N p).card:ℝ) ≤ 11 := by exact_mod_cast (show (start N p).card ≤ 11 by omega)
  have hj : ((wide N p).card:ℝ) ≤ 11 := by
    exact_mod_cast (show (wide N p).card ≤ 11 by omega)
  rw [debit,Nat.cast_choose_two]
  nlinarith only [hk,hj,Nat.cast_nonneg (α:=ℝ) (start N p).card]

theorem clean_debit (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, debit N p) - 1210*(H N/10^150) ≤
      ∑ p ∈ Base57.clean N, debit N p := by
  let f := fun p => if p ∈ single N then 0 else debit N p
  have hi := Article169.Incidence75.kept hn f (fun p hp => by
    unfold f
    split
    · norm_num
    exact debit_cap hp) (fun p hp => ite_eq_left hp)
  have hs : single N ⊆ Base57.clean N := filter_subset _ _
  have hv := hs.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left)
  have hf (s : Finset ℕ) : ∑ p ∈ s \ single N, f p = ∑ p ∈ s \ single N, debit N p :=
    sum_congr rfl fun p hp => ite_eq_right (mem_sdiff.mp hp).2
  have hz : ∑ p ∈ single N, f p = 0 := sum_eq_zero fun p hp => ite_eq_left hp
  rw [← sum_sdiff hv,hz,add_zero,hf,hf,sum_sdiff_eq_sub hv,sum_sdiff_eq_sub hs] at hi
  linarith only [hi]

theorem total_debit (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, debit N p) + A81N14.signed N ≤
      Finish67.spill N + A81N14.unused N + 0.6 * Base58.triples N + 1210*(H N/10^150) := by
  have hc : both N ⊆ Base57.clean N := fun p hp => (mem_filter.mp (in_single hp)).1
  have hv : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hs := sum_le_sum (s := both N) fun p hp => single_price hp
  rw [sum_add_distrib,sum_const_zero] at hs
  have ho := sum_le_sum (s := Base57.clean N \ both N) fun p hp =>
    outside_price (hv (mem_sdiff.mp hp).1)
  have hu : (∑ p ∈ Base57.clean N \ both N, A81N14.incidence N p) ≤ A81N14.unused N :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff hv (Subset.refl _))
      (fun p hp _ => sum_nonneg fun _ hx => ite_nonneg (Article169.A81N14.paid_nn hx) le_rfl)
  have ht : (∑ p ∈ Base57.clean N \ both N, ((start N p).card.choose 3:ℝ)) ≤ Base58.triples N :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans hv) fun _ _ _ => Nat.cast_nonneg _
  have he : Finish67.spill N = ∑ p ∈ Base57.clean N \ both N,
      (R66A11.slack N p - 0.6 * ((start N p).card.choose 3:ℝ)) := rfl
  rw [sum_sub_distrib,← mul_sum] at he
  rw [sum_add_distrib,sum_sdiff_eq_sub hc] at ho
  unfold A81N14.signed
  linarith only [clean_debit hn,he,ho,hu,ht,hs]

#print axioms total_debit

def incidences (N : ℕ) := Base60.mixed N + Anchor57.block N 3 +
  Anchor57.block N 4 + Anchor57.block N 5 + Anchor57.block N 6 + Anchor57.block N 7

theorem identity (N : ℕ) :
    ∑ p ∈ V20.survivors N, debit N p =
      2*BQ16.diag N 0 - J12a.bandCount N 0 + 0.629604757 * incidences N := by
  have he : J12a.bandCount N 0 = ∑ p ∈ V20.survivors N, ((start N p).card:ℝ) := by
    have h := BM01.start_sum N
    simp only [sum_const,nsmul_eq_mul,← sum_mul] at h
    linarith only [h]
  rw [he,incidences,Article169.A78N06.block_cross (by decide : 3 ∈ Ico 3 12),
    Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12),
    Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12),
    Article169.A78N06.block_cross (by decide : 6 ∈ Ico 3 12),
    Article169.A78N06.block_cross (by decide : 7 ∈ Ico 3 12)]
  simp only [BQ16.diag,BQ16.cross,Base60.mixed,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [debit,wide_card hp]
  rw [show countAt N p 0 = (start N p).card from rfl,Base60.a]
  push_cast
  ring

local notation "feeAt" => Article169.Next75A17.fee

private theorem error_weight (N : ℕ) :
    2 * feeAt N 0 + 0.629604757 * (feeAt N 1 + feeAt N 4 + feeAt N 14 + feeAt N 15 +
      feeAt N 16 + feeAt N 17) ≤ 2 * Next75A17.pairErr N := by
  simp only [Article169.Next75A17.fee,Next75A17.pairErr,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have h : 0 ≤ BG08.loss N (BE07.radius N) t := abs_nonneg _
  split_ifs <;> first | omega | linarith only [h]

def baseBill (N : ℕ) := J12a.bandCount N 0 - 2 * BQ16.diag N 0 -
  0.629604757 * incidences N + Base58.triples N

open private Article169.A80N17.off Article169.A80N17.cellErr Article169.A80N17.expanded
  Article169.A80N17.cell_nn from A80N17
open private Article169.A77N17.rate from A77N17
open private Article169.A77N06.blocks Article169.A77N06.fibers Article169.A77N06.grid from A77N06
open private Article169.BQ16.keys from Route60.Q16
open private Article169.Next75A17.base from Next75A17

private theorem num03 : 0.120774466451 ≤ Article169.A77N17.rate 0 3 := by decide +kernel

theorem new03 (hn : threshold ≤ N) (he : Even N) :
    0.120774466451 * Article169.Next75A17.base N - Article169.A80N17.cellErr N 0 3 ≤
    Anchor57.block N 3 := by
  rw [Article169.A78N06.block_cross (by decide : 3 ∈ Ico 3 12),
    show (0.120774466451:ℝ) = ((0.120774466451:ℚ):ℝ) by norm_num]
  exact Article169.A80N17.off (i := 0) (j := 3) hn he
    (by decide) (by decide) (by decide +kernel) (by decide) num03

/-- The 03 modulus cannot come from either 00--22 or an 0j key with j ≥ 4.
Thus the 03 pair rectangle is charged against the same two units. -/
theorem shared_error (N : ℕ) :
    Next75A17.pairErr N + Article169.A80N17.cellErr N 0 3 ≤ A80N17.wideErr N := by
  have hsub : Next75A17.rows N ∪ Article169.BQ16.keys N 0 3 ⊆
      Article169.A80N17.expanded N := by
    refine union_subset subset_union_left ?_
    intro t ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨(0,3),by decide,ht⟩)
  have hd : Disjoint (Next75A17.rows N) (Article169.BQ16.keys N 0 3) := by
    refine disjoint_left.mpr fun t ht hu => ?_
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hu
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    have h0 : Tables.level N p = 0 := (mem_filter.mp hp).2
    have h3 : Tables.level N q = 3 := (mem_filter.mp hq).2
    rcases mem_union.mp ht with h|h
    · have hh : q ∈ Duo55.early N := (mem_powersetCard.mp h).1 (by simp)
      have hl : Tables.level N q < 3 := (mem_filter.mp hh).2
      omega
    obtain ⟨l,hl,h⟩ := mem_biUnion.mp h
    obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp h
    have hy : Tables.level N y = l := (mem_filter.mp (mem_product.mp (mem_filter.mp hxy).1).2).2
    have h4 : 4 ≤ l := (mem_Ico.mp hl).1
    change ({x,y} : Finset ℕ) = {p,q} at eq
    have hyp : y ∈ ({p,q} : Finset ℕ) := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at hyp
    rcases hyp with rfl|rfl <;> omega
  have h := sum_le_sum_of_subset_of_nonneg (f := BG08.loss N (BE07.radius N)) hsub
    (fun _ _ _ => abs_nonneg _)
  rw [sum_union hd] at h
  exact h

theorem price (hn : threshold ≤ N) (he : Even N) :
    baseBill N + 4 * A78N17.plus00 N +
      1.150142887482 * (H N / log N) ≤ 1.283301154197 * H N := by
  have hp := P13.hpos (above hn)
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold baseBill incidences
  rw [BQ16.mixed_eq]
  linarith only [ht,(Next75A17.pure_bounds hn he).2,hp,h1,h3,
    div_nonneg hp.le (log_natCast_nonneg N),A85N04.error_budget hn he,error_weight N,
    Article169.A85N04.widened N,Article169.Next75A17.base_id N,Article169.A79N03.first hn he,
    A78N17.price00 hn he,Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,
    Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,
    Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,
    new03 hn he,shared_error N,Article169.A80N17.cell_nn N 0 3,R71A08.base_tight hn he]

def retained (N : ℕ) := B81N14.carry N + A78N03.credit N 0.222 + A79N08.choice N +
  A81N14.shortfall N + Window79.extra N + A80N13.uplift N +
  (B81N20.recovered N - B81N20.margin N)

theorem retained_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retained N := by
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ A81N14.shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have ho : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    have hm := le_max_left (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
      (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N)
    linarith only [hm,A81N13.extra_nonneg hn,A81N04.earlyRebate_nonneg N,
      A81N04.retainedRebate_nonneg N]
  unfold retained B81N14.carry
  linarith only [hb,hs,ho,A79N16.orient_nn N,A79N08.early_nn N,Window79.extra_nn N,
    A78N03.credit_nonneg N 0.222,A79N08.choice_nonneg N,A80N13.uplift_nonneg hn he]

theorem raw (hn : threshold ≤ N) (he : Even N) :
    2.390319903099078 * H N + 6.16827631687 * (H N / log N) + retained N <
    baseBill N + (500/89)*Rank86.openCost N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  have ha := total_debit hn
  rw [identity N] at ha
  unfold baseBill Rank86.openCost retained B81N20.margin
  linarith only [hp,hh,ha,A85N12.grouped a hn,A85N12.before a hn he,
    A85N12.balance a hn he,Product86.off_diagonal hn he,
    A79N04.book hn,Balance78.separate hn,A86N11.budget hn he,
    A85N12.fee_nn a hn 3,A85N12.fee_nn a hn 4]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    1.107018748902 * H N + 7.318419204352 * (H N / log N) + retained N +
    4 * A78N17.plus00 N <
    (500/89)*Rank86.openCost N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [raw hn he,price hn he,P13.hpos (above hn)]

#print axioms identity
#print axioms price
#print axioms raw
#print axioms joint

theorem due_margin (hn : threshold ≤ N) (he : Even N) :
    0.118091160304 * H N + 1.3026 * (H N / log N) + 0.178 * retained N +
      0.712 * A78N17.plus00 N <
    B86N11.due N - B86N11.refund N +
      0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := joint hn he
  unfold Rank86.openCost at h
  have hp := P13.hpos (above hn)
  linarith only [h,B86N11.net_cap hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem count (hn : threshold ≤ N) (he : Even N)
    (h : B86N11.due N - B86N11.refund N ≤ 0.118091160304 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [due_margin hn he,h,A78N17.plus_nonneg N,retained_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms new03
#print axioms due_margin
#print axioms count

theorem open_count (hn : threshold ≤ N) (he : Even N)
    (h : Rank86.openCost N ≤ 0.197049337304 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [joint hn he,h,A78N17.plus_nonneg N,retained_nn hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms shared_error
#print axioms open_count

/- The unpaid rows have at most one hit in bands 1 to 5.
Their exact unit cost retains all eight bands beyond Clip76.tail. -/
open private Article169.B76N04.no_anchor from B76N04
open private Article169.Next75A18.limits from Next75A18

def later (N p : ℕ) :=
  ∑ i ∈ Ico 8 16, ∑ q ∈ J12a.band N i with q ∣ N-p, Base57.pay N q

def discount (N p : ℕ) :=
  ∑ i ∈ Ico 8 16, max 0 (0.2945 - Range52.edge (i+1)) * (countAt N p i:ℝ)

theorem later_floor (hn : threshold ≤ N) (p : ℕ) : discount N p ≤ later N p := by
  refine sum_le_sum fun i hi => ?_
  have hu := (mem_Ico.mp hi).2
  rw [countAt,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq => ?_
  have h := (Article169.Next75A18.limits hn hu (mem_filter.mp hq).1).2
  unfold Base57.pay Base57.y
  exact max_le_max le_rfl (sub_le_sub_left h.le _)

theorem exact_thin (hn : threshold ≤ N) (hp : p ∈ B86N11.thin N) :
    A85N11.adjusted N p + A77N04.outside N p + later N p = 0.178 := by
  obtain ⟨hl,hb⟩ := mem_filter.mp hp
  have hf := (mem_filter.mp hl).1
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hside := Article169.BQ16.side_eq hs
  have hh : A81N07.hits N p = 0 := by
    rcases (show b N p = 0 ∨ A81N07.u N p = 0 by omega) with h|h <;>
      simp [A81N07.hits,h]
  rw [A85N11.adjusted_eq hf hn,hh,Nat.choose_eq_zero_of_lt (show b N p < 2 by omega),
    Nat.choose_eq_zero_of_lt (show countAt N p 2 < 3 by omega)]
  let row (i : ℕ) := ∑ q ∈ J12a.band N i with q ∣ N-p, Base57.pay N q
  have hrows : (∑ i ∈ range 16, row i) = Base57.cost N p := by
    rw [BG01.cost_eq hn hs]
    simp only [row,J12a.band,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q hq ↦ ?_
    have hlev : Tables.level N q < 16 :=
      (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
        (F18.mem_late.mp (mem_filter.mp hq).1).2.2
    simp [hlev]
  rw [← sum_range_add_sum_Ico row (by decide : 8 ≤ 16),
      ← sum_range_add_sum_Ico row (by decide : 3 ≤ 8)] at hrows
  simp only [sum_range_succ,sum_range_zero,zero_add] at hrows
  have h0 := B76N04.row_exact N p
  rw [Article169.B76N04.no_anchor (mem_filter.mp hf).2,(mem_filter.mp hf).2] at h0
  have hzero : row 0 = 0 := by simpa [row] using h0.symm
  have h1 : Exact78.side N p = row 1 + row 2 := Exact78.side_eq N p
  have h2 : A77N04.outside N p = ∑ i ∈ Ico 3 8, row i := rfl
  have h3 : later N p = ∑ i ∈ Ico 8 16, row i := rfl
  unfold Exact78.raw Base57.score
  push_cast
  linarith only [hrows,hzero,h1,h2,h3]

def thinBill (N : ℕ) :=
  ∑ p ∈ B86N11.thin N, (0.178 - Clip76.tail N p - discount N p)

theorem due_le (hn : threshold ≤ N) : B86N11.due N ≤ thinBill N := by
  refine sum_le_sum fun p hp => ?_
  linarith only [exact_thin hn hp,later_floor hn p,Exact78.tail_le N p]

theorem thin_count (hn : threshold ≤ N) (he : Even N)
    (h : thinBill N ≤ 0.118091160304 * H N + B86N11.refund N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  count hn he (by linarith only [h,due_le hn])

#print axioms exact_thin
#print axioms thin_count
end Article169.C86N15
