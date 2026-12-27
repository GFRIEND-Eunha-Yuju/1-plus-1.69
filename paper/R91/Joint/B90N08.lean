import A90N06
import A86N14
import Fine90
import Ledger90
/-! Cross incidence after the anchor, with a size budget on every surviving row. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.B90N08
open Finset Real Sift Charge55 Anchor57
open A90N18 (Y marksAt M core wing)
open A90N08 (pairAt pairs more pair_eq)
open BQ16 (countAt)
open Clip90 (saved)
open Tail90 (tailT)
open private Article169.Anchor90.occupancy from Anchor90
open private Article169.BQ04.low_floor from Route60.Q04
variable {N p : ℕ}

private theorem counts (s : List ℕ) :
    s.count 0 + (∑ i ∈ range 10, s.count (i+1)) ≤ s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.count_cons,beq_iff_eq,List.length_cons,sum_add_distrib]
    have h : (∑ j ∈ range 10, if i = j+1 then 1 else 0) ≤ (if i = 0 then 0 else 1) := by
      rw [sum_boole]
      split
      · subst i
        simp
      exact card_le_one_iff.mpr fun ha hb ↦ by
        have hA := (mem_filter.mp ha).2
        have := (mem_filter.mp hb).2
        omega
    split_ifs at h ⊢ <;> omega

theorem budget (hp : p ∈ V20.survivors N) :
    100 * (start N p).card + 120 * more N p ≤ 1148 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,pp⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (pp.pos.trans (mem_range.mp hm)) pp.pos) hr
  have hf := Article169.BQ04.low_floor (V20.low N (N-p))
    (fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)
  have hz : (V20.low N (N-p)).count 0 = (start N p).card :=
    (BN01.band_card hp (by decide : 0 < 16)).symm
  have he : more N p = ∑ i ∈ range 10, (V20.low N (N-p)).count (i+1) := by
    refine sum_congr rfl fun i hi ↦ BN01.band_card hp ?_
    have := mem_range.mp hi
    omega
  have hl := counts (V20.low N (N-p))
  omega

def units (a b : ℕ) : ℕ := (3-a)*a*b.choose 2
def crossAt (N p : ℕ) : ℝ := units (start N p).card (more N p)
def cross (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, crossAt N p

theorem cross_nn (N : ℕ) : 0 ≤ cross N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private theorem table : ∀ a ∈ range 12, ∀ b ∈ range 10, 100*a+120*b ≤ 1148 →
    6*(2*a.choose 2 + a*b + (if a+b = 1 ∧ a ≠ 0 then 1 else 0)) + units a b ≤
      6*(a + 3*(a+b-2) + 8*a.choose 4) := by decide +kernel

theorem row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) + crossAt N p / 6 ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 8 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  obtain ⟨h1,h2⟩ := Article169.Anchor90.occupancy hn hp
  have hb := budget hp
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) hb
  have hr : 6*(2*(start N p).card.choose 2 + (start N p).card * more N p +
      (if p ∈ wing N Y then 1 else 0)) + units (start N p).card (more N p) ≤
      6*((start N p).card + 3 * Anchor90.excess N p + 8 * (start N p).card.choose 4 +
      (if p ∈ tailT N then 1 else 0)) := by
    have hi : p ∈ tailT N ↔ p ∈ wing N Y ∧ (start N p).card = 0 := mem_filter
    have hx : p ∈ wing N Y → marksAt N p Y = 1 := fun h ↦ (mem_filter.mp h).2
    unfold Anchor90.excess
    by_cases hT : p ∈ wing N Y
    · have hm := hx hT
      by_cases hz : (start N p).card = 0
      · rw [ite_eq_left hT,ite_eq_left (hi.mpr ⟨hT,hz⟩)]
        split_ifs at ht <;> omega
      · rw [ite_eq_left hT,ite_eq_right (fun h ↦ hz (hi.mp h).2)]
        split_ifs at ht <;> omega
    · rw [ite_eq_right hT,ite_eq_right (fun h ↦ hT (hi.mp h).1)]
      split_ifs at ht <;> omega
  unfold pairAt crossAt
  have hr' := (Nat.cast_le (α:=ℝ)).mpr hr
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] at hr'
  linarith only [hr']

theorem combined (hn : threshold ≤ N) :
    A90N08.pairs N + ((wing N Y).card:ℝ) + cross N / 6 ≤ J12a.bandCount N 0 + 3 * saved N Y +
      8 * Quartic70.fourth N + ((tailT N).card:ℝ) := by
  have h := sum_le_sum fun p hp ↦ row hn hp
  unfold Anchor90.excess at h
  unfold saved cross
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',← pair_eq,BM13.count] at h
  exact h

theorem weighted (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3 +
      cross N / 18 ≤ 2 * (D12 N:ℝ) + (2 * ((wing N Y).card:ℝ) + (tailT N).card)/3 +
      2 * ((core N Y).card:ℝ) + 8/3 * Quartic70.fourth N + 2 * H N / 10^107 := by
  linarith only [Clip90.chen_cut hn Y,Clip90.split N Y,combined hn]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76226111399751 * H N + 2/3 * A78N17.plus00 N + cross N / 36 +
      3.38155580302465 * (H N / log N) < (D12 N:ℝ) := by
  linarith only [A90N18.joint hn he,weighted hn,A90N08.net hn he,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76226111399751 * H N < (D12 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [signed hn he,A78N17.plus_nonneg N,cross_nn N,
    div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms budget
#print axioms combined
#print axioms weighted
#print axioms signed
#print axioms chen

section Positive
open private Article169.A81N18.Reserve.narrow_lower from A81N18
open private Article169.A76N15.scale_pos Article169.A76N15.scale
  Article169.A76N15.localCount Article169.A76N15.extra_eq from A76N15
open private Article169.B76N15.lc_le from B76N15
open private Article169.A76N16.pair11 from A76N16
open private Article169.A77N16.shared_nn Article169.A77N16.loss_nn from A77N16
local notation "smallX" => Article169.A76N15.scale
local notation "lc" => Article169.A76N15.localCount

/-- At three anchors the narrow 011 incidence vanishes after the 0011 subtraction. -/
theorem incidence (hn : threshold ≤ N) :
    2 * A76N15.raw N - A76N15.extra N (J12a.band N 0) ≤ cross N := by
  have ha : A76N15.raw N = ∑ p ∈ V20.survivors N, (lc N p:ℝ) := by
    simp only [A76N15.raw,A76N15.actual,← Prime55.count_eq,S14.count,
      Article169.A76N15.localCount,← sum_boole]
    rw [sum_comm]
  rw [ha,Article169.A76N15.extra_eq hn (A76N15.low_sub hn) (Subset.refl _),
    mul_sum,← sum_sub_distrib,cross]
  refine sum_le_sum fun p _ ↦ ?_
  change 2 * (lc N p:ℝ) - ((countAt N p 0:ℝ)-1) * lc N p ≤ _
  have ht := Article169.B76N15.lc_le hn p
  rw [Article169.A76N16.pair11] at ht
  change _ ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) at ht
  have hm : countAt N p 1 ≤ more N p :=
    single_le_sum (f:=fun i ↦ countAt N p (i+1)) (fun _ _ ↦ Nat.zero_le _)
      (by decide : 0 ∈ range 10)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (Nat.choose_le_choose 2 hm)
  have hk : 3 - (countAt N p 0:ℝ) ≤ ((3-countAt N p 0:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 3 ≤ 3-countAt N p 0 + countAt N p 0 by omega)
  have h := ht.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  change _ ≤ (((3-countAt N p 0) * countAt N p 0 * (more N p).choose 2:ℕ):ℝ)
  simp only [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (lc N p)),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (3-countAt N p 0))]

theorem cross_lower (hn : threshold ≤ N) (he : Even N) :
    0.00000279766423 * H N ≤ cross N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hm := A76N15.mass_lower hn
  have hs := mul_le_mul (R71A08.base_tight hn he) hm (by norm_num)
    (Article169.A76N15.scale_pos hn he)
  change 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) * 0.0000016823 ≤
    smallX N * A76N15.mass3 N at hs
  have hq : Z10.mass (J12a.band N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hp := P13.hpos (above hn)
  have hk : 0 ≤ 3.32 * smallX N * A76N15.mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (Article169.A76N15.scale_pos hn he))
      (by linarith only [hm])
  have hu := A86N14.extra_upper a hn he (Subset.refl (J12a.band N 0))
  unfold A86N14.pad at hu
  have ht := A85N12.lower_error a hn he
  unfold A85N12.fee at ht
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hs,Article169.A81N18.Reserve.narrow_lower hn he,hu,
    mul_le_mul_of_nonneg_left hq hk,hp,div_nonneg hp.le (log_natCast_nonneg N),
    incidence hn,ht,Article169.A77N16.shared_nn N,
    Article169.A77N16.loss_nn N (Triple67.window N), A86N14.spare_le a,
    A85N12.split_net a,ha,hx 1,hx 2]

theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.7622611917104 * H N < (D12 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [signed hn he,A78N17.plus_nonneg N,cross_lower hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms incidence
#print axioms cross_lower
#print axioms improved
end Positive

section Price
open Kernel53 Scheme53 Ideal53 Ux17 Duo55
open private Article169.A80N17.expanded Article169.A80N17.degree
  Article169.A80N17.included from A80N17
local notation "expanded" => Article169.A80N17.expanded

/-- Use only rank two of the untruncated account for the entire pair support. -/
theorem wide (hn : threshold ≤ N) (he : Even N) :
    A80N17.wideErr N ≤ 0.000000000006033 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have info (t : Finset ℕ) (ht : t ∈ expanded N) :
      (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    swap
    · exact (Article169.A80N17.included hn h).2
    rcases mem_union.mp h with h|h
    · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
    have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
    exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
  have ht : A80N17.wideErr N ≤ 1.00000000000001 * A85N12.fee a 2 :=
    A85N12.flagged a hn he (D:=BE07.radius N) (s:=expanded N)
      (by norm_num [ordinary]) le_rfl (fun t h ↦ (info t h).1)
      (fun _ h ↦ Article169.A80N17.degree hn h) (fun t h ↦ (info t h).2) (fun _ ↦ false)
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold A85N12.fee at ht
  linarith only [ht,A85N12.split_net a,hx 1,hx 3,hx 4,ha,P13.hpos (above hn)]

open private Article169.C89N02.old_eq from C89N02

theorem first (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 0 ≤ 2.43250112157941 * H N := by
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have hf : J12a.band N 0 ⊆ C89N02.marks N := by
    refine hs.trans ?_
    rw [← Article169.C89N02.old_eq hn]
    intro q hq
    obtain ⟨hq,hd,hl,hu⟩ := V04.mem_band.mp hq
    exact V04.mem_band.mpr ⟨hq,hd,hl,hu.trans (by norm_num)⟩
  have herr : (∑ q ∈ J12a.band N 0, Charge55.excess N (R70A12.wide N) q) ≤
      0.000000000000504 * H N :=
    (sum_le_sum_of_subset_of_nonneg hf fun _ _ _ ↦ abs_nonneg _).trans (C89N02.fullBV hn he)
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h0 : (∑ q ∈ J12a.band N 0, C89N02.term N q) ≤ 0.18853178635339 :=
    (A90N06.band_mass hn (by decide : 0 < 16)).trans_eq (by norm_num [A90N06.budget,List.getD])
  have h1 := mul_le_mul_of_nonneg_right h0 hb
  have hx : BE11.base N ≤ 12.90233953981291 * H N := R71A10.scale_sharp hn he
  have h := sum_le_sum (s:=J12a.band N 0) fun q hq ↦
    C89N02.upper_test hn he (Prime55.facts hn (hs hq)).1
  rw [sum_add_distrib,← sum_mul] at h
  rw [Band55.count_band]
  linarith only [h,h1,hx,herr,P13.hpos (above hn)]

theorem net (hn : threshold ≤ N) (he : Even N) :
    4 * A78N17.plus00 N - 0.73252207159751 * H N ≤ A90N08.pairs N - J12a.bandCount N 0 := by
  linarith only [first hn he,wide hn he,A90N08.pair_price hn he,P13.hpos (above hn)]

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    0.76244954901142 * H N + 2/3 * A78N17.plus00 N + cross N / 36 +
      3.38155580302465 * (H N / log N) < (D12 N:ℝ) := by
  linarith only [A90N18.joint hn he,weighted hn,net hn he,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem unconditional (hn : threshold ≤ N) (he : Even N) :
    0.7624496267243 * H N < (D12 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [sharp hn he,A78N17.plus_nonneg N,cross_lower hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms wide
#print axioms first
#print axioms net
#print axioms sharp
#print axioms unconditional
end Price
theorem log_cut :
    log ((1-0.476191675462106846756)/0.476191675462106846756) ≤ 0.095305371815883255001 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476191675462106846756) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000348844 * H N < (D 0.90909528 N:ℝ) := by
  have h := unconditional hn he
  rw [P01.split 0.90909528, Nat.cast_add] at h
  have h' := Fine89.excluded hn he (b:=0.90909528) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.90909528 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p90909528 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90909528 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p90909528

open A90N09.Coupled (pairWave)
theorem wave (hn : threshold ≤ N) (he : Even N) :
    0.049094024552957674 * H N + 2/3 * A78N17.plus00 N <
      (D b170 N:ℝ) + pairWave N 4 / 8 := by
  have h := sharp hn he
  rw [P01.split b170,Nat.cast_add] at h
  have hp := P13.hpos (above hn)
  linarith only [h, Ledger90.wave hn he,cross_lower hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.392724682359661392 * H N + 16/3 * A78N17.plus00 N < pairWave N 4 := by
  linarith only [wave hn he,hd]
#print axioms wave
#print axioms obstruction
end Article169.B90N08
