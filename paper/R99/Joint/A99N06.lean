import Score98
import A98N06

/-! In the 011 triple contribution, seven side primes force at least
nine marks off the exceptional set. Eight are impossible. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.A99N06
open Finset Real Sift Charge55 Anchor57 GoldbachBelowTwo.Sieve
open A90N18 (Y marksAt wing)
open A92N06.Extra (more pairAt)
open A92N08 (liftUnits)
open Clip90 (saved)
open Tail90 (tailT)
open B90N08 (cross crossAt units)
open Union92 (extraAt liftAt liftSum crowded hit)
open BQ16 (countAt)
open private Article169.BQ04.low_floor from Route60.Q04
variable {N p : ℕ}

open private Article169.A96N06.broad Article169.A96N06.occupancy
  Article169.A96N06.split_band Article169.A96N06.counts from A96N06
local notation "broad" => Article169.A96N06.broad


open Full96 (enlarged)

open A76N15 (sideCount smallCount low_sub side_sub)
open A97N20 (refund11)

open V04 (size)
open A98N06 (keep kept)
open private Article169.A76N15.value Article169.A76N15.value_pos
  Article169.A76N15.local_eq from A76N15
open private Article169.R66A17.bounds from R66A17
local notation "v011" => Article169.A76N15.value

theorem seven (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hc : p ∉ Exceptions.removed N) (ha : 1 ≤ (start N p).card)
    (hs : 7 ≤ sideCount N p) :
    sideCount N p = 7 ∧ 9 ≤ marksAt N p Y := by
  have hex : p ∈ Exceptions.clean N := mem_sdiff.mpr
    ⟨(mem_filter.mp (mem_filter.mp hp).1).1,hc⟩
  have hclean : p ∈ Base57.clean N := mem_inter.mpr ⟨hp,hex⟩
  have hr := (mem_filter.mp hp).2
  obtain ⟨_,hpn,_,ht,_⟩ := Exceptions.conditions hex hr
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hN := (Nat.cast_pos (α:=ℝ)).mpr (zero_lt_one.trans (above hn))
  have hpos : 0 < Sector.tiny N := by unfold Sector.tiny; positivity
  let F := (N-p).primeFactors
  let S := (A76N15.side N).filter fun q ↦ q ∣ N-p
  have hsum : 0.99 < ∑ q ∈ F, size N q := by
    rw [(BG19.clean_sizes hclean).2,size,lt_div_iff₀ hL]
    linarith only [log_lt_log hpos ht,D89N06.tiny_log_fine hn,hL]
  have hcap : ∑ q ∈ F, size N q ≤ 1 := BG02.sum_size (above hn) (Nat.sub_le N p)
  have sub : S ⊆ F := by
    intro q hq
    obtain ⟨h,d⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(Prime55.facts hn (mem_filter.mp (side_sub hn h)).1).1,
      d,(Nat.sub_pos_of_lt hpn).ne'⟩
  have bounds (q : ℕ) (hq : q ∈ S) : 0.105 ≤ size N q ∧ size N q < 0.1065 :=
    (Article169.R66A17.bounds hn (a:=0.105) (b:=0.1065)
      (mem_filter.mp (mem_filter.mp hq).1).1).2
  have lo : (S.card:ℝ)*0.105 ≤ ∑ q ∈ S, size N q := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q h ↦ (bounds q h).1
  have hi : ∑ q ∈ S, size N q ≤ (S.card:ℝ)*0.1065 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q h ↦ (bounds q h).2.le
  have left : ((F \ S).card:ℝ)*0.087 ≤ ∑ q ∈ F \ S, size N q := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q h ↦ le_trans (by norm_num : (0.087:ℝ) ≤ 100/1149)
      (hr.2 q (mem_sdiff.mp h).1)
  have cnt : 7 ≤ S.card := hs
  obtain ⟨r,hr0⟩ := card_pos.mp ha
  have rr : r ∈ F \ S := mem_sdiff.mpr ⟨BM19.start_subset hpn hr0,
    fun h ↦ (BM19.band_size (mem_filter.mp hr0).1).2.not_ge (bounds r h).1⟩
  have h1 : (1:ℝ) ≤ (F \ S).card := by exact_mod_cast (card_pos.mpr ⟨r,rr⟩ : 0 < (F \ S).card)
  have he := sum_sdiff (f:=size N) sub
  have h8 : S.card ≤ 8 := by
    by_contra! h
    have h9 : (9:ℝ) ≤ S.card := by exact_mod_cast (show 9 ≤ S.card by omega)
    linarith only [he,h9,h1,left,lo,hcap]
  have h2 : 2 ≤ (F \ S).card := by
    by_contra! h
    have h₀ := card_pos.mpr ⟨r,rr⟩
    obtain ⟨u,hu⟩ := card_eq_one.mp (show (F \ S).card = 1 by omega)
    rw [hu,mem_singleton] at rr
    subst u
    rw [hu,sum_singleton] at he
    have h8' : (S.card:ℝ) ≤ 8 := by exact_mod_cast h8
    linarith only [he,hsum,hi,h8',(BM19.band_size (mem_filter.mp hr0).1).2]
  have h7 : S.card = 7 := by
    have h2' : (2:ℝ) ≤ (F \ S).card := by exact_mod_cast h2
    by_contra h
    have h8' : (8:ℝ) ≤ S.card := by exact_mod_cast (show 8 ≤ S.card by omega)
    linarith only [he,h8',h2',left,lo,hcap]
  refine ⟨h7,?_⟩
  have hall : ∀ q ∈ F, size N q < Y := by
    intro q hq
    by_cases h : q ∈ S
    · exact (bounds q h).2.trans (by norm_num [Y])
    have hq' : size N q ≤ ∑ t ∈ F \ S, size N t :=
      single_le_sum (f:=size N) (fun t ht ↦ div_nonneg (log_natCast_nonneg t)
        (log_natCast_nonneg N)) (mem_sdiff.mpr ⟨hq,h⟩)
    rw [h7,Nat.cast_ofNat] at lo
    unfold Y
    linarith only [he,hq',lo,hcap]
  change 9 ≤ (F.filter fun q ↦ size N q < Y).card
  rw [filter_true_of_mem hall]
  have := card_sdiff_add_card_eq_card sub
  omega

#print axioms seven

/-- The debit covers the rows discarded by the squarefree and size tests. -/
def debit (N p : ℕ) : ℝ := if p ∈ Exceptions.removed N then 20 else 0
def bonus (N p : ℕ) := keep N p + (2 * v011 N p / 3 - debit N p)
def total (N : ℕ) := ∑ p ∈ V20.survivors N, bonus N p

theorem total_bound (hn : threshold ≤ N) :
    kept N + 2 * A76N15.balance N / 3 - 20 * H N / 10^107 ≤ total N := by
  have hd : ∑ p ∈ V20.survivors N, debit N p ≤ 20 * H N / 10^107 := by
    have hf : ((V20.survivors N).filter fun p ↦ p ∈ Exceptions.removed N) ⊆
        Exceptions.removed N := fun _ hp ↦ (mem_filter.mp hp).2
    have hh := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hf)).trans (Exceptions.removed_card hn)
    unfold debit
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    linarith only [hh]
  unfold total bonus kept
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,← A76N15.balance_eq hn]
  linarith only [hd]

theorem total_lower (hn : threshold ≤ N) (he : Even N) :
    0.0000016649366666666666 * H N < total N := by
  linarith only [total_bound hn,A98N06.kept_lower hn he,A98N20.balance_lower hn he,
    P13.hpos (above hn)]

theorem multi_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    enlarged N p + (if p ∈ wing N Y then (1:ℝ) else 0) + bonus N p ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by


  by_cases hv : 0 < 2 * v011 N p / 3 - debit N p
  · have hv' : 0 < v011 N p := by
      have h : 0 ≤ debit N p := by unfold debit; split <;> norm_num
      linarith only [hv,h]
    obtain ⟨⟨hs,ha,ht⟩,h28⟩ := Article169.A76N15.value_pos hn hp hv'
    have hc : p ∉ Exceptions.removed N := by
      intro h
      rw [debit,ite_eq_left h] at hv
      linarith only [hv,h28]
    have h1 : 1 ≤ (start N p).card := hs.ge.trans
      (card_le_card (filter_subset_filter _ (low_sub hn)))
    have hb : sideCount N p ≤ more N p := by
      have h : sideCount N p ≤ countAt N p 1 := card_le_card (filter_subset_filter _ (side_sub hn))
      exact h.trans (single_le_sum (f:=fun i ↦ countAt N p (i+1)) (fun _ _ ↦ Nat.zero_le _)
        (show 0 ∈ range 11 by decide))

    have h8 := Full96.budget hp
    rw [Article169.A96N06.split_band] at h8
    have ho := Article169.A96N06.occupancy hn hp
    rw [Article169.A96N06.split_band] at ho
    have hw : p ∉ wing N Y := by
      intro hh
      have : marksAt N p Y = 1 := (mem_filter.mp hh).2
      omega
    have hx : (start N p).card + more N p + countAt N p 12 ≤ Anchor90.excess N p + 2 := by
      unfold Anchor90.excess
      omega
    have he := Nat.cast_le (α:=ℝ) |>.mpr hx
    push_cast at he

    unfold bonus keep Article169.A76N15.value
    rw [Article169.A76N15.local_eq hn,hs,debit,ite_eq_right hc]
    have ht0 : (start N p).card = 1 ∨ (start N p).card = 2 := by omega
    by_cases h7 : 7 ≤ sideCount N p
    · obtain ⟨hs7,hm⟩ := seven hn hp hc h1 h7
      have hE : (7:ℝ) ≤ Anchor90.excess N p := by
        exact_mod_cast (show 7 ≤ Anchor90.excess N p by unfold Anchor90.excess; omega)
      have hM : (more N p:ℝ) + countAt N p 12 ≤ 8 := by
        exact_mod_cast (show more N p + countAt N p 12 ≤ 8 by omega)
      have hB : (7:ℝ) ≤ more N p := by exact_mod_cast h7.trans hb
      rw [hs7,show Nat.choose 7 2 = 21 by decide]
      rcases ht0 with h|h <;>
        norm_num [enlarged,pairAt,hit,h,hw,show p ∉ tailT N from fun h ↦ hw (mem_filter.mp h).1,
          Nat.choose] at he ⊢ <;>
        linarith only [he,hE,hM,hB,Nat.cast_nonneg (α:=ℝ) (countAt N p 12)]
    have hs6 : (sideCount N p).choose 2 + 3 ≤ 3 * more N p := by
      have htab : ∀ n ∈ Icc 2 6, n.choose 2 + 3 ≤ 3*n := by decide +kernel
      exact (htab _ (mem_Icc.mpr ⟨ht,by omega⟩)).trans (Nat.mul_le_mul_left _ hb)
    have hr := Nat.cast_le (α:=ℝ) |>.mpr hs6
    push_cast at hr
    rcases ht0 with h|h <;>
      simp [enlarged,pairAt,hit,h,hw,show p ∉ tailT N from fun h ↦ hw (mem_filter.mp h).1,
        Nat.choose] at he ⊢ <;>
      linarith only [hr,he,Nat.cast_nonneg (α:=ℝ) (countAt N p 12)]
  have hk : keep N p ≤ Mix97.pay N p := by
    unfold keep Mix97.pay
    split_ifs <;> simp
  have hl : bonus N p ≤ Mix97.pay N p := by unfold bonus; linarith
  exact (add_le_add le_rfl hl).trans (Score97.multi_row hn hp)

theorem combined (hn : threshold ≤ N) :
    (A90N08.pairs N + BQ16.cross N 0 11 + 1 * BQ16.cross N 0 12) +
      ((wing N Y).card:ℝ) + total N ≤ J12a.bandCount N 0 + 3 * saved N Y +
      7 * Quartic70.fourth N + ((tailT N).card:ℝ) + crowded N := by
  have h := sum_le_sum fun p hp ↦ multi_row hn hp
  unfold Anchor90.excess at h
  unfold saved total crowded
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',BM13.count] at h
  have heq : ∑ p ∈ V20.survivors N, pairAt N p = A90N08.pairs N + BQ16.cross N 0 11 := by
    rw [A90N08.pair_eq,BQ16.cross,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold pairAt more
    rw [sum_range_succ,Nat.cast_add,mul_add,← add_assoc]
    rfl
  have heq' : ∑ p ∈ V20.survivors N, enlarged N p =
      A90N08.pairs N + BQ16.cross N 0 11 + 1 * BQ16.cross N 0 12 := by
    rw [← heq]
    unfold enlarged
    simp only [sum_add_distrib,← mul_sum]
    rfl
  rw [heq'] at h
  exact h
#print axioms combined

open A92N18 (scored)
open Reverse92 (score)
open Best93 (anchorCredit reserve credit)
open B90N16 (spare)
open B90N07 (cleanTwo)
open A95N16 (earned)
open A95N17 (higher unusedPrice)
open A94N09 (scale scale_ge)

open B95N09 (extra recovered)


def raised (N : ℕ) := (total N - cross N / 6) / 6
def increment (N : ℕ) := BQ16.cross N 0 12 / 6 + raised N +
  (0.000001419254165516881536 * scale N + refund11 N) / 6

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76657999646470980 * H N + reserve N - liftSum N / 36 + earned N + extra N + increment N) +
      2 * H N / 10^107 < score N := by
  unfold increment raised score Best93.reserve Best92.reserve extra recovered A95N17.extra A95N20.gain
  have h := A97N20.anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh : 0 ≤ higher N := by unfold higher; positivity
  linarith only [h,combined hn,A96N20.switch_total hn he,
    hp,div_nonneg hp.le hl,hh]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76657999646470980 * H N + credit N - liftSum N / 36 + earned N + extra N + increment N < (D12 N:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,hs,A92N11.chen_cut hn Y,Clip90.split N Y]

open Score97 (credit_floor)
open A92N08 (bill)
def savedCredit (N : ℕ) := Full96.savedCredit N + (bill N - crowded N) / 6 +
  raised N + refund11 N / 6 - 0.00002613555581514304998 * H N

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ savedCredit N := by
  rw [savedCredit,raised,Full96.savedCredit,A96N15.remainder_eq]
  have hp := P13.hpos (above hn)
  have h11 : 0 ≤ refund11 N := A97N20.outside_nn _ _ _
  linarith only [A97N15.loss hn he,total_lower hn he,A95N17.extra_nn hn he,
    A95N20.gain_nn hn he,div_nonneg hp.le (log_natCast_nonneg N),A78N17.plus_nonneg N,hp,h11]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.7668581761319142590469 * H N + savedCredit N < (D12 N:ℝ) := by
  have h := signed hn he
  unfold increment at h
  unfold savedCredit Full96.savedCredit A96N15.remainder
  linarith only [h,credit_floor hn he,A97N16.earned_floor hn he,
    A97N06.cross_lower hn he,scale_ge hn,P13.hpos (above hn)]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.7668581761319142590469 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (saved_nn hn he)) (chen hn he)

#print axioms total_bound
#print axioms chen
#print axioms saved_nn

#print axioms total_lower
#print axioms d12
end Article169.A99N06
