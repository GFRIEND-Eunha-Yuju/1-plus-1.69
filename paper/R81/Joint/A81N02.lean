import Close80
import A80N02
import A80N07

/-! Rank four after a partial draw on the unused marks of the triple
sieve. The draw is restricted to genuine rank-four rows. None of the
positive triple weights, their angular gains, or the side tariffs are
used for this draw. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A81N02
open Finset Real Sift Base57 BQ16 Charge55
open V04 (size)
open A78N01 (broad start)
open A79N02 (four other)
open A79N07 (triples)
open A80N07 (mark)
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A79N02.remaining_size Article169.A79N02.survivor
  Article169.A79N02.included Article169.A79N02.free_broad from A79N02
open private Article169.A80N07.tag Article169.A80N07.tag_nn from A80N07
local notation "partMark" => Article169.A80N07.tag
variable {N p q : ℕ}

private theorem sides (hn : threshold ≤ N) (hp : p ∈ four N) :
    Base60.b N p = countAt N p 1 + countAt N p 2 :=
  Article169.BQ16.side_eq (Article169.A79N02.survivor hn (mem_filter.mp hp).1)

private theorem weight_cap (hn : threshold ≤ N) (hp : p ∈ four N) :
    Balance78.weight N p + Balance78.fee N p ≤ 0.178 := by
  have h : 0 ≤ ∑ q ∈ other N p, Base57.pay N q :=
    sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  linarith only [h,(A79N02.four_split hn hp).2.2.2.2]

/-- At most one factor can lose a positive ticket at the rough-pool
boundary. That loss is at most 0.601/3 - 0.2945 + 0.577·0.185. -/
private theorem mark_core (hn : threshold ≤ N) (hp : p ∈ four N)
    {l : ℝ} (hl : 0 ≤ l)
    (hgap : 0.012579 ≤ l ∨ 0.0685 ≤ Balance78.weight N p + Balance78.fee N p) :
    Balance78.weight N p + Balance78.fee N p +
      0.423*(0.105 * countAt N p 1 + 0.1195 * countAt N p 2) +
      (0.601/3) * (4-(Base60.b N p:ℝ)) < mark N p + 0.601 + l := by
  have point (q : ℕ) (hq : q ∈ other N p) :
      0.601/3 - 0.423*size N q ≤ Base57.pay N q + partMark N p q +
        (if size N q ≤ 0.2055 then l else 0) := by
    have ht : 0 ≤ if size N q ≤ 0.2055 then l else 0 := by split; exact hl; exact le_rfl
    by_cases h : start N p ≤ size N q
    · rw [Article169.A80N07.tag,ite_eq_left h]
      have hh : (0.178+0.423)/3 - 0.423*size N q - Base57.pay N q ≤
          B76N01.ticket 0.423 (size N q) := le_max_right _ _
      linarith only [ht,hh]
    have htop : start N p ≤ 0.185 := by unfold start; split <;> norm_num [A77N01.lo]
    rw [ite_eq_left (by linarith only [h,htop])]
    rcases hgap with hg|hg
    · have hc : 0.2945 - size N q ≤ Base57.pay N q := le_max_right _ _
      linarith only [hc,h,htop,hg,Article169.A80N07.tag_nn N p q]
    have hs := A79N02.cut hn hp (singleton_subset_iff.mpr hq)
    rw [card_singleton,Nat.cast_one,sum_singleton] at hs
    linarith only [hs,h,htop,hg]
  have h0 := sum_le_sum point
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_add_distrib] at h0
  have h1 : (∑ q ∈ other N p, if size N q ≤ 0.2055 then l else 0) ≤ l := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hh : (((other N p).filter fun q => size N q ≤ 0.2055).card:ℝ) ≤ 1 := by
      exact_mod_cast A79N02.no_two_low hn hp
    exact (mul_le_mul_of_nonneg_right hh hl).trans_eq (one_mul _)
  have hm : (∑ q ∈ other N p, partMark N p q) ≤ mark N p :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=(N-p).primeFactors) (t:=A79N02.marked N p))
      (fun _ _ _ => Article169.A80N07.tag_nn _ _ _)
  have hc : ((other N p).card:ℝ) + Base60.b N p = 4 := by
    exact_mod_cast (A79N02.four_split hn hp).2.1
  have hf := (mem_filter.mp (mem_filter.mp hp).1).1
  linarith only [hc,h0,h1,hm,Article169.A79N02.remaining_size hn hf,
    (A79N02.four_split hn hp).2.2.2.2]

theorem one_surplus (hn : threshold ≤ N) (hp : p ∈ four N) (hb : Base60.b N p = 1) :
    Balance78.weight N p + 0.031836 + 0.0061335 * countAt N p 2 < mark N p := by
  have he := sides hn hp
  have ha : (countAt N p 1:ℝ) + countAt N p 2 = 1 := by exact_mod_cast he.symm.trans hb
  have hg := mark_core hn hp (by norm_num : (0:ℝ) ≤ 0.012579) (Or.inl le_rfl)
  rw [hb,Nat.cast_one] at hg
  have hfee : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
  linarith only [ha,hg,hfee]

theorem one_cut (hn : threshold ≤ N) (hp : p ∈ four N) (hb : Base60.b N p = 1) :
    Balance78.weight N p - 0.48 * mark N p + 0.00294408 * countAt N p 2 < 0.0712408 := by
  have he := sides hn hp
  have ha : (countAt N p 1:ℝ) + countAt N p 2 = 1 := by exact_mod_cast he.symm.trans hb
  by_cases h : 0.0685 ≤ Balance78.weight N p + Balance78.fee N p
  · have hg := mark_core hn hp le_rfl (Or.inr h)
    rw [hb,Nat.cast_one] at hg
    have hfee : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
    linarith only [ha,hg,hfee,weight_cap hn hp]
  have hfee : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
  linarith only [one_surplus hn hp hb,h,hfee]

/-- At two sides the fee decreases by 0.0145 when a 1 becomes a 2.
The corresponding mark increases by 0.0061335. -/
theorem two_cut (hn : threshold ≤ N) (hp : p ∈ four N) (hb : Base60.b N p = 2) :
    Balance78.weight N p - 0.48 * mark N p <
      0.0615816 + 0.01155592 * countAt N p 2 := by
  have he := sides hn hp
  have ha : (countAt N p 1:ℝ) + countAt N p 2 = 2 := by exact_mod_cast he.symm.trans hb
  have hfee : Balance78.fee N p = 0.0845 - 0.0145 * countAt N p 2 := by
    have ht : countAt N p 2 ≤ 2 := by omega
    rw [Balance78.fee,Balance78.units,show countAt N p 1 = 2 - countAt N p 2 by omega]
    interval_cases hy : countAt N p 2 <;> norm_num [Nat.choose]
  by_cases h : 0.0685 ≤ Balance78.weight N p + Balance78.fee N p
  · have hg := mark_core hn hp le_rfl (Or.inr h)
    rw [hb,Nat.cast_ofNat] at hg
    linarith only [ha,hg,hfee,weight_cap hn hp]
  have ht : (countAt N p 2:ℝ) ≤ 2 := by exact_mod_cast (show countAt N p 2 ≤ 2 by omega)
  linarith only [h,hfee,ht,A80N07.mark_nn N p]

/-- Inclusion-exclusion for the actual *net* prices. The 11 and 22
entries use their full rebates. The mixed entry leaves 0.0145 as slack. -/
def price (N p : ℕ) : ℝ :=
  let z := countAt N p 0
  let x := countAt N p 1
  let y := countAt N p 2
  let b := Base60.b N p
  ((7124080*x + 6829672*y : ℝ) * (1 - (z:ℝ) + z.choose 2) -
    (5190000*b.choose 2 + 2900000*x.choose 2:ℝ)*(1 - (z:ℝ)) +
    5010920 * (x.choose 3:ℝ) + 2522322 * ((y:ℝ)*x.choose 2) +
    1807856 * ((x:ℝ)*y.choose 2) + 1849901 * (y.choose 3:ℝ))/100000000

private theorem certificate : ∀ x ∈ range 12, ∀ y ∈ range 12,
    5190000*(x+y).choose 2 + 2900000*x.choose 2 ≤
    7124080*x + 6829672*y + 5010920*x.choose 3 + 2522322*(y*x.choose 2) +
      1807856*(x*y.choose 2) + 1849901*y.choose 3 := by decide +kernel

theorem price_nn (hp : p ∈ V20.survivors N) : 0 ≤ price N p := by
  have h := Clip76.cap hp
  have hb := Article169.BQ16.side_eq hp
  by_cases hz : countAt N p 0 = 0
  · have hc := certificate (countAt N p 1) (mem_range.mpr (by omega))
      (countAt N p 2) (mem_range.mpr (by omega))
    have hd := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast at hd
    simp only [price,hz,hb,Nat.choose,Nat.cast_zero]
    linarith only [hd]
  have hl : ∀ x ∈ range 12, x ≤ 1 + x.choose 2 := by decide +kernel
  have ht := (Nat.cast_le (α:=ℝ)).mpr (hl (countAt N p 0) (mem_range.mpr (by omega)))
  push_cast at ht
  have hz' : (1:ℝ) ≤ countAt N p 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  unfold price
  dsimp only
  refine div_nonneg ?_ (by norm_num)
  repeat' first | apply add_nonneg _ (by positivity) | apply sub_nonneg.mpr
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hz'))
    (mul_nonneg (by positivity) (by linarith only [ht]))

theorem paid (hn : threshold ≤ N) (hp : p ∈ four N) :
    Balance78.weight N p - 0.48 * mark N p < price N p := by
  have hz := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have he := sides hn hp
  obtain ⟨_,_,hl,hu,_⟩ := A79N02.four_split hn hp
  rcases (show Base60.b N p = 1 ∨ Base60.b N p = 2 by omega) with h|h
  · have hc := one_cut hn hp h
    rcases (show (countAt N p 1 = 1 ∧ countAt N p 2 = 0) ∨
        (countAt N p 1 = 0 ∧ countAt N p 2 = 1) by omega) with ⟨x,y⟩|⟨x,y⟩ <;>
      norm_num [price,hz,x,y,h,Nat.choose] at hc ⊢ <;> linarith only [hc]
  have hc := two_cut hn hp h
  rcases (show (countAt N p 1 = 2 ∧ countAt N p 2 = 0) ∨
      (countAt N p 1 = 1 ∧ countAt N p 2 = 1) ∨ (countAt N p 1 = 0 ∧ countAt N p 2 = 2)
        by omega) with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;>
    norm_num [price,hz,x,y,h,Nat.choose] at hc ⊢ <;> linarith only [hc]

open private Article169.A76N18.counts from A76N18

theorem moments (N : ℕ) :
    (∑ p ∈ V20.survivors N, price N p) =
    (7124080*(J12a.bandCount N 1 - cross N 0 1 + Fine66.tri N 1 0) +
      6829672*(J12a.bandCount N 2 - cross N 0 2 + Fine66.tri N 2 0) -
      5190000*(Base60.sidePairs N - BQ14.sideTriples N) -
      2900000*(BQ16.diag N 1 - Fine66.tri N 0 1) +
      5010920*Fine66.cube N 1 + 2522322*Fine66.tri N 2 1 +
      1807856*Fine66.tri N 1 2 + 1849901*Fine66.cube N 2)/100000000 := by
  rw [Article169.A76N18.counts,Article169.A76N18.counts]
  simp only [cross,Fine66.tri,Fine66.cube,BQ16.diag,Base60.sidePairs,BQ14.sideTriples,
    mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun p _ => ?_
  have h : Base60.a N p = countAt N p 0 := rfl
  rw [h]
  unfold price
  ring

/- Adapt the R80 A80N07 moment accounting to these different prices.
The mixed errors at digit 6 are shared by the two pair discounts. -/
open private Article169.Next75A17.fee Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.pair01 Article169.Next75A17.pair02 Article169.Next75A17.tag
  Article169.Next75A17.pair11 Article169.Next75A17.pair12 Article169.Next75A17.pair22
  Article169.Next75A17.digit from Next75A17
open private Article169.A77N04.coreFee Article169.A77N04.tail_nn from A77N04
open private Article169.R70A16.loss Article169.R70A16.code Article169.R70A16.side_explicit_local
  Article169.R70A16.tri01_local Article169.R70A16.tri10_local Article169.R70A16.tri20_local
  Article169.R70A16.cube1_local Article169.R70A16.tri21_local Article169.R70A16.tri12_local from R70A16
open private Article169.A78N13.code_nn Article169.A78N13.cube2_local from A78N13
local notation "pairE" => Article169.Next75A17.fee
local notation "triE" => Article169.R70A16.loss
local notation "coreE" => Article169.A77N04.coreFee
local notation "basis" => Article169.Next75A17.base


open private Article169.A80N07.oneE Article169.A80N07.singletons Article169.A80N07.pairs Article169.A80N07.basis_lower from A80N07

private theorem linear_upper (hn : threshold ≤ N) (he : Even N) :
    0.0712408 * J12a.bandCount N 1 + 0.06829672 * J12a.bandCount N 2 ≤
      0.225177831055 * H N + 0.0712408 * A78N17.singleCost N := by
  have hd : Disjoint (J12a.band N 1) (J12a.band N 2) := by
    refine disjoint_left.mpr fun q h₁ h₂ => ?_
    exact (by decide : (1 : ℕ) ≠ 2) ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have h : Article169.A80N07.oneE N 1 + Article169.A80N07.oneE N 2 ≤ A78N17.singleCost N := by
    rw [Article169.A80N07.oneE,Article169.A80N07.oneE,← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
      (fun _ _ _ => abs_nonneg _)
  have hn' : 0 ≤ Article169.A80N07.oneE N 2 := sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ 0.0712408 * BE15.budget 1 + 0.06829672 * BE15.budget 2 ∧
      12.902353 * (0.0712408 * BE15.budget 1 + 0.06829672 * BE15.budget 2) ≤ 0.225177831055 :=
    by decide +kernel
  have hv := (Rat.cast_le (K:=ℝ)).mpr hc.1
  have hu := (Rat.cast_le (K:=ℝ)).mpr hc.2
  push_cast at hv hu
  linarith only [h,hn',Article169.A80N07.singletons hn he (by decide : 1 < 16),Article169.A80N07.singletons hn he (by decide : 2 < 16),
    mul_le_mul_of_nonneg_right (Integrated56.product hn he) hv,
    mul_le_mul_of_nonneg_right hu (P13.hpos (above hn)).le]

private theorem cubics (N : ℕ) :
    0.0712408 * triE N (fun k => k = 9) + 0.06829672 * triE N (fun k => k = 8) +
    0.0519 * triE N (fun k => 4 ≤ k ∧ k ≤ 6) + 0.029 * triE N (fun k => k = 6) +
    0.0501092 * triE N (fun k => k = 3) + 0.02522322 * triE N (fun k => k = 2) +
    0.01807856 * triE N (fun k => k = 1) + 0.01849901 * triE N (fun k => k = 0) ≤
      0.0809 * Next75A17.tripleErr N := by
  simp only [Article169.R70A16.loss,Next75A17.tripleErr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h : 0 ≤ BG17.err N t := abs_nonneg _
  generalize Article169.R70A16.code N t = k
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [h]
  simp only [ite_eq_right (show k ≠ 9 by omega),ite_eq_right (show k ≠ 8 by omega),
    ite_eq_right (show ¬ (4 ≤ k ∧ k ≤ 6) by omega),ite_eq_right (show k ≠ 6 by omega),
    ite_eq_right (show k ≠ 3 by omega),ite_eq_right (show k ≠ 2 by omega),
    ite_eq_right (show k ≠ 1 by omega),ite_eq_right (show k ≠ 0 by omega)]
  linarith only [h]

private theorem shared (hn : threshold ≤ N) (he : Even N) :
    0.0712408 * A78N17.singleCost N + 0.0712408 * pairE N 1 + 0.068296720 * pairE N 4 +
    0.08090 * pairE N 2 + 0.0519 * pairE N 5 + 0.0519 * pairE N 8 +
    0.08090 * Next75A17.tripleErr N ≤ 0.080900000000001 * totalErr N := by
  have hf (k : ℕ) : 0 ≤ pairE N k := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ A78N17.singleCost N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [Article169.A80N07.pairs N,hf 1,hf 4,hf 5,hf 8,hs,A78N17.joint hn he,
    Article169.A77N04.tail_nn N,R70A12.marked_le N,Band55.total_nonneg N]


theorem price_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, price N p) + 0.056900064033 * (H N / log N) ≤
      0.184766733062 * H N + 0.080900000000001 * totalErr N := by
  have hp := (P13.hpos (above hn)).le
  rw [moments,BQ16.sidePairs_eq]
  linarith only [hp,div_nonneg hp (Real.log_natCast_nonneg N),Article169.A80N07.basis_lower hn he,
    linear_upper hn he,shared hn he,cubics N,
    Article169.Next75A17.pair01 hn he,Article169.Next75A17.pair02 hn he,
    Article169.Next75A17.pair11 hn he,Article169.Next75A17.pair12 hn he,Article169.Next75A17.pair22 hn he,
    Article169.R70A16.tri10_local hn he,Article169.R70A16.tri20_local hn he,
    Article169.R70A16.side_explicit_local hn he,Article169.R70A16.tri01_local hn he,
    Article169.R70A16.cube1_local hn he,Article169.R70A16.tri21_local hn he,
    Article169.R70A16.tri12_local hn he,Article169.A78N13.cube2_local hn he]

open A80N07 (tariff poly coeff)
open private Article169.A79N07.extra_nn from A79N07

private theorem inSieve (hn : threshold ≤ N) : four N ⊆ V20.survivors N :=
  (filter_subset _ _).trans (Article169.A79N02.survivor hn)

private theorem inPool (hn : threshold ≤ N) : four N ⊆ broad N :=
  (filter_subset _ _).trans (Article169.A79N02.included hn)

private theorem not_three (hp : p ∈ four N) : p ∉ triples N := by
  intro h
  have h4 := (mem_filter.mp hp).2
  have h3 := (mem_filter.mp h).2
  omega

def marks (N : ℕ) := ∑ p ∈ four N, mark N p
def sidesPaid (N : ℕ) := ∑ p ∈ four N, poly false N p
def unused (N : ℕ) :=
  (∑ p ∈ V20.survivors N \ four N, price N p) +
    ∑ p ∈ four N, (price N p - (Balance78.weight N p - 0.48 * mark N p))

theorem unused_nn (hn : threshold ≤ N) : 0 ≤ unused N :=
  add_nonneg (sum_nonneg fun _ hp => price_nn (mem_sdiff.mp hp).1)
    (sum_nonneg fun _ hp => sub_nonneg.mpr (paid hn hp).le)

/-- Only 48 percent of the otherwise unused marks at four is drawn here.
In particular this branch draws nothing from the side polynomial. -/
theorem four_net (hn : threshold ≤ N) (he : Even N) :
    A79N07.outside N - 0.48 * marks N + unused N + 0.056900064033 * (H N / log N) ≤
      0.184766733062 * H N + 0.080900000000001 * totalErr N := by
  rw [A80N02.outside_eq hn,marks,unused,sum_sdiff_eq_sub (inSieve hn),
    sum_sub_distrib,sum_sub_distrib,← mul_sum]
  linarith only [price_upper hn he]

/-- The unchanged surplus on the actual triples plus all the unused
rates off both supports. The gap payment on four is not drawn. -/
def retained (N : ℕ) :=
  (∑ p ∈ (broad N \ triples N) \ four N, mark N p) +
  (∑ p ∈ (V20.survivors N \ triples N) \ four N, tariff false N p) +
  (∑ p ∈ four N, 0.423 * Gap78.extra N p) +
  ∑ p ∈ triples N, (mark N p + tariff false N p - Balance78.weight N p)

theorem retained_floor (hn : threshold ≤ N) :
    (∑ p ∈ triples N, A80N07.gain N p) + 0.423 * (∑ p ∈ four N, Gap78.extra N p) ≤
      retained N := by
  have h1 : 0 ≤ ∑ p ∈ (broad N \ triples N) \ four N, mark N p :=
    sum_nonneg fun _ _ => A80N07.mark_nn _ _
  have h2 : 0 ≤ ∑ p ∈ (V20.survivors N \ triples N) \ four N, tariff false N p :=
    sum_nonneg fun _ h => A80N07.tariff_nn hn false (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have h3 : (∑ p ∈ triples N, A80N07.gain N p) ≤
      ∑ p ∈ triples N, (mark N p + tariff false N p - Balance78.weight N p) :=
    sum_le_sum fun _ hp => le_sub_iff_add_le'.mpr
      (A80N07.pay_row hn false (mem_filter.mp (mem_filter.mp hp).1).1)
  rw [retained,← mul_sum]
  linarith only [h1,h2,h3]

theorem credit_exact (hn : threshold ≤ N) :
    A80N07.credit N = retained N + marks N + sidesPaid N := by
  have hm : four N ⊆ broad N \ triples N :=
    fun _ hp => mem_sdiff.mpr ⟨inPool hn hp,not_three hp⟩
  have hv : four N ⊆ V20.survivors N \ triples N :=
    fun _ hp => mem_sdiff.mpr ⟨inSieve hn hp,not_three hp⟩
  rw [A80N07.credit,A80N07.refund,retained,sum_sdiff_eq_sub hm,sum_sdiff_eq_sub hv]
  simp only [marks,sidesPaid,tariff,sum_add_distrib,Bool.false_eq_true,ite_false]
  ring

/-- Additional side draw leaves only the genuine two-side terms. -/
def twins (N p : ℕ) : ℝ :=
  0.0167016 * ((countAt N p 1).choose 2:ℝ) +
  0.02129752 * ((countAt N p 1:ℝ) * countAt N p 2) +
  0.02589344 * ((countAt N p 2).choose 2:ℝ)

theorem twins_paid (hn : threshold ≤ N) (hp : p ∈ four N) :
    Balance78.weight N p - 0.48 * (mark N p + poly false N p) < twins N p ∧
    Balance78.weight N p - 0.48 * mark N p < 0.69138 * poly false N p := by
  have hz := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have he := sides hn hp
  obtain ⟨_,_,hl,hu,_⟩ := A79N02.four_split hn hp
  rcases (show Base60.b N p = 1 ∨ Base60.b N p = 2 by omega) with h|h
  · have hc := one_cut hn hp h
    rcases (show (countAt N p 1 = 1 ∧ countAt N p 2 = 0) ∨
        (countAt N p 1 = 0 ∧ countAt N p 2 = 1) by omega) with ⟨x,y⟩|⟨x,y⟩ <;>
      norm_num [twins,poly,coeff,hz,x,y,h,Nat.choose] at hc ⊢ <;>
      constructor <;> linarith only [hc]
  have hc := two_cut hn hp h
  rcases (show (countAt N p 1 = 2 ∧ countAt N p 2 = 0) ∨
      (countAt N p 1 = 1 ∧ countAt N p 2 = 1) ∨ (countAt N p 1 = 0 ∧ countAt N p 2 = 2)
        by omega) with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;>
    norm_num [twins,poly,coeff,hz,x,y,h,Nat.choose] at hc ⊢ <;>
    constructor <;> linarith only [hc]

theorem twins_upper (hn : threshold ≤ N) (he : Even N) :
    A79N07.outside N - 0.48 * (marks N + sidesPaid N) ≤
      0.009986477216129 * H N + 0.025893440000001 * R70A12.markedErr N := by
  have ht : (∑ p ∈ four N, (Balance78.weight N p - 0.48 * (mark N p + poly false N p))) ≤
      ∑ p ∈ V20.survivors N, twins N p :=
    le_trans (sum_le_sum fun _ h => (twins_paid hn h).1.le)
      (sum_le_sum_of_subset_of_nonneg (inSieve hn) fun _ _ _ => by unfold twins; positivity)
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib] at ht
  have eq : (∑ p ∈ V20.survivors N, twins N p) =
      0.0167016 * BQ16.diag N 1 + 0.02129752 * cross N 1 2 + 0.02589344 * BQ16.diag N 2 := by
    simp only [twins,sum_add_distrib,← mul_sum,BQ16.diag,cross]
  obtain ⟨a,b,c,ha,hb,hc,h,h11,h12,h22⟩ := A78N13.pair_prices hn he
  rw [A80N02.outside_eq hn,marks,sidesPaid]
  linarith only [ht,eq,ha,hb,hc,h,h11,h12,h22,P13.hpos (above hn)]

theorem cancel (hn : threshold ≤ N) :
    A79N07.outside N ≤ 0.48 * marks N + 0.69138 * sidesPaid N := by
  have ht := sum_le_sum (s:=four N) fun _ hp => (twins_paid hn hp).2.le
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at ht
  rw [A80N02.outside_eq hn,marks,sidesPaid]
  linarith only [ht]

theorem unused_triples (hn : threshold ≤ N) :
    (∑ p ∈ triples N, price N p) ≤ unused N := by
  have hs : triples N ⊆ V20.survivors N \ four N :=
    fun _ hp => mem_sdiff.mpr ⟨Article169.A79N02.survivor hn (mem_filter.mp hp).1,
      fun h => not_three h hp⟩
  exact le_add_of_le_of_nonneg
    (sum_le_sum_of_subset_of_nonneg hs fun _ hp _ => price_nn (mem_sdiff.mp hp).1)
    (sum_nonneg fun _ hp => sub_nonneg.mpr (paid hn hp).le)

/-- Both accounts remain available. This is a minimum of alternative
payments, so no incidence or error allowance can be used twice. -/
def payment (N : ℕ) := min
  (0.184766733062 * H N + 0.080900000000001 * totalErr N -
    0.056900064033 * (H N / log N) - (∑ p ∈ triples N, price N p))
  (min (0.48 * sidesPaid N + 0.009986477216129 * H N +
    0.025893440000001 * R70A12.markedErr N) (0.69138 * sidesPaid N))

theorem charge_upper (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N ≤ A79N07.bill N + 0.48 * marks N + payment N := by
  rw [A79N07.split,payment,add_min,add_min]
  refine le_min ?_ (le_min ?_ ?_)
  · linarith only [four_net hn he,unused_triples hn]
  · linarith only [twins_upper hn he]
  linarith only [cancel hn]

/-- Use the triple upper bound while keeping the entire surplus of the
triple rows. The 52% and 30.862% are unused even with complete cancellation. -/
theorem folded (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N + retained N + 0.52 * marks N + 0.30862 * sidesPaid N +
      0.13907906 * (H N / log N) ≤ 1.296252275 * H N + 0.507863424 * totalErr N := by
  rw [A79N07.split]
  linarith only [A80N07.triple_upper hn he,credit_exact hn,cancel hn]

/- Stand-alone account. Rescale the new moment polynomial and correct
only the 11 diagonal. The two narrow rank-four panels from A80N02 now
pay the balance without charging mark or using any triple refund. -/
def direct (N p : ℕ) :=
  1.45282 * price N p + 0.00404 * ((countAt N p 1).choose 2:ℝ)

theorem direct_nn (hp : p ∈ V20.survivors N) : 0 ≤ direct N p :=
  add_nonneg (mul_nonneg (by norm_num) (price_nn hp)) (by positivity)

theorem direct_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, direct N p) + 0.082665551028 * (H N / log N) ≤
      0.268927011880 * H N + 0.121573138000002 * totalErr N := by
  obtain ⟨a,b,c,ha,hb,hc,h,h11,_,_⟩ := A78N13.pair_prices hn he
  simp only [direct,sum_add_distrib,← mul_sum]
  unfold BQ16.diag at h11
  have hp := (P13.hpos (above hn)).le
  linarith only [price_upper hn he,h,h11,hb,hc,hp,div_nonneg hp (Real.log_natCast_nonneg N),
    R70A12.marked_le N,Band55.total_nonneg N]

private theorem single_direct (hn : threshold ≤ N) (hr : p ∈ Balance78.rows N)
    (hb : Base60.b N p = 1) :
    0.1035 + 0.0029728 * countAt N p 2 ≤ direct N p + 0.00725 * countAt N p 2 := by
  have hz := (mem_filter.mp (mem_filter.mp hr).1).2
  have he := Article169.BQ16.side_eq (Article169.A79N02.survivor hn hr)
  rcases (show (countAt N p 1 = 1 ∧ countAt N p 2 = 0) ∨
        (countAt N p 1 = 0 ∧ countAt N p 2 = 1) by omega) with ⟨x,y⟩|⟨x,y⟩ <;>
    norm_num [direct,price,hz,hb,x,y,Nat.choose]

private theorem double_direct (hn : threshold ≤ N) (hr : p ∈ Balance78.rows N)
    (hb : Base60.b N p = 2) : Balance78.weight N p ≤ direct N p := by
  have hz := (mem_filter.mp (mem_filter.mp hr).1).2
  have he := Article169.BQ16.side_eq (Article169.A79N02.survivor hn hr)
  have hu := Exact78.cap hn (Article169.A79N02.survivor hn hr)
  rw [Exact78.zero hz] at hu
  rcases (show (countAt N p 1 = 2 ∧ countAt N p 2 = 0) ∨
      (countAt N p 1 = 1 ∧ countAt N p 2 = 1) ∨ (countAt N p 1 = 0 ∧ countAt N p 2 = 2)
        by omega) with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;>
    norm_num [direct,price,hz,hb,x,y,Balance78.weight,Balance78.fee,Balance78.units,Nat.choose] <;>
      linarith only [hu]

private theorem left_nn (N p : ℕ) : 0 ≤ A80N02.left N p :=
  mul_nonneg (by norm_num) (A80N02.slice_nn _ _ _ _ _)
private theorem right_nn (N p : ℕ) : 0 ≤ A80N02.right N p :=
  mul_nonneg (by norm_num) (A80N02.slice_nn _ _ _ _ _)

theorem gross_row (hn : threshold ≤ N) (hp : p ∈ four N) :
    Balance78.weight N p ≤ direct N p + A80N02.left N p + A80N02.right N p := by
  have hr := (mem_filter.mp hp).1
  obtain ⟨_,_,hl,hu,_⟩ := A79N02.four_split hn hp
  rcases (show Base60.b N p = 1 ∨ Base60.b N p = 2 by omega) with h|h
  · linarith only [single_direct hn hr h,A80N02.single hn hp h,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]
  linarith only [double_direct hn hr h,left_nn N p,right_nn N p]

def offset (N : ℕ) :=
  (∑ p ∈ V20.survivors N \ four N, direct N p) +
  (∑ p ∈ broad N \ four N, (A80N02.left N p + A80N02.right N p)) +
    ∑ p ∈ four N, (direct N p + A80N02.left N p + A80N02.right N p - Balance78.weight N p)

/-- An independent gross bound, before drawing any refunds on four. -/
theorem gross (hn : threshold ≤ N) (he : Even N) :
    A79N07.outside N + offset N + 0.082665551028 * (H N / log N) ≤
      0.364439481880 * H N + 0.175073192000002 * totalErr N := by
  rw [A80N02.outside_eq hn,offset,sum_sdiff_eq_sub (inSieve hn),sum_sdiff_eq_sub (inPool hn)]
  simp only [sum_sub_distrib,sum_add_distrib]
  linarith only [direct_upper hn he,A80N02.left_upper hn he,A80N02.right_upper hn he]

/-- Besides four the same payment covers every two-side triple and
at least 55.74 percent of every single-side triple. -/
def covered (N p : ℕ) : ℝ :=
  if Base60.b N p = 2 then Balance78.weight N p else
  if Base60.b N p = 1 then 0.5574 * Balance78.weight N p else 0

theorem offset_lower (hn : threshold ≤ N) :
    (∑ p ∈ triples N, covered N p) ≤ offset N := by
  have hs : triples N ⊆ V20.survivors N \ four N :=
    fun _ hp => mem_sdiff.mpr ⟨Article169.A79N02.survivor hn (mem_filter.mp hp).1,
      fun h => not_three h hp⟩
  refine le_trans (sum_le_sum (g:=fun p => direct N p) fun p hp => ?_) ?_
  · have hr := (mem_filter.mp hp).1
    unfold covered
    split
    · exact double_direct hn hr (by assumption)
    split
    · rename_i h
      have hv := Article169.A79N02.survivor hn hr
      have he := Article169.BQ16.side_eq hv
      have hu := Exact78.cap hn hv
      rw [Exact78.zero (mem_filter.mp (mem_filter.mp hr).1).2] at hu
      have ht : (countAt N p 2:ℝ) ≤ 1 := by exact_mod_cast (show countAt N p 2 ≤ 1 by omega)
      have hw : Balance78.weight N p ≤ Exact78.raw N p :=
        sub_le_self _ (by unfold Balance78.fee; positivity)
      linarith only [hw,hu,ht,single_direct hn hr h]
    exact direct_nn (Article169.A79N02.survivor hn hr)
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ h _ => direct_nn (mem_sdiff.mp h).1)) ?_
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => add_nonneg (left_nn _ _) (right_nn _ _)))
    (sum_nonneg fun _ hp => sub_nonneg.mpr (gross_row hn hp))

theorem offset_nn (hn : threshold ≤ N) : 0 ≤ offset N := by
  refine le_trans (sum_nonneg fun _ hp => ?_) (offset_lower hn)
  have h := (mem_filter.mp (mem_filter.mp hp).1).2
  unfold covered
  split_ifs <;> positivity

def tripleResidual (N : ℕ) :=
  ∑ p ∈ triples N, (Balance78.weight N p - covered N p)

theorem joint_gross (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N + 0.082665551028 * (H N / log N) ≤
      0.364439481880 * H N + 0.175073192000002 * totalErr N + tripleResidual N := by
  rw [A79N07.split,A79N07.bill,tripleResidual,sum_sub_distrib]
  linarith only [gross hn he,offset_lower hn]

/- An independent improvement of the signed account. For rank four
with one side we keep the previous angular gain and return the extra
0.1064695 (plus 0.012579 above the small-prime cutoff) separately. -/
def increment (N p : ℕ) : ℝ :=
  if Base60.b N p = 1 then
    0.1064695 + (if 0.0685 ≤ Exact78.raw N p then 0.012579 else 0) +
      0.423 * Gap78.extra N p
  else 0

theorem increment_nn (hn : threshold ≤ N) (p : ℕ) : 0 ≤ increment N p := by
  unfold increment
  split_ifs <;> linarith only [Article169.A79N07.extra_nn hn p]

def oldGain (N p : ℕ) := A80N07.gain N p + A80N07.multi N p

theorem signed_four (hn : threshold ≤ N) (hp : p ∈ four N) :
    oldGain N p + increment N p ≤ mark N p + tariff true N p - Exact78.raw N p := by
  have hf := (mem_filter.mp (mem_filter.mp hp).1).1
  by_cases hb : Base60.b N p = 1
  · have hz := (mem_filter.mp hf).2
    have he := sides hn hp
    have ht : 0.149785 - 0.006345 * countAt N p 2 ≤ poly true N p := by
      rcases (show (countAt N p 1 = 1 ∧ countAt N p 2 = 0) ∨
          (countAt N p 1 = 0 ∧ countAt N p 2 = 1) by omega) with ⟨x,y⟩|⟨x,y⟩ <;>
        norm_num [poly,coeff,hz,hb,x,y,Nat.choose]
    have hy : (countAt N p 2:ℝ) ≤ 1 := by exact_mod_cast (show countAt N p 2 ≤ 1 by omega)
    have ha : (countAt N p 1:ℝ) + countAt N p 2 = 1 := by exact_mod_cast he.symm.trans hb
    have hg : oldGain N p ≤ 0.07494 := by
      simp only [oldGain,A80N07.gain,A80N07.multi,hb]
      norm_num
    rw [increment,ite_eq_left hb,tariff]
    have hw : Balance78.weight N p + Balance78.fee N p = Exact78.raw N p := sub_add_cancel _ _
    split
    · rename_i h
      have hm := mark_core hn hp le_rfl (Or.inr (hw.symm ▸ h))
      rw [hb,Nat.cast_one] at hm
      linarith only [hw,ht,hy,ha,hg,hm]
    have hm := mark_core hn hp (by norm_num : (0:ℝ) ≤ 0.012579) (Or.inl le_rfl)
    rw [hb,Nat.cast_one] at hm
    linarith only [hw,ht,hy,ha,hg,hm]
  rw [increment,ite_eq_right hb,add_zero]
  exact A80N07.multi_row hn hf

def signedReturn (N : ℕ) :=
  (∑ p ∈ Unified77.free N, oldGain N p) + (∑ p ∈ four N, increment N p) +
    0.0115 * Fine66.cube N 2 + A80N07.relief N

theorem signed_floor (hn : threshold ≤ N) : signedReturn N ≤ A80N07.netCredit N := by
  have hsub : four N ⊆ Unified77.free N := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hs : (∑ p ∈ Unified77.free N, oldGain N p) + (∑ p ∈ four N, increment N p) ≤
      ∑ p ∈ Unified77.free N, (mark N p + tariff true N p - Exact78.raw N p) := by
    have h := sum_le_sum (s:=Unified77.free N)
      (f:=fun p => oldGain N p + if p ∈ four N then increment N p else 0)
      (g:=fun p => mark N p + tariff true N p - Exact78.raw N p) (by
        intro p hp
        split
        · exact signed_four hn (by assumption)
        rw [add_zero]
        exact A80N07.multi_row hn hp)
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub] at h
    exact h
  unfold signedReturn A80N07.netCredit A80N07.refund
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine le_add_of_nonneg_of_le (add_nonneg (sum_nonneg fun _ _ => A80N07.mark_nn _ _)
    (sum_nonneg fun _ h => A80N07.tariff_nn hn true (mem_sdiff.mp h).1)) ?_
  exact hs

/- A complementary settlement with no mark draw at all. The two
narrow panels are charged at their full rates. -/
def supplement (N p : ℕ) :=
  0.021302 * ((countAt N p 1).choose 2:ℝ) +
  0.017284 * ((countAt N p 1:ℝ) * countAt N p 2) +
  0.026130 * ((countAt N p 2).choose 2:ℝ)

theorem side_row (hn : threshold ≤ N) (hp : p ∈ four N) :
    Balance78.weight N p - 0.48 * poly false N p ≤
      0.443611 * price N p + supplement N p + A80N02.left N p + A80N02.right N p := by
  have hz := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have he := sides hn hp
  obtain ⟨_,_,hl,hu,_⟩ := A79N02.four_split hn hp
  rcases (show Base60.b N p = 1 ∨ Base60.b N p = 2 by omega) with h|h
  · have hc := A80N02.single hn hp h
    rcases (show (countAt N p 1 = 1 ∧ countAt N p 2 = 0) ∨
        (countAt N p 1 = 0 ∧ countAt N p 2 = 1) by omega) with ⟨x,y⟩|⟨x,y⟩ <;>
      norm_num [supplement,poly,coeff,price,hz,h,x,y,Nat.choose] at hc ⊢ <;> linarith only [hc]
  have hc := weight_cap hn hp
  rcases (show (countAt N p 1 = 2 ∧ countAt N p 2 = 0) ∨
      (countAt N p 1 = 1 ∧ countAt N p 2 = 1) ∨ (countAt N p 1 = 0 ∧ countAt N p 2 = 2)
        by omega) with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;>
    norm_num [supplement,poly,coeff,price,hz,h,x,y,Nat.choose,Balance78.fee,Balance78.units] at hc ⊢ <;>
      linarith only [hc,left_nn N p,right_nn N p]

theorem side_net (hn : threshold ≤ N) (he : Even N) :
    A79N07.outside N - 0.48 * sidesPaid N + 0.025241494305 * (H N / log N) ≤
      0.187110912687 * H N + 0.115518183900001 * totalErr N := by
  have ht := sum_le_sum (s:=four N) fun _ hp => side_row hn hp
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at ht
  have hp : (∑ p ∈ four N, price N p) ≤ ∑ p ∈ V20.survivors N, price N p :=
    sum_le_sum_of_subset_of_nonneg (inSieve hn) fun _ h _ => price_nn h
  have hl := (sum_le_sum_of_subset_of_nonneg (f:=A80N02.left N) (inPool hn)
    (fun _ _ _ => left_nn _ _)).trans (A80N02.left_upper hn he)
  have hr := (sum_le_sum_of_subset_of_nonneg (f:=A80N02.right N) (inPool hn)
    (fun _ _ _ => right_nn _ _)).trans (A80N02.right_upper hn he)
  have hs : (∑ p ∈ four N, supplement N p) ≤
      0.021302 * BQ16.diag N 1 + 0.017284 * cross N 1 2 + 0.026130 * BQ16.diag N 2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (inSieve hn) fun _ _ _ => by
      unfold supplement; positivity) ?_
    simp only [supplement,sum_add_distrib,← mul_sum,BQ16.diag,cross,le_refl]
  obtain ⟨a,b,c,ha,hb,hc,h,h11,h12,h22⟩ := A78N13.pair_prices hn he
  rw [A80N02.outside_eq hn,sidesPaid]
  have hH := (P13.hpos (above hn)).le
  linarith only [ht,hp,hl,hr,hs,h,ha,hb,hc,h11,h12,h22,price_upper hn he,
    hH,div_nonneg hH (Real.log_natCast_nonneg N),R70A12.marked_le N,Band55.total_nonneg N]

/-- The smaller of the two accounts suffices. The draw is at most
24 percent of the combined amount available specifically at rank four. -/
theorem cheaper (hn : threshold ≤ N) (he : Even N) :
    A79N07.outside N - 0.48 * min (marks N) (sidesPaid N) + 0.025241494305 * (H N / log N) ≤
      0.187110912687 * H N + 0.115518183900001 * totalErr N := by
  rcases min_choice (marks N) (sidesPaid N) with h|h <;> rw [h]
  · have hp := (P13.hpos (above hn)).le
    linarith only [four_net hn he,unused_nn hn,hp,div_nonneg hp (Real.log_natCast_nonneg N),
      Band55.total_nonneg N]
  exact side_net hn he

theorem quarter (hn : threshold ≤ N) (he : Even N) :
    A79N07.outside N + 0.24 * retained N + 0.025241494305 * (H N / log N) ≤
      0.187110912687 * H N + 0.115518183900001 * totalErr N + 0.24 * A80N07.credit N := by
  linarith only [cheaper hn he,credit_exact hn,min_le_left (marks N) (sidesPaid N),
    min_le_right (marks N) (sidesPaid N)]

/-- These bounds use respectively the exact triple bill, the residual
triple bill after the joint gross payment, and the triple sieve with
unused marks and side rates. All three preserve Balance78.rebate. -/
def positiveBound (N : ℕ) := min (min (A79N07.bill N + 0.48 * marks N + payment N)
  (A79N07.bill N + 0.48 * sidesPaid N + 0.187110912687 * H N +
    0.115518183900001 * totalErr N - 0.025241494305 * (H N / log N)))
  (min (0.364439481880 * H N + 0.175073192000002 * totalErr N + tripleResidual N -
        0.082665551028 * (H N / log N))
    (1.296252275 * H N + 0.507863424 * totalErr N -
      (retained N + 0.52 * marks N + 0.30862 * sidesPaid N + 0.13907906 * (H N / log N))))

theorem positive_upper (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N ≤ positiveBound N := by
  refine le_min (le_min (charge_upper hn he) ?_) (le_min ?_ ?_)
  · rw [A79N07.split]
    linarith only [side_net hn he]
  · linarith only [joint_gross hn he]
  linarith only [folded hn he]

def remainder (N : ℕ) := min (A80N02.remainder N)
  (Pair77.rest N + (500/89) * min (positiveBound N - Balance78.rebate N)
    (1.282012999 * H N + 0.507863424 * totalErr N -
      signedReturn N - 0.13701137 * (H N / log N)))

theorem window (hn : threshold ≤ N) (he : Even N) :
    Window78.cost N ≤ remainder N := by
  refine le_min (A80N02.combined hn he) ?_
  rw [Window78.cost]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by norm_num))
  · exact sub_le_sub (positive_upper hn he) le_rfl
  linarith only [A80N07.net_upper hn he,signed_floor hn]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.1993804375604887624 * H N + 6.18971045742329664 * (H N / log N) -
      Select80.charge N - remainder N + Select80.refunds N < (D b170 N:ℝ) := by
  linarith only [Select80.effective hn he,window hn he]

#print axioms one_surplus
#print axioms one_cut
#print axioms two_cut
#print axioms price_nn
#print axioms paid
#print axioms moments
#print axioms price_upper
#print axioms unused_nn
#print axioms four_net
#print axioms retained_floor
#print axioms credit_exact
#print axioms twins_paid
#print axioms twins_upper
#print axioms cancel
#print axioms unused_triples
#print axioms charge_upper
#print axioms folded
#print axioms direct_nn
#print axioms direct_upper
#print axioms gross_row
#print axioms gross
#print axioms offset_lower
#print axioms offset_nn
#print axioms joint_gross
#print axioms increment_nn
#print axioms signed_four
#print axioms signed_floor
#print axioms side_row
#print axioms side_net
#print axioms cheaper
#print axioms quarter
#print axioms positive_upper
#print axioms window
#print axioms count
end Article169.A81N02
