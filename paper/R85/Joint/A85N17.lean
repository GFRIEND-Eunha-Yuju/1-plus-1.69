import Close84

/-! Price the unused BP16 credit on each surviving complement, before
partitioning the signed sum into the three counting classes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.A85N17
open Finset Real Sift Charge55 Tables
open private Article169.BE09.part from Route56.E09
open private Article169.A81N17.reserve_eq from A81N17
open A81N17 (reserve gain hold)
variable {N p : ℕ}

/-- Integer units of the signed function that was actually priced. -/
def ticket (s : List ℕ) : ℤ := BE10.graded true s + BE10.extra s +
    gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) +
    Article169.BE09.part hold 2 s

def pay (N p : ℕ) : ℝ := (ticket (V20.low N (N-p)) : ℝ) / 10^7

def rebate (N p : ℕ) := W N (N-p) - pay N p

def surplus (N : ℕ) := ∑ p ∈ V20.survivors N, rebate N p

theorem rebate_nn (hp : p ∈ V20.survivors N) : 0 ≤ rebate N p := by
  have h := A81N17.point hp
  dsimp only [BP16.credit] at h
  rw [rebate, pay, W, ite_eq_left (mem_filter.mp hp).2, V20.units_low]
  apply sub_nonneg.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (show ticket (V20.low N (N-p)) ≤ units (V20.low N (N-p)) by
    unfold ticket
    omega)

theorem surplus_nn (N : ℕ) : 0 ≤ surplus N := sum_nonneg fun _ hp ↦ rebate_nn hp

section Moments
open BQ16 Fine66
theorem moments (hn : threshold ≤ N) :
    15.746882 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.8540880 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      5.3881809 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      4.2311713 * BQ14.sideTriples N - 7.2686639 * Base58.triples N -
      5.5865213 * tri N 0 1 - 12.2101089 * tri N 1 0 -
      9.5248323 * cube N 1 - 2.1924568 * tri N 1 2 -
      7.4314713 * tri N 2 0 - 4.2627348 * tri N 2 1 + reserve N - 5.3207547 * Third58.refund N + surplus N = BP16.refund N := by
  rw [Article169.A81N17.reserve_eq N]
  simp only [surplus,BQ16.diag,BQ16.cross,Base58.triples,Third58.refund,tri,cube,BQ14.sideTriples,BP16.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [Base60.b, Base60.h, Base60.a, countAt,BN01.card hn hp, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]

  rw [rebate, pay, W, ite_eq_left (mem_filter.mp hp).2, V20.units_low]
  unfold BP16.credit ticket A81N17.gain
  push_cast
  ring
end Moments

open Filter Real
open A78N17 (price00 plus00 plus_nonneg)
open private Article169.Next75A17.fee from Next75A17

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17

open A79N17 (singleCredit singleCredit_nonneg single_price)

open A80N17 (wideErr)
open A81N17 (pairCredit splitSaving)
open private Article169.A81N17.reserve_price Article169.A81N17.local_loss from A81N17
variable {L : Finset ℕ} {Y : ℝ}
private theorem biasedCore (hM : Bias79.Model N L Y) (hn : threshold ≤ N) (he : Even N) :
    12.572047118773448060126400000 * Article169.Next75A17.base N +
      (12.559363152919924565162247312 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + 18 * Bias79.hard N (modulus L) Y - 0.00000234 * H N - 14.8301887 * singleErr N +
      12.5894186 * (Next75A17.cap N - Base58.triples N) + 12.2101089 * pureErr N -
      18.00000000000018 * Bias79.error N (modulus L) Y - 10.8679245 * wideErr N - 17.5982898 * tripleErr N + surplus N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [moments hn, Article169.A81N17.reserve_price hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    Pooled79.root_lower hM hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.A81N17.local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem biased (hM : Bias79.Model N L Y) (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / log N)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + 18 * Bias79.hard N (modulus L) Y - 0.00000234 * H N - 14.8301887 * singleErr N +
      12.5894186 * (Next75A17.cap N - Base58.triples N) + 12.2101089 * pureErr N -
      18.00000000000018 * Bias79.error N (modulus L) Y - 10.8679245 * wideErr N - 17.5982898 * tripleErr N + surplus N ≤ Budget64.S N := by
  have h := biasedCore hM hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

private theorem plainCore (hn : threshold ≤ N) (he : Even N) :
    12.572047118773448060126400000 * Article169.Next75A17.base N +
      (12.559363152919924565162247312 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + 18.00000000000018 * R70A12.markedErr N - 14.8301887 * singleErr N +
      12.5894186 * (Next75A17.cap N - Base58.triples N) + 12.2101089 * pureErr N -
      18.00000000000018 * totalErr N - 10.8679245 * wideErr N - 17.5982898 * tripleErr N + surplus N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [moments hn, Article169.A81N17.reserve_price hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    A80N16.root_unmarked hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.A81N17.local_loss N]

theorem plainDir (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / log N)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + 18.00000000000018 * R70A12.markedErr N - 14.8301887 * singleErr N +
      12.5894186 * (Next75A17.cap N - Base58.triples N) + 12.2101089 * pureErr N -
      18.00000000000018 * totalErr N - 10.8679245 * wideErr N - 17.5982898 * tripleErr N + surplus N ≤ Budget64.S N := by
  have h := plainCore hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


open Sieve84 (saved main)
theorem corrected (hM : Bias79.Model N L Y) (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / log N)) +
      saved N + 0.022400499999820224005 * Bias79.hard N (modulus L) Y -
      0.000032722143155 * H N -
      18.00000000000018 * Bias79.error N (modulus L) Y + surplus N ≤ Budget64.S N := by
  unfold saved splitSaving
  linarith only [Mixed84.joint_error hM hn he, biased hM hn he]

theorem regular (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / log N)) +
      saved N - 18.00000000000018 * totalErr N + surplus N ≤ Budget64.S N := by
  have hf : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold saved
  unfold splitSaving
  linarith only [plainDir hn he,A80N17.joint_error hn he,A77N10.partition N,A77N10.window_nonneg N,hf]

theorem paid (hn : threshold ≤ N) (he : Even N) {d : ℕ}
    (hd : Squarefree d) (hy : |Y| ≤ T09.X N) (hx : 10^20 ≤ d)
    (hb : Bias79.error N d Y ≤ 0.000186 * H N) : main N + surplus N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold main
  by_cases hs : d.primeFactors ⊆ small N ordinary
  · have hq : modulus d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hd
    have hM : Bias79.Model N d.primeFactors Y := ⟨hs,by rwa [hq],hy⟩
    have hu := corrected hM hn he
    rw [hq] at hu
    have hk : 0 ≤ Bias79.hard N d Y := sum_nonneg fun _ _ => abs_nonneg _
    linarith only [hp,hh,hb,hk,hu]
  linarith only [hp,hh,hb,regular hn he,Conductor79.outside hn he hs Y]

theorem signed (hn : threshold ≤ N) (he : Even N) : main N + surplus N < Budget64.S N := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
    exact paid hn he hd hy hx hb
  have hp := P13.hpos (above hn)
  unfold main
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),regular hn he,
    Floor82.plain_error hn he (.inl ⟨h,rfl⟩)]


theorem margin (hn : threshold ≤ N) (he : Even N) :
    Close84.limit N + surplus N < Close83.rowBill N +
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := signed hn he
  unfold Close84.limit Close83.rowBill
  unfold Sieve84.main at h
  linarith only [h,Ledger77.account hn]

#print axioms surplus_nn
#print axioms signed
#print axioms margin


/-! Use the signed tickets directly. Only the clean two-factor class
can use an off-diagonal slot. Negative tickets on the other classes
are retained, including tickets where the original weight vanished. -/

def shortRows (N : ℕ) := (Base57.clean N).filter fun p ↦ Two (N-p)
def upperRows (N : ℕ) := (Base57.clean N).filter fun p ↦ Sector.high (N-p) N
def leftRows (N : ℕ) := (Base57.clean N).filter fun p ↦ ¬ Two (N-p)
def unused (N : ℕ) := ∑ p ∈ shortRows N, (18 - pay N p)
def burden (N : ℕ) := ∑ p ∈ leftRows N, max (pay N p) 0
def credit (N : ℕ) := ∑ p ∈ leftRows N, max (-pay N p) 0

theorem pay_sum (N : ℕ) :
    (∑ p ∈ V20.survivors N, pay N p) + surplus N = Budget64.S N := by
  have hh : (∑ p ∈ V20.survivors N, W N (N-p)) = ∑ p ∈ pool N, W N (N-p) :=
    sum_filter_of_ne fun p _ hp ↦ by_contra fun hr ↦ hp (by simp [W,hr])
  rw [Budget64.S,Joint.on_pool,← hh,surplus,← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ by unfold rebate; ring

theorem unused_nn (N : ℕ) : 0 ≤ unused N := by
  refine sum_nonneg fun p hp ↦ ?_
  obtain ⟨hc,ht⟩ := mem_filter.mp hp
  have h := rebate_nn (mem_inter.mp hc).1
  unfold rebate at h
  linarith only [h, Tables.cap N (N-p) ht]

theorem upper_le (N : ℕ) : (upperRows N).card ≤ OffDiagonal.count N :=
  BG05.high_count N

theorem short_bound (hn : threshold ≤ N) :
    (shortRows N).card ≤ D b170 N + (upperRows N).card := by
  have hs : shortRows N ⊆ ((primes N).filter fun p ↦ Fits b170 (N-p)) ∪ upperRows N := by
    intro p hp
    obtain ⟨hc,ht⟩ := mem_filter.mp hp
    by_cases hf : Fits b170 (N-p)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp (mem_inter.mp hc).1).1).1,hf⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hc,BG05.obstruction hn hc ht hf⟩)
  exact (card_le_card hs).trans (card_union_le _ _)

private theorem partition (N : ℕ) :
    (∑ p ∈ Base57.clean N, pay N p) =
      18 * ((shortRows N).card : ℝ) - unused N + burden N - credit N := by
  have hh : (∑ p ∈ leftRows N, pay N p) = burden N - credit N := by
    rw [burden,credit,← sum_sub_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rcases le_total (pay N p) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  have hs : unused N = ((shortRows N).card:ℝ) * 18 - ∑ p ∈ shortRows N, pay N p := by
    rw [unused,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have hp : (∑ p ∈ shortRows N, pay N p) + (∑ p ∈ leftRows N, pay N p) =
      ∑ p ∈ Base57.clean N, pay N p :=
    sum_filter_add_sum_filter_not _ _ _
  linarith only [hh,hs,hp]

private theorem exceptional (hn : threshold ≤ N) :
    ∑ p ∈ V20.survivors N \ Base57.clean N, pay N p ≤ 2 * (H N / 10^143) := by
  have h : ∑ p ∈ V20.survivors N \ Base57.clean N, pay N p ≤
      ∑ _p ∈ V20.survivors N \ Base57.clean N, (10:ℝ)^7 := by
    refine sum_le_sum fun p hp ↦ ?_
    have hs := (mem_sdiff.mp hp).1
    have hr := rebate_nn hs
    unfold rebate at hr
    exact (sub_nonneg.mp hr).trans ((le_abs_self _).trans
      (Joint.abs_weight (tower_facts.2.1.trans hn) (mem_filter.mp (mem_filter.mp hs).1).1))
  rw [sum_const,nsmul_eq_mul] at h
  linarith only [h,BN09.exceptional_card hn]

/-- The off-diagonal cost may be debited after subtracting both the
unused part of the two-factor cap and the negative live mass. -/
theorem direct (hn : threshold ≤ N) (he : Even N) :
    Close84.limit N + unused N + credit N <
      burden N + 18 * ((upperRows N).card:ℝ) +
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hf := signed hn he
  unfold Sieve84.main at hf
  have hs : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hd := exceptional hn
  rw [sum_sdiff_eq_sub hs,partition] at hd
  have hh : ((shortRows N).card:ℝ) ≤ (D b170 N:ℝ) + (upperRows N).card :=
    by exact_mod_cast short_bound hn
  unfold Close84.limit
  linarith only [hf,hd,hh,pay_sum N]

#print axioms direct

namespace Window
set_option maxHeartbeats 320000000
section Comb
open Tables Book52
open private Article169.BE09.coeff Article169.BE09.part Article169.BE09.double
  Article169.BE09.nonneg from Route56.E09
open private Article169.BN16.floor_cost Article169.BN16.length_le from Route58.N16
open private Article169.BP16.pair Article169.BP16.mix Article169.BP16.one Article169.BP16.two
  Article169.BP16.pen Article169.BP16.cap Article169.BP16.cut Article169.BP16.split2
  Article169.BP16.split3 Article169.BP16.late Article169.BP16.exact_score
  Article169.BP16.decomp from Route59.P16
local notation "cf" => Article169.BE09.coeff
local notation "P" => Article169.BE09.part

open private Article169.BE09.step from Route56.E09
open Tail74 (tailCap)
private def hit (k : ℤ) (a : List ℕ) (v : List ℕ) := if v = a then k else 0

-- Reprice the (0,10) rectangle by 0.59. Its tight fibre is settled
-- by exact short enumeration below, without padding to the tail cap.
def raised (v : List ℕ) := A81N17.hold v + hit 5900000 [0,10] v
private def leftPair (v : List ℕ) := Article169.BP16.pair v - raised v
local notation "pair" => leftPair
local notation "mix" => Article169.BP16.mix
private def single (u y : List ℕ) := mix pair 1 u y + mix cf 2 u y
local notation "pen" => Article169.BP16.pen
local notation "cap" => tailCap
private def tailPair (u y : List ℕ) :=
  pair y + mix cf 1 u y - (cap u - 2) * pen y

private def target (u : List ℕ) := gain u.length (u.count 0) (u.count 1) (u.count 2)

private def forms1 (u : List ℕ) : List ℤ × List ℤ :=
  if u == [0,0,1] then ([-10240, -1, -2, 2, 2926, 2476, 2025, 1913, 0], [0, 1869, 180, -2010, 2, -1, -1, 1, 0]) else
  if u == [0,0,2] then ([-3598, 0, 0, 0, 2427, 0, 0, 0, 0], []) else
  if u == [0,1,1] then ([-9085, 0, 0, 1656, 3240, 2567, 1871, 1773, 252], [-588, 0, 0, -2296, -855, 323, 98, 128, -54]) else
  if u == [0,1,2] then ([-3687, 0, 0, 0, 2488, 0, 0, 0, 0], []) else
  if u == [1,1,1] then ([-8403, 0, 0, 4209, 2584, 2563, 1280, 1061, 0], []) else
  if u == [1,1,2] then ([6438, 0, 0, -2334, -4265, 0, 0, 0, 0], []) else
  if u == [0,0,0,0] then ([-7097, -205, 598, 4933, 3403, 2655, 0, 0, 0], [1015, -1373, -571, 1710, 550, -1144, 0, 0, 0]) else
  if u == [0,0,0,1] then ([-6254, 461, 1114, 1614, 3229, 2173, 0, 0, 0], [74, -1658, -1074, 2220, -154, -306, 0, 0, 0]) else
  if u == [0,0,0,2] then ([-9872, 3504, 2374, 169, 3399, 2486, 0, 0, 0], [434, 396, 111, -1371, -557, 1914, 0, 0, 0]) else
  if u == [0,0,1,1] then ([-11098, 2362, 2773, 2788, 3567, 2642, 2906, 1982, 0], [39, 2466, 221, -2211, 11, 17, 18, 13, 0]) else
  if u == [0,0,1,2] then ([-12868, 3012, 3572, 2948, 3437, 2046, 1442, 4140, 0], [609, -976, 163, 927, -274, 135, -2447, 2817, 0]) else
  if u == [0,0,2,2] then ([-3405, 0, 0, 0, 2367, 0, 0, 0, 0], []) else
  if u == [0,1,1,1] then ([-10448, 210, 2177, 4014, 3580, 2639, 977, 1425, 0], [-3, -1057, 120, 670, -774, -19, -1110, 805, 0]) else
  if u == [0,1,1,2] then ([13448, -3171, -3333, -3322, -3445, -4896, -3222, -253, 0], [31, -240, 87, -511, -27, -970, 2321, -198, 0]) else
  if u == [0,1,2,2] then ([-7303, 849, 665, 4068, 3859, 0, 0, 0, 0], [80, 1339, 117, 816, -1024, 0, 0, 0, 0]) else
  if u == [1,1,1,1] then ([-16939, 2198, 2807, 4449, 3195, 4025, 1689, 1602, 0], []) else
  if u == [1,1,1,2] then ([-13379, 2582, 2172, 4411, 2986, 2190, 0, 0, 0], []) else
  if u == [1,1,2,2] then ([-9270, 363, 826, 4140, 1516, 0, 0, 0, 0], []) else
  if u == [1,2,2,2] then ([-5587, 0, 0, 3884, 0, 0, 0, 0, 0], []) else
  if u == [2,2,2,2] then ([-2734, 0, 0, 1958, 0, 0, 0, 0, 0], []) else
  if u == [0,0,0,0,0] then ([0, 2269, 0, -2269, 0, 0, 0, 0, 0], []) else
  if u == [0,1,1,1,2] then ([-4324, 0, 0, 3097, 0, 0, 0, 0, 0], []) else
  if u == [0,1,1,2,2] then ([-10780, 1432, 3042, 3643, 2465, 0, 0, 0, 0], []) else
  if u == [0,1,2,2,2] then ([-11313, 2986, 4136, 4109, 1742, 0, 0, 0, 0], []) else
  if u == [1,1,1,1,2] then ([-8244, 0, 0, 3714, 0, 0, 0, 0, 0], []) else
  if u == [1,1,1,2,2] then ([13353, -2143, -4286, -4451, -6924, 0, 0, 0, 0], []) else
  if u == [1,1,2,2,2] then ([-13343, 3003, 2837, 4449, 1713, 0, 0, 0, 0], []) else
  if u == [1,2,2,2,2] then ([-12698, 2918, 5093, 4233, 81, 0, 0, 0, 0], []) else
  if u == [2,2,2,2,2] then ([-12395, 3601, 4598, 4451, 0, 0, 0, 0, 0], [3, -2589, 2023, 12, 0, 0, 0, 0, 0]) else
  if u == [2,2,2,2,2,2] then ([7906, 0, -5456, -5679, 0, 0, 0, 0, 0], []) else
  if u == [2,2,2,2,2,2,2] then ([-14494, 0, 6137, 7457, 0, 0, 0, 0, 0], []) else
  ([], [])
private def a1 (u : List ℕ) : ℤ := (forms1 u).1.getD 0 0
private def f1 (u : List ℕ) (i : ℕ) : ℤ := (forms1 u).1.getD (min (i-2) 8) 0
private def a2 (u : List ℕ) : ℤ := (forms1 u).2.getD 0 0
private def f2 (u : List ℕ) (i : ℕ) : ℤ := (forms1 u).2.getD (min (i-2) 8) 0
private def forms3 (u : List ℕ) : List ℤ × List ℤ :=
  if u == [0,0,1] then ([-2, 318, -702, 233, -8, 3, 4, -5, 0], []) else
  if u == [0,1,1] then ([249, 0, 0, -597, 1302, -242, -136, -79, 180], [-75, 0, 0, 21, -136, -206, 10, 6, 890]) else
  if u == [0,0,0,0] then ([-369, 245, -221, -119, -3, -691, 0, 0, 0], []) else
  if u == [0,0,0,2] then ([20, 494, 525, -1300, 22, -1062, 0, 0, 0], [125, -200, 548, 85, 124, 79, 0, 0, 0]) else
  if u == [0,0,1,2] then ([149, 800, -550, -1002, -4, -142, 435, 992, 0], [-199, 513, -97, -594, -31, 762, -1002, -489, 0]) else
  if u == [0,1,1,1] then ([157, -831, 571, 474, -124, -53, 566, -909, 0], [145, -284, -360, 150, 454, -77, 115, 151, 0]) else
  if u == [0,1,1,2] then ([398, 120, -153, -823, -113, 1516, 413, -600, 0], [284, -371, -57, 1146, -93, 222, 245, -696, 0]) else
  if u == [0,1,2,2] then ([16, -727, 1419, 397, -472, 0, 0, 0, 0], []) else
  ([], [])
private def a3 (u : List ℕ) : ℤ := (forms3 u).1.getD 0 0
private def f3 (u : List ℕ) (i : ℕ) : ℤ := (forms3 u).1.getD (min (i-2) 8) 0
private def a4 (u : List ℕ) : ℤ := (forms3 u).2.getD 0 0
private def f4 (u : List ℕ) (i : ℕ) : ℤ := (forms3 u).2.getD (min (i-2) 8) 0
private def bias (a : ℤ) (f : ℕ → ℤ) : List ℕ → ℤ
  | [i] => (2 * a * f i + f i * f i)
  | _ => 0
private def interaction (f : ℕ → ℤ) : List ℕ → ℤ
  | [i,j] => 2 * f i * f j
  | _ => 0
private def s1 (u y : List ℕ) :=
  single u y - (bias (a1 u) (f1 u) y + bias (a2 u) (f2 u) y + bias (a3 u) (f3 u) y + bias (a4 u) (f4 u) y)
private def s2 (u y : List ℕ) :=
  tailPair u y - (interaction (f1 u) y + interaction (f2 u) y + interaction (f3 u) y + interaction (f4 u) y)
local notation "one" => s1
local notation "two" => s2

private def base (u : List ℕ) :=
  P pair 2 u + P cf 3 u + P cf 4 u - target u - (a1 u)^2 - (a2 u)^2 - (a3 u)^2 - (a4 u)^2

private def share (u y : List ℕ) := base u + cap u * one u y

private def valid (u : List ℕ) : Prop :=
  2 ≤ cap u ∧ 0 ≤ base u ∧
  (∀ i ∈ List.range 16, 3 ≤ i → (u.map X08.pr).sum + X08.pr i ≤ 1148 → 0 ≤ share u [i]) ∧
  ∀ i ∈ List.range 16, 3 ≤ i → ∀ j ∈ List.range 16, i ≤ j →
    (u.map X08.pr).sum + (X08.pr i + X08.pr j) ≤ 1148 →
    0 ≤ share u [i] + share u [j] + cap u * (cap u - 1) * two u [i,j]

private instance (u : List ℕ) : Decidable (valid u) := by unfold valid; infer_instance

def check (n : ℕ) : Prop :=
  ∀ u ∈ X01.enum Article169.BP16.cut n 1 0,
    (u.map X08.pr).sum ≤ 917 → valid u ∨ u = [0,0,0]

instance (n : ℕ) : Decidable (check n) := by unfold check; infer_instance

-- Kernel evaluation covers all early lists admitted by the cost and length cutoffs.
private theorem cert3 : check 3 := by decide +kernel
private theorem cert4 : check 4 := by decide +kernel
private theorem cert5 : check 5 := by decide +kernel
private theorem cert6 : check 6 := by decide +kernel
private theorem cert7 : check 7 := by decide +kernel
private theorem cert8 : check 8 := by decide +kernel
private theorem cert9 : check 9 := by decide +kernel
private theorem cert10 : check 10 := by decide +kernel
private theorem cert11 : check 11 := by decide +kernel
private theorem cert0 : check 0 := by decide +kernel
private theorem cert1 : check 1 := by decide +kernel
private theorem cert2 : check 2 := by decide +kernel

private theorem hcheck (n : ℕ) (hb : n ≤ 11) : check n := by
  interval_cases n
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11


private def short (n : ℕ) : Prop :=
  ∀ t ∈ X01.enum X08.pr n 849 3, 10 ∈ t → (∀ i ∈ t, i < 16) →
    0 ≤ base [0,0,0] + P (s1 [0,0,0]) 1 t + P (s2 [0,0,0]) 2 t
private instance (n : ℕ) : Decidable (short n) := by unfold short; infer_instance

private theorem short0 : short 0 := by decide +kernel
private theorem short1 : short 1 := by decide +kernel
private theorem short2 : short 2 := by decide +kernel
private theorem short3 : short 3 := by decide +kernel
private theorem short4 : short 4 := by decide +kernel
private theorem short5 : short 5 := by decide +kernel

private theorem closeShort {t : List ℕ} (hs : t.Pairwise (· ≤ ·))
    (hi : ∀ i ∈ t, 3 ≤ i ∧ i < 16) (h10 : 10 ∈ t)
    (hl : (t.length : ℤ) ≤ cap [0,0,0])
    (hw : ([0,0,0].map X08.pr).sum + (t.map X08.pr).sum ≤ 1148) :
    0 ≤ base [0,0,0] + P (s1 [0,0,0]) 1 t + P (s2 [0,0,0]) 2 t := by
  rw [show cap [0,0,0] = 5 by decide +kernel] at hl
  rw [show ([0,0,0].map X08.pr).sum = 300 by decide] at hw
  have h : ∀ n : ℕ, n ≤ 5 → short n := by
    intro n hn
    interval_cases n
    · exact short0
    · exact short1
    · exact short2
    · exact short3
    · exact short4
    · exact short5
  exact h t.length (by omega) t (X01.mem_enum hs rfl
    (fun i h ↦ ⟨(hi i h).1,(hi i h).2.trans (by decide)⟩) (by omega) X08.pr_mono)
    h10 fun i h ↦ (hi i h).2

-- A linearly shifted square expands into one constant, singleton terms,
-- and unordered pair terms. This accounts for repeated labels as well.
private theorem square (a : ℤ) (f : ℕ → ℤ) (t : List ℕ) :
    a^2 + P (bias a f) 1 t + P (interaction f) 2 t =
    (a + (t.map f).sum)^2 := by
  induction t with
  | nil => simp [Article169.BE09.part]
  | cons i t ih =>
    have e : P (fun x ↦ interaction f (i :: x)) 1 t = 2 * f i * (t.map f).sum := by
      simp only [Article169.BE09.part, List.sublistsLen_one, List.map_map, Function.comp_def,
        interaction,List.sum_map_mul_left]
      simp
    rw [Article169.BE09.step (bias a f) 0,Article169.BE09.step (interaction f) 1,e,
      List.map_cons,List.sum_cons]
    have h : P (fun x ↦ bias a f (i :: x)) 0 t = (2 * a * f i + f i * f i) := by
      simp [Article169.BE09.part,List.sublistsLen_zero,bias]
    rw [h]
    linarith only [ih]

-- Apply the Tail74 double-counting argument to the corrected tables.
private theorem tail_bound (u t : List ℕ) (hu : valid u ∨ u = [0,0,0]) (h10 : 10 ∈ t) (hs : t.Pairwise (· ≤ ·))
    (hi : ∀ i ∈ t, 3 ≤ i ∧ i < 16) (hl : (t.length : ℤ) ≤ cap u)
    (hw : (u.map X08.pr).sum + (t.map X08.pr).sum ≤ 1148) :
    0 ≤ base u + P (one u) 1 t + P (two u) 2 t := by
  rcases hu with hu|rfl
  case inr => exact closeShort hs hi h10 hl hw
  obtain ⟨hc,hb,h1,h2⟩ := hu
  have cost (w : List ℕ) (hm : w.Sublist t) :
      (u.map X08.pr).sum + (w.map X08.pr).sum ≤ 1148 :=
    le_trans (Nat.add_le_add_left ((hm.map X08.pr).sum_le_sum
      (fun _ _ ↦ Nat.zero_le _)) _) hw
  have hx : 0 ≤ P (share u) 1 t := by
    apply List.sum_nonneg
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,hn⟩ := List.mem_sublistsLen.mp hy
    match y with
    | [i] =>
      obtain ⟨a,b⟩ := hi i (hm.subset List.mem_cons_self)
      apply h1 i (List.mem_range.mpr b) a
      simpa using cost [i] hm
    | [] | _::_::_ => simp at hn
  have hy : 0 ≤ P (fun y ↦ P (share u) 1 y + cap u * (cap u - 1) * two u y) 2 t := by
    apply List.sum_nonneg
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,hn⟩ := List.mem_sublistsLen.mp hy
    match y with
    | [i,j] =>
      obtain ⟨a,b⟩ := hi i (hm.subset List.mem_cons_self)
      have hj := (hi j (hm.subset (by simp))).2
      have hij := (List.pairwise_cons.mp (hs.sublist hm)).1 j List.mem_cons_self
      have e : P (share u) 1 [i,j] = share u [i] + share u [j] := by
        simp [Article169.BE09.part, add_comm]
      rw [e]
      apply h2 i (List.mem_range.mpr b) a j (List.mem_range.mpr hj) hij
      simpa using cost [i,j] hm
    | [] | [_] | _::_::_::_ => simp at hn
  have hz : 0 ≤ ((t.length : ℤ) - 1) * P (share u) 1 t +
      cap u * (cap u - 1) * P (two u) 2 t := by
    rw [← show P (P (share u) 1) 2 t = ((t.length : ℤ) - 1) * P (share u) 1 t by
      simpa using Article169.BE09.double (share u) 1 t]
    simp only [Article169.BE09.part, List.sum_map_add, List.sum_map_mul_left] at hy
    exact hy
  have hw₁ : 0 ≤ P (share u) 1 t + cap u * P (two u) 2 t := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < cap u - 1 by omega)
    linarith only [hz, mul_le_mul_of_nonneg_right hl hx]
  have he : P (share u) 1 t = t.length * base u + cap u * P (one u) 1 t := by
    unfold share
    simp only [Article169.BE09.part, List.sum_map_add, List.sum_map_mul_left,
      List.map_const', List.sum_replicate, List.length_sublistsLen, Nat.choose_one_right,
      nsmul_eq_mul]
  apply nonneg_of_mul_nonneg_right _ (show 0 < cap u by omega)
  rw [he] at hw₁
  linarith only [hw₁,mul_le_mul_of_nonneg_right hl hb]

private theorem combine (u t : List ℕ) (hu : valid u ∨ u = [0,0,0]) (h10 : 10 ∈ t) (hs : t.Pairwise (· ≤ ·))
    (hi : ∀ i ∈ t, 3 ≤ i ∧ i < 16) (hl : (t.length : ℤ) ≤ cap u)
    (hw : (u.map X08.pr).sum + (t.map X08.pr).sum ≤ 1148) :
    target u ≤ P pair 2 (u ++ t) + P cf 3 (u ++ t) + P cf 4 (u ++ t) := by
  have hq : P cf 4 u ≤ P cf 4 (u ++ t) := by
    apply ((List.sublistsLen_sublist_of_sublist 4 (List.sublist_append_left u t)).map cf).sum_le_sum
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact Article169.BE09.nonneg (Or.inr (List.length_of_sublistsLen hx))
  have hp : 0 ≤ P pen 2 t := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    unfold Article169.BP16.pen
    split <;> decide
  have h := tail_bound u t hu h10 hs hi hl hw

  have ha : P (single u) 1 t =
      P (mix pair 1 u) 1 t + P (mix cf 2 u) 1 t := by
    unfold single
    simp only [Article169.BE09.part, List.sum_map_add]
  have hb : P (tailPair u) 2 t =
      P pair 2 t + P (mix cf 1 u) 2 t - (cap u - 2) * P pen 2 t := by
    unfold tailPair
    simp only [Article169.BE09.part, sub_eq_add_neg, ← neg_mul, List.sum_map_add,
      List.sum_map_mul_left]
  have sd (f g : List ℕ → ℤ) (k : ℕ) : P (fun y ↦ f y - g y) k t = P f k t - P g k t := by
    unfold Article169.BE09.part
    generalize t.sublistsLen k = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        List.sum_cons, ih]
      ring
  have sa (f g : List ℕ → ℤ) (k : ℕ) : P (fun y ↦ f y + g y) k t = P f k t + P g k t := by
    simp only [Article169.BE09.part,List.sum_map_add]
  unfold s1 s2 at h
  rw [sd,sd,ha,hb,base,sa,sa,sa,sa,sa,sa] at h
  rw [Article169.BP16.split2, Article169.BP16.split3]
  linarith only [h,hq,Article169.BP16.late t (fun i h ↦ (hi i h).1),
    mul_le_mul_of_nonneg_right hl hp,square (a1 u) (f1 u) t,
    sq_nonneg (a1 u + (t.map (f1 u)).sum),square (a2 u) (f2 u) t,
    sq_nonneg (a2 u + (t.map (f2 u)).sum),square (a3 u) (f3 u) t,
    sq_nonneg (a3 u + (t.map (f3 u)).sum),square (a4 u) (f4 u) t,
    sq_nonneg (a4 u + (t.map (f4 u)).sum)]

private theorem sum_hit (k : ℤ) (a : List ℕ) (vs : List (List ℕ)) :
    (vs.map (hit k a)).sum = k * (vs.count a : ℤ) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.count_cons]
    by_cases h : v = a <;> simp [hit,beq_iff_eq,h]; ring


private theorem raised_eq (s : List ℕ) :
    P raised 2 s = P A81N17.hold 2 s + 5900000 * ((s.sublistsLen 2).count [0,10] : ℤ) := by
  unfold Article169.BE09.part raised
  simp only [List.sum_map_add,sum_hit]

theorem point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) + P raised 2 s ≤ BP16.credit s := by
  by_cases h10 : 10 ∈ V20.low N (N-p)
  swap
  · have ht : [0,10] ∉ (V20.low N (N-p)).sublistsLen 2 :=
      fun h ↦ h10 ((List.mem_sublistsLen.mp h).1.subset (by simp))
    dsimp only
    rw [raised_eq,List.count_eq_zero.mpr ht, Nat.cast_zero,mul_zero,add_zero]
    exact A81N17.point hp
  have hl := Article169.BN16.length_le hp
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have hc := BD16.low_cost hm hr
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hi : ∀ i ∈ V20.low N (N-p), i < 16 :=
    fun i h ↦ of_decide_eq_true (List.mem_filter.mp h).2
  dsimp only
  generalize V20.low N (N-p) = s at hl hc hs hi h10 ⊢
  obtain ⟨u,t,rfl,hu',ht⟩ := Article169.BP16.decomp s hs
  have he : Duo55.hits (u ++ t) = u.length := by
    rw [Duo55.hits,List.filter_append, List.filter_eq_self.mpr (fun i h ↦ decide_eq_true (hu' i h)),
      List.filter_eq_nil_iff.mpr (fun i h e ↦ (ht i h).not_gt (of_decide_eq_true e)),
      List.append_nil]
  have hz (i : ℕ) (hi' : i < 3) : (u ++ t).count i = u.count i := by
    have hn : i ∉ t := fun h ↦ hi'.not_ge (ht i h)
    rw [List.count_append, List.count_eq_zero.mpr hn,add_zero]
  rw [List.length_append] at hl
  rw [he,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide)]
  rw [List.map_append,List.sum_append] at hc
  have hm : u ∈ X01.enum Article169.BP16.cut u.length 1 0 := by
    apply X01.mem_enum (hs.sublist (List.sublist_append_left u t)) rfl
    · exact fun i h ↦ ⟨Nat.zero_le _,(hu' i h).trans (by decide)⟩
    · rw [List.sum_eq_zero (by
        intro z h
        obtain ⟨i,hi',rfl⟩ := List.mem_map.mp h
        exact ite_eq_left (hu' i hi'))]
      decide
    · intro i j hij _
      unfold Article169.BP16.cut
      split_ifs <;> omega
  have ht10 : 10 ∈ t := (List.mem_append.mp h10).resolve_left
    (fun h ↦ (by decide : ¬ 10 < 3) (hu' 10 h))
  have hcost10 : 231 ≤ (t.map X08.pr).sum := by
    have hs10 : [10].Sublist t := List.singleton_sublist.mpr ht10
    exact (show 231 = ([10].map X08.pr).sum by decide).le.trans
      ((hs10.map X08.pr).sum_le_sum fun _ _ ↦ Nat.zero_le _)
  have hv := hcheck u.length (by omega) u hm (by omega)
  have hb : (t.length : ℤ) ≤ tailCap u := by
    have hw := Article169.BN16.floor_cost t (fun i h ↦ hi i (List.mem_append_right _ h))
    have hzero : t.count 0 = 0 := List.count_eq_zero.mpr (fun h ↦ (by decide : ¬ 3 ≤ 0) (ht 0 h))
    have hnil : Duo55.hits t = 0 := by
      rw [Duo55.hits, List.filter_eq_nil_iff.mpr
        (fun i h e ↦ (ht i h).not_gt (of_decide_eq_true e))]
      rfl
    unfold tailCap
    omega
  have ha := combine u t hv ht10 (hs.sublist (List.sublist_append_right u t))
    (fun i h ↦ ⟨ht i h, hi i (List.mem_append_right _ h)⟩) hb (by omega)
  rw [BP16.credit,Article169.BP16.exact_score _ hi]
  have hp : P leftPair 2 (u ++ t) =
      P Article169.BP16.pair 2 (u ++ t) - P raised 2 (u ++ t) := by
    unfold Article169.BE09.part
    generalize (u ++ t).sublistsLen 2 = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,
          ih,leftPair]
      ring
  rw [hp] at ha
  unfold target at ha
  omega


end Comb
end Window
#print axioms Window.point


open private Article169.A81N17.mix010 Article169.A81N17.cells_le Article169.A81N17.cell_nn from A81N17
open private Article169.A80N17.cellErr from A80N17

theorem rebate_cross (hp : p ∈ V20.survivors N) :
    0.59 * ((BQ16.countAt N p 0 : ℝ) * BQ16.countAt N p 10) ≤ rebate N p := by
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have h := Window.point hp
  dsimp only [BP16.credit] at h
  rw [Window.raised_eq] at h
  have hc : ((V20.low N (N-p)).sublistsLen 2).count [0,10] =
      BQ16.countAt N p 0 * BQ16.countAt N p 10 := by
    rw [← J01a.count_queries_pair_eq_sublistsLen _ (by decide : 0 < 16) (by decide : 10 < 16),
        J01a.count_queries_pair _ hs (by decide : 0 < 10) (by decide : 10 < 16),
        BQ16.countAt, BQ16.countAt,BN01.band_card hp (by decide : 0 < 16),
        BN01.band_card hp (by decide : 10 < 16)]
  rw [hc] at h
  have h' := (Int.cast_le (R := ℝ)).mpr h
  rw [rebate, pay, W, ite_eq_left (mem_filter.mp hp).2, V20.units_low]
  unfold ticket
  push_cast at h' ⊢
  linarith only [h']

theorem surplus_cross (N : ℕ) : 0.59 * BQ16.cross N 0 10 ≤ surplus N := by
  rw [BQ16.cross,mul_sum]
  exact sum_le_sum fun p hp ↦ rebate_cross hp

def rest (N : ℕ) := surplus N - 0.59 * BQ16.cross N 0 10

def retained (N : ℕ) := Sieve84.saved N - 0.59 * Article169.A80N17.cellErr N 0 10

theorem retained_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retained N := by
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hw : 0 ≤ wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hc : Article169.A80N17.cellErr N 0 10 ≤ wideErr N := by
    linarith only [Article169.A81N17.cells_le N, hp,
Article169.A81N17.cell_nn N 1 4,
      Article169.A81N17.cell_nn N 1 5,
      Article169.A81N17.cell_nn N 1 6,
      Article169.A81N17.cell_nn N 2 4,
      Article169.A81N17.cell_nn N 2 5,
      Article169.A81N17.cell_nn N 1 7,
      Article169.A81N17.cell_nn N 2 6,
      Article169.A81N17.cell_nn N 0 8,
      Article169.A81N17.cell_nn N 1 8,
      Article169.A81N17.cell_nn N 1 3,
      Article169.A81N17.cell_nn N 2 3,
      Article169.A81N17.cell_nn N 0 9,
      Article169.A81N17.cell_nn N 1 9]
  unfold retained Sieve84.saved
  linarith only [hc,hs,hw,A79N17.singleCredit_nonneg N,A78N17.plus_nonneg N,
    A81N17.pairCredit_nonneg N,A78N06.tripleSlack_nonneg hn he,A81N17.splitSaving_nonneg hn he]

def strengthened (N : ℕ) := 66.623022643200101611 * H N +
    66.626403365276472309 * (H N / log N) + retained N + rest N

theorem compare (hn : threshold ≤ N) (he : Even N) :
    strengthened N ≤ Sieve84.main N + surplus N := by
  have hp := P13.hpos (above hn)
  unfold strengthened Sieve84.main retained rest
  linarith only [Article169.A81N17.mix010 hn he, Article169.Next75A17.base_id N,
    R71A08.base_tight hn he, hp, div_nonneg hp.le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.623022643200101611 * H N < Budget64.S N := by
  have h := (compare hn he).trans_lt (signed hn he)
  unfold strengthened rest at h
  linarith only [h, retained_nn hn he,surplus_cross N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem improved (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N 1.540187590371139584 ∧ Budget64.rowFee N < 1.540187590371139584 := by
  have hp := P13.hpos (above hn)
  have hs : Budget64.rowFee N < 1.540187590371139584 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩

theorem count_lower (hn : threshold ≤ N) (he : Even N) :
    66.622960736556101611 * H N + 66.626403365276472309 * (H N / log N) +
      retained N + rest N - 2 * (H N / 10^143) - Close83.rowBill N +
      18 * ((3439258:ℝ)/10^12 * H N) < 18 * (D b170 N:ℝ) := by
  have h := (compare hn he).trans_lt (signed hn he)
  unfold strengthened at h
  unfold Close83.rowBill
  linarith only [h, Ledger77.account hn]

#print axioms rebate_cross
#print axioms improved
#print axioms count_lower


theorem rest_nn (N : ℕ) : 0 ≤ rest N := sub_nonneg.mpr (surplus_cross N)

theorem count_floor (hn : threshold ≤ N) (he : Even N) :
    66.622960736556101610 * H N - Close83.rowBill N +
      18 * ((3439258:ℝ)/10^12 * H N) < 18 * (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [count_lower hn he,retained_nn hn he,rest_nn N,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms count_floor


-- Independently of the numerical window increment, the negative tickets
-- below directly offset the exceptional pair bill in the signed partition.
def deep (N : ℕ) := (leftRows N).filter fun p ↦ V20.low N (N-p) = [0,3]

theorem deep_price {p : ℕ} (hp : V20.low N (N-p) = [0,3]) :
    pay N p = -9 := by
  rw [pay,hp,show ticket [0,3] = -90000000 by decide +kernel]
  norm_num

theorem credit_lower (N : ℕ) : 9 * ((deep N).card : ℝ) ≤ credit N := by
  have hh : (∑ _p ∈ deep N, (9:ℝ)) ≤ ∑ p ∈ deep N, max (-pay N p) 0 := by
    refine sum_le_sum fun p hp ↦ ?_
    rw [deep_price (mem_filter.mp hp).2]
    norm_num
  rw [sum_const,nsmul_eq_mul,mul_comm] at hh
  exact hh.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ ↦ le_max_right _ _))

theorem off_diagonal (hn : threshold ≤ N) (he : Even N) :
    Close84.limit N + unused N - burden N +
      18 * ((3439258:ℝ)/10^12 * H N) <
    18 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ) - (deep N).card / 2) := by
  have hu : ((upperRows N).card:ℝ) ≤ (OffDiagonal.count N:ℝ) := by exact_mod_cast upper_le N
  linarith only [direct hn he,credit_lower N,hu]

#print axioms off_diagonal

end Article169.A85N17
