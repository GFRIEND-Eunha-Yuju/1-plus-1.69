import Close78
import A78N17

/-! Reserve extra pair contributions in the signed ledger before pricing
the high rows. The combinatorial decomposition is adapted from Tail74Base
and Tail74. The additional reserve uses integer units of 10^(-7).
We subtract exactly the same quantity from the available lower bound
and the upper bill. The gain comes from pricing the difference before
estimating any pair counts. The window and early triple errors are
separated as in A78N06. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 190000000
open scoped Classical
namespace Article169.A79N06
namespace Reserve
open Finset Sift Tables Book52 Charge55
open private Article169.BE09.coeff Article169.BE09.part Article169.BE09.double
  Article169.BE09.nonneg from Route56.E09
open private Article169.BN16.floor_cost Article169.BN16.length_le from Route58.N16
open private Article169.BP16.pair Article169.BP16.mix Article169.BP16.one Article169.BP16.two
  Article169.BP16.pen Article169.BP16.cap Article169.BP16.cut Article169.BP16.split2
  Article169.BP16.split3 Article169.BP16.late Article169.BP16.exact_score
  Article169.BP16.decomp from Route59.P16
variable {N p : ℕ}

local notation "cf" => Article169.BE09.coeff
local notation "P" => Article169.BE09.part

private def hit (k : ℤ) (a : List ℕ) (v : List ℕ) := if v = a then k else 0
def extra (v : List ℕ) : ℤ :=
  hit 9783599 [0,8] v +
  hit 9783599 [0,9] v +
  hit 7956720 [0,10] v +
  hit 7956720 [0,11] v +
  hit 10163717 [1,6] v +
  hit 18907822 [1,7] v +
  hit 9783599 [1,8] v +
  hit 9783599 [1,9] v +
  hit 7956720 [1,10] v +
  hit 7956720 [1,11] v +
  hit 939082 [2,6] v +
  hit 4146629 [2,7] v +
  hit 9783599 [2,8] v +
  hit 9783599 [2,9] v +
  hit 7956720 [2,10] v +
  hit 7956720 [2,11] v +
  hit 7899341 [3,6] v +
  hit 1788071 [4,5] v +
  hit 14150078 [4,6] v +
  hit 15522901 [5,5] v +
  hit 19295210 [5,6] v +
  hit 12662970 [6,6] v
def hold (v : List ℕ) := Tail74.hold v + extra v
private def leftPair (v : List ℕ) := Article169.BP16.pair v - hold v
local notation "pair" => leftPair
local notation "mix" => Article169.BP16.mix
private def single (u y : List ℕ) := mix pair 1 u y + mix cf 2 u y
local notation "one" => single
local notation "pen" => Article169.BP16.pen
def tailCap (u : List ℕ) : ℤ := ↑(max 2 ((1148 - (u.map X08.pr).sum) / 154))
local notation "cap" => tailCap
private def tailPair (u y : List ℕ) :=
  pair y + mix cf 1 u y - (cap u - 2) * pen y
local notation "two" => tailPair

open private Article169.BQ16.hits from Route60.Q16


open Tail74 (gain)
private def target (u : List ℕ) := gain u.length (u.count 0) (u.count 1) (u.count 2)

private def base (u : List ℕ) :=
  P pair 2 u + P cf 3 u + P cf 4 u - target u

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
    (u.map X08.pr).sum ≤ 1148 → valid u

instance (n : ℕ) : Decidable (check n) := by unfold check; infer_instance

-- The allocation of the new surplus follows BP16.tail_bound; the two-label term uses tailCap.
private theorem tail_bound (u t : List ℕ) (hu : valid u) (hs : t.Pairwise (· ≤ ·))
    (hi : ∀ i ∈ t, 3 ≤ i ∧ i < 16) (hl : (t.length : ℤ) ≤ cap u)
    (hw : (u.map X08.pr).sum + (t.map X08.pr).sum ≤ 1148) :
    0 ≤ base u + P (one u) 1 t + P (two u) 2 t := by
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

private theorem combine (u t : List ℕ) (hu : valid u) (hs : t.Pairwise (· ≤ ·))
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
  have h := tail_bound u t hu hs hi hl hw
  have ha : P (one u) 1 t = P (mix pair 1 u) 1 t + P (mix cf 2 u) 1 t := by
    unfold single
    simp only [Article169.BE09.part, List.sum_map_add]
  have hb : P (two u) 2 t = P pair 2 t + P (mix cf 1 u) 2 t - (cap u - 2) * P pen 2 t := by
    unfold tailPair
    simp only [Article169.BE09.part, sub_eq_add_neg, ← neg_mul, List.sum_map_add,
      List.sum_map_mul_left]
  rw [ha,hb,base] at h
  rw [Article169.BP16.split2, Article169.BP16.split3]
  linarith only [h,hq,Article169.BP16.late t (fun i h ↦ (hi i h).1),mul_le_mul_of_nonneg_right hl hp]
private theorem cert0 : check 0 := by decide +kernel
private theorem cert1 : check 1 := by decide +kernel
private theorem cert2 : check 2 := by decide +kernel
private theorem cert3 : check 3 := by decide +kernel
private theorem cert4 : check 4 := by decide +kernel
private theorem cert5 : check 5 := by decide +kernel
private theorem cert6 : check 6 := by decide +kernel
private theorem cert7 : check 7 := by decide +kernel
private theorem cert8 : check 8 := by decide +kernel
private theorem cert9 : check 9 := by decide +kernel
private theorem cert10 : check 10 := by decide +kernel
private theorem cert11 : check 11 := by decide +kernel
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


/-- A survivor pays the old early moments, the old reserve and 22 extra
pair charges. Equal labels correspond to distinct positions. -/
theorem point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) + P hold 2 s ≤ BP16.credit s := by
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
  generalize V20.low N (N-p) = s at hl hc hs hi ⊢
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
  have ha := combine u t hv (hs.sublist (List.sublist_append_right u t))
    (fun i h ↦ ⟨ht i h, hi i (List.mem_append_right _ h)⟩) hb (by omega)
  rw [BP16.credit,Article169.BP16.exact_score _ hi]
  have hp : P leftPair 2 (u ++ t) =
      P Article169.BP16.pair 2 (u ++ t) - P hold 2 (u ++ t) := by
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


/-- Contributions formerly paid as mixed and middle pairs. -/
def mixedPart (N : ℕ) : ℝ :=
  0.9783599 * BQ16.cross N 0 8 +
  0.9783599 * BQ16.cross N 0 9 +
  0.795672 * BQ16.cross N 0 10 +
  0.795672 * BQ16.cross N 0 11 +
  1.0163717 * BQ16.cross N 1 6 +
  1.8907822 * BQ16.cross N 1 7 +
  0.9783599 * BQ16.cross N 1 8 +
  0.9783599 * BQ16.cross N 1 9 +
  0.795672 * BQ16.cross N 1 10 +
  0.795672 * BQ16.cross N 1 11 +
  0.0939082 * BQ16.cross N 2 6 +
  0.4146629 * BQ16.cross N 2 7 +
  0.9783599 * BQ16.cross N 2 8 +
  0.9783599 * BQ16.cross N 2 9 +
  0.795672 * BQ16.cross N 2 10 +
  0.795672 * BQ16.cross N 2 11

def middlePart (N : ℕ) : ℝ :=
  0.7899341 * BQ16.cross N 3 6 +
  0.1788071 * BQ16.cross N 4 5 +
  1.4150078 * BQ16.cross N 4 6 +
  1.5522901 * BQ16.diag N 5 +
  1.929521 * BQ16.cross N 5 6 +
  1.266297 * BQ16.diag N 6

def returned (N : ℕ) := mixedPart N + middlePart N

private theorem sum_hit (k : ℤ) (a : List ℕ) (vs : List (List ℕ)) :
    (vs.map (hit k a)).sum = k * (vs.count a : ℤ) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.count_cons]
    by_cases h : v = a <;> simp [hit,beq_iff_eq,h]; ring

private theorem extra_eq (N : ℕ) :
    returned N = ∑ p ∈ V20.survivors N,
      (Article169.BE09.part extra 2 (V20.low N (N-p)):ℝ) / 10^7 := by
  unfold returned mixedPart middlePart
  simp only [BQ16.cross,BQ16.diag,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have pc (i j : ℕ) (h : i < j) (hj : j < 16) :
      ((V20.low N (N-p)).sublistsLen 2).count [i,j] =
        BQ16.countAt N p i * BQ16.countAt N p j := by
    rw [← J01a.count_queries_pair_eq_sublistsLen _ (h.trans hj) hj,
      J01a.count_queries_pair _ hs h hj,BQ16.countAt,BQ16.countAt,
      BN01.band_card hp (h.trans hj),BN01.band_card hp hj]
  have dc (i : ℕ) (hi : i < 16) :
      ((V20.low N (N-p)).sublistsLen 2).count [i,i] =
        (BQ16.countAt N p i).choose 2 := by
    rw [← J01a.count_queries_pair_eq_sublistsLen _ hi hi,
      J01a.count_queries_diagonal _ hi,BQ16.countAt,BN01.band_card hp hi]
  unfold Article169.BE09.part extra
  simp only [List.sum_map_add,sum_hit,
    pc 0 8 (by decide) (by decide),
    pc 0 9 (by decide) (by decide),
    pc 0 10 (by decide) (by decide),
    pc 0 11 (by decide) (by decide),
    pc 1 6 (by decide) (by decide),
    pc 1 7 (by decide) (by decide),
    pc 1 8 (by decide) (by decide),
    pc 1 9 (by decide) (by decide),
    pc 1 10 (by decide) (by decide),
    pc 1 11 (by decide) (by decide),
    pc 2 6 (by decide) (by decide),
    pc 2 7 (by decide) (by decide),
    pc 2 8 (by decide) (by decide),
    pc 2 9 (by decide) (by decide),
    pc 2 10 (by decide) (by decide),
    pc 2 11 (by decide) (by decide),
    pc 3 6 (by decide) (by decide),
    pc 4 5 (by decide) (by decide),
    pc 4 6 (by decide) (by decide),
    dc 5 (by decide),
    pc 5 6 (by decide) (by decide),
    dc 6 (by decide)]
  push_cast
  ring

private theorem balance (hn : threshold ≤ N) :
    Tail74.reserve N + returned N = ∑ p ∈ V20.survivors N,
      (Article169.BE09.part hold 2 (V20.low N (N-p)):ℝ) / 10^7 := by
  rw [Tail74.reserve_eq hn,extra_eq,← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold Article169.BE09.part hold
  rw [List.sum_map_add,Int.cast_add,add_div]

open BQ16

open Fine66

theorem moments (hn : threshold ≤ N) :
    16.9811322 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.8540880 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      4.7094340 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      4.7105121 * BQ14.sideTriples N - 30.4738637 * Base58.triples N -
      2.1347711 * tri N 0 1 - 12.4425897 * tri N 1 0 -
      5.1283021 * cube N 1 - 1.1137466 * tri N 1 2 -
      4.2695411 * tri N 2 0 - 3.6026956 * tri N 2 1 + (Tail74.reserve N + returned N) ≤ BP16.refund N := by
  rw [balance hn]
  simp only [BQ16.diag,BQ16.cross,Base58.triples,tri,cube,BQ14.sideTriples,BP16.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  simp only [Base60.b, Base60.h, Base60.a, countAt,BN01.card hn hp, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  have h := Int.cast_le (R := ℝ) |>.mpr (point hp)
  dsimp only [Tail74.gain] at h
  push_cast at h
  linarith only [h]

end Reserve

open Filter Finset Real Sift Thin Tables Angle Pricing Charge55 GoldbachBelowTwo.Sieve BQ16
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr single_price)
variable {N i j p q : ℕ} {t : Finset ℕ}
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject
  Article169.BQ16.acts from Route60.Q16
open private Article169.B76N06.pr Article169.B76N06.cross_eq Article169.B76N06.fits
  Article169.B76N06.support Article169.B76N06.hd Article169.B76N06.mixed_eq
  Article169.B76N06.coeff Article169.B76N06.mulFee Article169.B76N06.prices
  Article169.B76N06.fee Article169.B76N06.unitsDue
  Article169.B76N06.point from B76N06
open private Article169.BQ12.counts from Route60.Q12
open private Article169.BQ12.single Article169.BQ12.labels
  Article169.BQ12.incl from Route60.Q12
open R66A20

open private Article169.R66A20.label from R66A20
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.fee
  Article169.Next75A17.price00 Article169.Next75A17.full Article169.Next75A17.price_loss
  from Next75A17
open private Article169.A77N17.new04 Article169.A77N17.new05 Article169.A77N17.new06
  Article169.A77N17.new07 Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22
  Article169.A77N17.root_lower from A77N17

open A78N06 (common pairSaving splitSaving oneErr room upperSaving rankSaving saving
  saving_nonneg tripleSlack pairSaving_lower)
open private Article169.A78N06.block_cross Article169.A78N06.fee_nonneg Article169.A78N06.one_nn
  Article169.A78N06.local_pool Article169.A78N06.singleton_cost Article169.A78N06.prefix_le
  Article169.A78N06.log_upper Article169.A78N06.reprice Article169.A78N06.net from A78N06
private theorem shared (hn : threshold ≤ N) (he : Even N) :
    8.9391567900117044360978 * Article169.Next75A17.base N +
      (12.566663574649460335250102176 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      35.7946184 * (Next75A17.cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N +
      pairSaving N + 4.709434 * tripleSlack N + 21.0283466 * A78N17.plus00 N ≤
        Budget64.S N - common N - Reserve.returned N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * A78N17.plus00 N - Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    A78N17.price00 hn he
  unfold Next75A17.cap Budget64.S pairSaving tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  have hTail := Reserve.moments hn
  unfold Tail74.reserve at hTail
  unfold A78N06.common
  rw [← BQ07.identity hn,BQ16.mixed_eq,BQ16.sidePairs_eq,
    ← Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12),← Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 6 ∈ Ico 3 12),← Article169.A78N06.block_cross (by decide : 7 ∈ Ico 3 12)]
  linarith only [hTail,Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,h00,
    Article169.A78N06.fee_nonneg N 0,Article169.A78N06.fee_nonneg N 1,Article169.A78N06.fee_nonneg N 2,Article169.A78N06.fee_nonneg N 4,Article169.A78N06.fee_nonneg N 5,
    Article169.A78N06.fee_nonneg N 8,Article169.A78N06.fee_nonneg N 14,Article169.A78N06.fee_nonneg N 15,Article169.A78N06.fee_nonneg N 16,Article169.A78N06.fee_nonneg N 17,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    A78N17.root_lower hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.Next75A17.price_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    62.98560777484972261 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      35.7946184 * (Next75A17.cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N +
      pairSaving N + 4.709434 * tripleSlack N + 21.0283466 * A78N17.plus00 N ≤
        Budget64.S N - common N - Reserve.returned N := by
  have h := shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]
open B76N06

open private Article169.A77N06.boundQ Article169.A77N06.blocks Article169.A77N06.doubles
  Article169.A77N06.triples Article169.A77N06.separate Article169.A77N06.loss_mono
  Article169.A77N06.unique_cell Article169.A77N06.grid Article169.A77N06.fibers
  Article169.A77N06.cross_charge Article169.A77N06.support_dynamic Article169.A77N06.diag_charge
  Article169.A77N06.mid_charge Article169.A77N06.sectionLoss Article169.A77N06.middle_sum from A77N06


private def deduct (i j : ℕ) : ℚ :=
  if i < 3 then
    if j = 8 ∨ j = 9 then 0.9783599 else
    if j = 10 ∨ j = 11 then 0.795672 else
    if i = 1 ∧ j = 6 then 1.0163717 else
    if i = 1 ∧ j = 7 then 1.8907822 else
    if i = 2 ∧ j = 6 then 0.0939082 else
    if i = 2 ∧ j = 7 then 0.4146629 else 0
  else 0

private def net (i j : ℕ) := Article169.A78N06.net i j - deduct i j

private theorem reprice (N : ℕ) :
    (∑ p ∈ V20.survivors N, (Article169.B76N06.mulFee (word N p):ℝ) / 10^7) +
      1.146204 * Duo55.moments N + 0.3396227 * Base60.sidePairs N - common N -
      Reserve.mixedPart N =
        ∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (net i j:ℝ) * cross N i j := by
  have hd : (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (deduct i j:ℝ) * cross N i j) =
      Reserve.mixedPart N := by
    rw [show range 3 = ({0,1,2} : Finset ℕ) by decide,
      show Ico 3 12 = ({3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
    norm_num [sum_insert,deduct,Reserve.mixedPart]
    ring
  simp only [net,Rat.cast_sub,sub_mul,sum_sub_distrib]
  rw [hd, Article169.A78N06.reprice]

private theorem mixed (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (net i j:ℝ) * cross N i j) ≤
      2.67928366484805 * H N + 2.6436559 * Article169.A77N06.loss N (Article169.A77N06.doubles N) := by
  have h : (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, net i j * Article169.A77N06.boundQ i j) ≤
      2.67928366484805 := by decide +kernel
  have cap : ∀ i ∈ range 3, ∀ j ∈ Ico 3 12, 0 ≤ net i j ∧ net i j ≤ 2.6436559 := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h1
  have h2 : Article169.A77N06.loss N (Article169.A77N06.blocks N) ≤ Article169.A77N06.loss N (Article169.A77N06.doubles N) := Article169.A77N06.loss_mono subset_union_left
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h1 (P13.hpos (above hn)).le)
    (mul_le_mul_of_nonneg_left h2 (by norm_num)))
  unfold Article169.A77N06.loss Article169.A77N06.blocks
  rw [sum_biUnion (Article169.A77N06.unique_cell N),Article169.A77N06.grid,sum_product]
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
  have hc := (Rat.cast_le (K := ℝ)).mpr (cap i hi j hj).2
  push_cast at hc
  have hh := mul_le_mul_of_nonneg_left (Article169.A77N06.cross_charge hn he hi hj)
    (show 0 ≤ (net i j:ℝ) by exact_mod_cast (cap i hi j hj).1)
  have hx := mul_le_mul_of_nonneg_right hc (show 0 ≤ ∑ t ∈ Article169.BQ16.keys N i j,
    BG17.err N t from sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [mul_add,← mul_assoc] at hh
  exact hh.trans (add_le_add le_rfl (by rw [← mul_sum]; exact hx))

/-- Actual non-triple discrepancy bill. The four cells 36, 46, 56 and 66
are entirely paid from the pointwise reserve. -/
def pricedErr (N : ℕ) : ℝ :=
  1.8113205 * oneErr N + 2.6436559 * A77N06.loss N (Article169.A77N06.doubles N) +
  3.7493065 * Article169.A77N06.sectionLoss N 3 3 +
  2.7435480 * Article169.A77N06.sectionLoss N 3 4 +
  1.5291065 * Article169.A77N06.sectionLoss N 3 5 +
  2.8604310 * Article169.A77N06.sectionLoss N 4 4 +
  1.7487794 * Article169.A77N06.sectionLoss N 4 5 +
  1.1350924 * Article169.A77N06.sectionLoss N 5 5

def rowCredit (N : ℕ) := 3.7493065 * room N - pricedErr N

theorem rowCredit_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ rowCredit N := by
  have hs (i j : ℕ) : 0 ≤ Article169.A77N06.sectionLoss N i j := by
    unfold Article169.A77N06.sectionLoss Article169.A77N06.loss
    exact sum_nonneg fun _ _ ↦ abs_nonneg _
  have hd : 0 ≤ A77N06.loss N (Article169.A77N06.doubles N) := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold rowCredit pricedErr
  linarith only [Article169.A78N06.local_pool hn he,Article169.A77N06.middle_sum N,
    Article169.A78N06.one_nn N,hd,hs 3 3,hs 3 4,hs 3 5,hs 3 6,hs 4 4,hs 4 5,hs 4 6,
    hs 5 5,hs 5 6,hs 6 6]

theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, due N p) - common N - Reserve.returned N + 1.5849056 * oneErr N + (upperSaving N + rowCredit N) ≤
      5.387570359602153626393 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  have eq : (∑ p ∈ V20.survivors N, due N p) = tariff Article169.B76N06.prices (10^7) N +
      (∑ p ∈ V20.survivors N, Article169.BQ12.single (Article169.B76N06.fee ∘ BG12.bin) (Article169.BQ12.labels N p)) +
        1.146204 * Duo55.moments N + 0.3396227 * Base60.sidePairs N +
        (∑ p ∈ V20.survivors N, (Article169.B76N06.mulFee (word N p):ℝ) / 10^7) := by
    rw [← sum_price,Duo55.moments,Base60.sidePairs,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hh : Duo55.hits (word N p) = Base60.h N p := (Article169.BQ12.counts _).1
    have ha : (word N p).count 0 = Base60.a N p :=
      Article169.R66A20.label hp (by decide : 0 < 8)
    rw [due,Article169.B76N06.unitsDue,hh,ha]
    simp only [Base60.b,Base60.h,word,Article169.BQ12.single,Article169.BQ12.labels,
      List.map_map,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [eq]
  have h33 := Article169.A77N06.diag_charge hn he (by decide : 3 ∈ Ico 3 7)
    (B := 0.0318441432791) (by decide +kernel)
  have h34 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516254061) (by decide +kernel)
  have h35 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1112169099745) (by decide +kernel)
  have h36 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1244715089469) (by decide +kernel)
  have h44 := Article169.A77N06.diag_charge hn he (by decide : 4 ∈ Ico 3 7)
    (B := 0.0364166838088) (by decide +kernel)
  have h45 := Article169.A77N06.mid_charge hn he (by decide : 4 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1193395074008) (by decide +kernel)
  have h46 := Article169.A77N06.mid_charge hn he (by decide : 4 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1340894113131) (by decide +kernel)
  have h55 := Article169.A77N06.diag_charge hn he (by decide : 5 ∈ Ico 3 7)
    (B := 0.0981721468833) (by decide +kernel)
  have h56 := Article169.A77N06.mid_charge hn he (by decide : 5 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.2220103335908) (by decide +kernel)
  have h66 := Article169.A77N06.diag_charge hn he (by decide : 6 ∈ Ico 3 7)
    (B := 0.1267595576599) (by decide +kernel)
  push_cast at h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  have hn0 (i j : ℕ) : 0 ≤ Article169.A77N06.sectionLoss N i j := by
    unfold Article169.A77N06.sectionLoss Article169.A77N06.loss
    exact sum_nonneg fun _ _ ↦ abs_nonneg _
  have hd : 0 ≤ Article169.A77N06.loss N (Article169.A77N06.doubles N) := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm := mixed hn he
  rw [← reprice N] at hm
  have hu := Article169.A78N06.local_pool hn he
  unfold upperSaving tripleSlack rowCredit pricedErr room
  unfold room at hu
  norm_num [Reserve.returned,Reserve.middlePart,tariff,Article169.B76N06.prices]
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,hm,R66A10.scale hn he,
    Article169.A77N06.middle_sum N, hu,hd,Article169.A78N06.one_nn N,
    hn0 3 3,hn0 3 4,hn0 3 5,hn0 3 6,hn0 4 4,hn0 4 5,hn0 4 6,hn0 5 5,hn0 5 6,hn0 6 6,
     Article169.A78N06.singleton_cost hn he, P13.hpos (above hn)]
theorem ranks (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 5 8, reduced N (charge N) i) + refund N + rankSaving N +
      B76N06.unused N - common N - Reserve.returned N + 1.5849056 * oneErr N + (upperSaving N + rowCredit N) ≤
      5.387570359602153626393 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  have hs : rows N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  refine le_trans (add_le_add (add_le_add (sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl) le_rfl) le_rfl) (budget hn he)
  rw [← sum_sdiff hs,add_comm (∑ p ∈ V20.survivors N \ rows N, due N p)]
  refine add_le_add ?_ le_rfl
  unfold reduced
  rw [sum_fiberwise_eq_sum_filter (live N) (Ico 5 8) (fun p ↦ (N-p).primeFactorsList.length)
    (fun p ↦ max (W N (N-p) - pay (charge N) (N-p)) 0)]
  change (∑ p ∈ rows N, U20.residual N (N-p)) + refund N + rankSaving N ≤ _
  rw [refund,rankSaving,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← add_assoc (U20.residual N (N-p)),V17.residual_add_min,add_sub_cancel]

theorem high (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + B76N06.credits N - common N - Reserve.returned N + (upperSaving N + rowCredit N) + rankSaving N ≤
      6.734568826372153626393 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total,← hv,← sum_Ico_consecutive _ (by decide : 3 ≤ (5:ℕ)) (by decide : 5 ≤ (8:ℕ))]
  unfold low Next75A10.low B76N06.credits
  linarith only [ranks hn he,R70A11.all_fees_local hn he,Article169.A78N06.prefix_le hn]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    Sharp54.bill N + B76N06.credits N - common N - Reserve.returned N + (upperSaving N + rowCredit N) + rankSaving N ≤ low N + 18 * (OffDiagonal.count N : ℝ) -
      J07a.credit N - V17.saving N + 6.734568826372153626393 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  unfold Sharp54.bill
  linarith only [high hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    62.98560777484972261 * (H N + 0.999999999999 * (H N / Real.log N)) +
      5.3207547 * Third58.refund N + 28.8436751 * pairErr N + 25.6738637 * singleErr N +
      40.504052400000405040524 * A77N10.windowErr N -
      18.00000000000018 * totalErr N - 22.504052400000405040524 * R70A12.markedErr N +
      pairSaving N + 4.709434 * tripleSlack N + splitSaving N + 21.0283466 * A78N17.plus00 N ≤
      Budget64.S N - common N - Reserve.returned N := by
  unfold splitSaving
  linarith only [directional hn he,A77N10.joint_error hn he,A77N10.partition N]

/-- Retain the R78 savings, the cellwise discrepancy credit, and the
favourable half of the (0,0) discrepancy. -/
theorem marked_local (hn : threshold ≤ N) (he : Even N) :
    23.620343705027568973607 * H N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N -
      Sieve76.marked N + Ledger77.refund N + A77N10.bonus N + A78N06.saving N + rowCredit N + 21.0283466 * A78N17.plus00 N < 18 * (Article169.D b170 N:ℝ) := by
  have h := bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  have ht := Ledger77.account hn
  unfold Pool76.bill at ht
  unfold A77N10.bonus Sieve76.marked A78N06.saving
  linarith only [joint hn he,A77N10.empty_local hn he,ht,h,P13.hpos (above hn),Article169.A78N06.log_upper hn]

/-- Keep the residual error at its cell prices and charge early triples separately. -/
theorem by_degree (hn : threshold ≤ N) (he : Even N) :
    23.620343705027568973607 * H N - 40.504052400000585040524 * totalErr N -
      pricedErr N - 5.0519545 * tripleErr N -
      Sieve76.marked N + Ledger77.refund N + A77N10.bonus N +
      1.146204 * pairErr N + 9.7613885 * tripleSlack N + splitSaving N + rankSaving N + 21.0283466 * A78N17.plus00 N <
        18 * (Article169.D b170 N:ℝ) := by
  have h := marked_local hn he
  unfold A78N06.saving upperSaving rowCredit room at h
  linarith only [h,pairSaving_lower N]

/-- Drop-in replacement for A78N06.marked, with the original marked
sum, the original refund, and the original bonus. -/
theorem marked (hn : threshold ≤ N) (he : Even N) :
    23.620343705027568973607 * H N - 45.556006900000635560069 * totalErr N -
      Sieve76.marked N + Ledger77.refund N + A77N10.bonus N < 18 * (Article169.D b170 N:ℝ) := by
  linarith only [marked_local hn he,saving_nonneg hn he,rowCredit_nonneg hn he,A78N17.plus_nonneg N,A77N10.partition N,A77N10.window_nonneg N,
    R70A12.marked_le N]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    23.620343705027568973606 * H N - Sieve76.marked N + Ledger77.refund N +
      A77N10.bonus N + A78N06.saving N + rowCredit N + 21.0283466 * A78N17.plus00 N < 18 * (Article169.D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [marked_local hn he,A77N10.partition N,A77N10.window_nonneg N,
    R70A12.marked_le N,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms Reserve.point
#print axioms Reserve.moments
#print axioms directional
#print axioms budget
#print axioms ranks
#print axioms high
#print axioms rowCredit_nonneg
#print axioms bill
#print axioms joint
#print axioms marked_local
#print axioms by_degree
#print axioms marked
#print axioms eventual
end Article169.A79N06
