import Fine66
import Route52.J01a
import Route52.J16a
import Route60.Q13
import Tail74Cert0
import Tail74Cert1
import Tail74Cert2
import Tail74Cert3
import Tail74Cert4
import Tail74Cert5
import Tail74Cert6
import Tail74Cert7
import Tail74Cert8
import Tail74Cert9
import Tail74Cert10
import Tail74Cert11

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Tail74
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
local notation "pair" => Article169.BP16.pair
local notation "mix" => Article169.BP16.mix
local notation "one" => Article169.BP16.one
local notation "two" => Article169.BP16.two
local notation "pen" => Article169.BP16.pen
local notation "cap" => Article169.BP16.cap

open private Article169.BQ16.hits from Route60.Q16


open private Article169.Tail74.target Article169.Tail74.leftPair from Tail74Base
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

/-- The reserved pair prices are disjoint from the signed lower bound. -/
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
  have hp : P Article169.Tail74.leftPair 2 (u ++ t) =
      P pair 2 (u ++ t) - P hold 2 (u ++ t) := by
    unfold Article169.BE09.part
    generalize (u ++ t).sublistsLen 2 = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,
          ih,Article169.Tail74.leftPair]
      ring
  rw [hp] at ha
  unfold Article169.Tail74.target at ha
  omega

open Anchor57

def reserve (N : ℕ) : ℝ := 1.8370622 * block N 4 + 4.2307288 * block N 5 +
    5.0943396 * block N 6 + 4.8490566 * block N 7

private theorem amount (vs : List (List ℕ)) :
    (vs.map hold).sum = 18370622 * (vs.count [0,4]:ℤ) +
      42307288 * (vs.count [0,5]:ℤ) + 50943396 * (vs.count [0,6]:ℤ) +
      48490566 * (vs.count [0,7]:ℤ) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,ih,hold,List.count_cons,List.count_cons,List.count_cons,
      List.count_cons]
    simp only [beq_iff_eq]
    split_ifs <;> push_cast <;> ring

/-- Count each reserved pair on the same survivors as the signed sum. -/
theorem reserve_eq (hn : threshold ≤ N) :
    reserve N = ∑ p ∈ V20.survivors N, (P hold 2 (V20.low N (N-p)) : ℝ) / 10^7 := by
  rw [reserve, BQ13.block_hits N (by decide : 4 ≠ 0), BQ13.block_hits N (by decide : 5 ≠ 0),
    BQ13.block_hits N (by decide : 6 ≠ 0), BQ13.block_hits N (by decide : 7 ≠ 0)]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have pair_count (j : ℕ) (hj : 0 < j) (hl : j < 16) :
      ((V20.low N (N-p)).sublistsLen 2).count [0,j] =
        (V20.low N (N-p)).count 0 * (V20.low N (N-p)).count j := by
    rw [← J01a.count_queries_pair_eq_sublistsLen _ (by decide : 0 < 16) hl,
      J16a.count_pair hs hj hl]
  rw [Article169.BE09.part, amount, Base60.a, BN01.card hn hp]
  simp only [pair_count 4 (by decide) (by decide), pair_count 5 (by decide) (by decide),
    pair_count 6 (by decide) (by decide), pair_count 7 (by decide) (by decide),
    BN01.band_card hp (by decide : 4 < 16), BN01.band_card hp (by decide : 5 < 16),
    BN01.band_card hp (by decide : 6 < 16), BN01.band_card hp (by decide : 7 < 16)]
  push_cast
  ring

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
      4.2695411 * tri N 2 0 - 3.6026956 * tri N 2 1 + reserve N ≤ BP16.refund N := by
  rw [reserve_eq hn]
  simp only [BQ16.diag,BQ16.cross,Base58.triples,tri,cube,BQ14.sideTriples,BP16.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  simp only [Base60.b, Base60.h, Base60.a, countAt,BN01.card hn hp, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  have h := Int.cast_le (R := ℝ) |>.mpr (Tail74.point hp)
  dsimp only [Tail74.gain] at h
  push_cast at h
  linarith only [h]

#print axioms point
#print axioms moments
end Article169.Tail74
