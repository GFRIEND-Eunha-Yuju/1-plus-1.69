import Route60.Pool60
import Route60.Q18

/-! Recover the part of the rank debit missed by the two early-band prices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24576
open scoped Classical
namespace Article169.R64A16
open Finset Base59 Base60 Shift59 BM19 BQ18
open private Article169.BQ18.no_excess from Route60.Q18
open private Article169.Direct60.width from Route60.Direct60
variable {N p j : ℕ}

/-- The two payments already credited in the numerical window. -/
def paid (N p : ℕ) : ℝ :=
  0.16 * (Base60.b N p : ℝ) + 0.015 * ((Direct60.bandHits N p 1).card : ℝ)

private theorem first_sub (N p : ℕ) : Direct60.bandHits N p 1 ⊆ off N p := by
  intro q hq
  obtain ⟨ha,hd⟩ := mem_filter.mp hq
  obtain ⟨hr,hl⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr,by omega⟩,?_⟩,hd⟩
  intro h
  have ht := (mem_filter.mp h).2
  omega

private theorem paid_le (hp : p ∈ Base59.single N) :
    paid N p ≤ ∑ q ∈ rest N p, Base57.pay N q := by
  have hv := (mem_inter.mp (mem_filter.mp hp).1).1
  have h : 0.015 * ((Direct60.bandHits N p 1).card : ℝ) ≤
      ∑ q ∈ off N p, (0.1345 - V04.size N q) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun _ hq => Article169.Direct60.width hq).trans
      (sum_le_sum_of_subset_of_nonneg (first_sub N p)
        fun _ hq _ => sub_nonneg.mpr (BQ03.off_size hq).le)
  rw [paid, BQ01.card hv]
  refine (add_le_add le_rfl h).trans ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (BQ03.off_subset_rest hv)
    fun _ _ _ => le_max_left _ _)
  refine sum_le_sum fun q _ => ?_
  rw [← add_sub_assoc, show (0.16:ℝ) + 0.1345 = 0.2945 by norm_num]
  exact le_max_right _ _

/-- Size-only saving beyond the two prices. No positive-weight filter,
no excess sum and no knowledge of the individual later prime factors. -/
def saving (N p : ℕ) : ℝ :=
  max 0 (0.2945 * (((N-p).primeFactorsList.length : ℝ) - 1) +
    BN19.anchorSum N p - V04.size N (N-p) - paid N p)

theorem saving_le (hp : p ∈ Base59.single N) :
    paid N p + saving N p ≤ ∑ q ∈ rest N p, Base57.pay N q := by
  rw [saving]
  have hs := BQ18.exponents hp
  have h : (∑ q ∈ rest N p, (0.2945 - V04.size N q)) ≤
      ∑ q ∈ rest N p, Base57.pay N q := sum_le_sum fun _ _ => le_max_right _ _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  rw [← hs.1, Nat.cast_add, Nat.cast_one]
  have hm := max_le (sub_nonneg.mpr (paid_le hp))
    (show 0.2945 * (((rest N p).card : ℝ) + 1 - 1) +
      BN19.anchorSum N p - V04.size N (N-p) - paid N p ≤
        (∑ q ∈ rest N p, Base57.pay N q) - paid N p by
      linarith only [h, hs.2.1])
  linarith only [hm]

def recovery (N : ℕ) : ℝ := ∑ j ∈ Icc 5 9, ∑ p ∈ row N j, saving N p

theorem recovery_le (N : ℕ) :
    0.16 * hitsOne N + 0.015 * Direct60.first N + recovery N ≤ debit N := by
  have hs : recovery N ≤ ∑ p ∈ Base59.single N, saving N p := by
    unfold recovery BQ18.row
    rw [sum_fiberwise_eq_sum_filter (g := fun p => (N-p).primeFactorsList.length)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => le_max_left _ _
  refine (add_le_add le_rfl hs).trans ?_
  rw [hitsOne, Direct60.first, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun _ hp => saving_le hp

theorem size_window (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) +
      recovery N < 1.119714451217875 * H N := by
  linarith only [recovery_le N, Direct60.off_weight hn he hb,
    Direct60.first_floor hn he hb, BQ10.lower hn he hb, BQ09.upper_sharp hn,
    Window59.upper hn he hb]

theorem obstruction (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : (D b170 N : ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) + recovery N <
      0.386557238747875 * H N := by
  linarith only [size_window hn he hb, (Window60.obstruction hn he hb h).1]

/-- Use the pair moment to charge at most one hit per complement for free. -/
private theorem paid_pair (hp : p ∈ Base59.single N) :
    paid N p ≤ 0.175 + 0.175 * ((Base60.b N p).choose 2 : ℝ) := by
  have hf : ((Direct60.bandHits N p 1).card : ℝ) ≤ (Base60.b N p : ℝ) := by
    rw [BQ01.card (mem_inter.mp (mem_filter.mp hp).1).1]
    exact Nat.cast_le.mpr (card_le_card (first_sub N p))
  have h : ∀ k : ℕ, k ≤ 1 + k.choose 2 := by
    intro k
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      omega
  have hc : (Base60.b N p : ℝ) ≤ 1 + ((Base60.b N p).choose 2 : ℝ) := by
    exact_mod_cast h (Base60.b N p)
  unfold paid
  linarith only [hf,hc]

/-- Coefficient per point equals 0.0900322019... + 0.2945*(j-5)
plus the average deficit of the total exponent in this row. -/
def rankCost (N j : ℕ) : ℝ :=
  (0.2945 * ((j : ℝ) - 1) + 100/1149 - 0.175) * ((row N j).card : ℝ) -
    ∑ p ∈ row N j, V04.size N (N-p)

theorem row_cost (N j : ℕ) :
    rankCost N j ≤ (∑ p ∈ row N j, saving N p) +
      0.175 * ∑ p ∈ row N j, ((Base60.b N p).choose 2 : ℝ) := by
  rw [rankCost, mul_comm _ ((row N j).card : ℝ), ← nsmul_eq_mul, ← sum_const,
    ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hs,hj⟩ := mem_filter.mp hp
  unfold saving
  rw [hj]
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  linarith only [(anchor_range hs).1, paid_pair hs]

theorem rank_window (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) +
      (∑ j ∈ Icc 5 9, rankCost N j) < 1.14416308569335 * H N := by
  have h := sum_le_sum (s := Icc 5 9) (fun j _ => row_cost N j)
  rw [sum_add_distrib, ← mul_sum, ← recovery] at h
  have hc : (∑ j ∈ Icc 5 9, ∑ p ∈ row N j, ((Base60.b N p).choose 2 : ℝ)) ≤
      0.139706482717 * H N := by
    unfold row
    rw [sum_fiberwise_eq_sum_filter (g := fun p => (N-p).primeFactorsList.length)]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => Nat.cast_nonneg _) (Direct60.collisions hn he hb)
  linarith only [h, hc, size_window hn he hb]

theorem rank_obstruction (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : (D b170 N : ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) +
      (∑ j ∈ Icc 5 9, rankCost N j) < 0.41100587322335 * H N := by
  linarith only [rank_window hn he hb, (Window60.obstruction hn he hb h).1]

/-- Intersect the total-exponent cap with the local two-band cap. -/
theorem rank_cap (hp : p ∈ row N j) :
    boosted N p + 0.2945 ≤ min
      (V04.size N (N-p) - 0.7055 - 0.2945 * ((j:ℝ) - 5))
      (0.4725 + BN19.anchorSum N p - paid N p) := by
  refine le_min ?_ ?_
  · rw [rank_weight hp, BQ18.gap]
    linarith only [BP19.excess_nonneg N p]
  · rw [side_weight (mem_filter.mp hp).1]
    exact sub_le_sub_left (paid_le (mem_filter.mp hp).1) _

/-- Two free sides leave at most two deductions of 0.1895 each. -/
private theorem two_free (hp : p ∈ row N 5) {q r : ℕ}
    (hq : q ∈ rest N p) (hr : r ∈ (rest N p).erase q)
    (hu : 0.2945 < V04.size N q) (hv : 0.2945 < V04.size N r) :
    0 < boosted N p + 0.2945 := by
  obtain ⟨hs,hj⟩ := mem_filter.mp hp
  have hk := (exponents hs).1
  have hc : (((rest N p).erase q).erase r).card = 2 := by
    rw [card_erase_of_mem hr, card_erase_of_mem hq]
    omega
  have hl : (∑ t ∈ ((rest N p).erase q).erase r, max 0 (0.2945 - V04.size N t)) ≤
      ∑ _t ∈ ((rest N p).erase q).erase r, (0.1895:ℝ) :=
    sum_le_sum fun _ ht => side_cap hs (mem_of_mem_erase (mem_of_mem_erase ht))
  rw [sum_const, nsmul_eq_mul, hc, Nat.cast_ofNat] at hl
  rw [side_weight hs, ← add_sum_erase _ _ hq, ← add_sum_erase _ _ hr,
    max_eq_left (sub_nonpos.mpr hu.le), max_eq_left (sub_nonpos.mpr hv.le)]
  linarith only [hl, (anchor_range hs).1]

/-- Exact rank-five sign without a sum of positive parts. It suffices to
check the total size and the size left after deleting the largest side. -/
theorem five_sign (hp : p ∈ row N 5) :
    0 < boosted N p + 0.2945 ↔
      0.7055 < V04.size N (N-p) ∧
      ∀ q ∈ rest N p, 0.411 + V04.size N q < V04.size N (N-p) := by
  have hs := (mem_filter.mp hp).1
  have hw := rank_weight hp
  rw [BQ18.gap, Nat.cast_ofNat] at hw
  constructor
  · intro h
    refine ⟨by linarith only [h, hw, BP19.excess_nonneg N p], fun q hq => ?_⟩
    have he : V04.size N q - 0.2945 ≤ BP19.excess N p :=
      (le_max_right _ _).trans
        (single_le_sum (f := fun r => max 0 (V04.size N r - 0.2945))
          (fun _ _ => le_max_left _ _) (mem_sdiff.mp hq).1)
    linarith only [hw,h,he]
  rintro ⟨ht,hl⟩
  by_cases hf : ∀ q ∈ rest N p, V04.size N q ≤ 0.2945
  · linarith only [hw, ht, Article169.BQ18.no_excess hf]
  push Not at hf
  obtain ⟨q,hq,hu⟩ := hf
  by_cases hg : ∀ r ∈ (rest N p).erase q, V04.size N r ≤ 0.2945
  · have he : BP19.excess N p = V04.size N q - 0.2945 := by
      rw [BP19.excess, sum_eq_single_of_mem q (mem_sdiff.mp hq).1,
        max_eq_right (sub_nonneg.mpr hu.le)]
      intro r hr hn
      refine max_eq_left (sub_nonpos.mpr ?_)
      by_cases ha : r ∈ Anchor57.start N p
      · exact (BM19.start_size ha).2.le.trans (by norm_num)
      exact hg r (mem_erase.mpr ⟨hn, mem_sdiff.mpr ⟨hr,ha⟩⟩)
    linarith only [hw,he,hl q hq]
  push Not at hg
  obtain ⟨r,hr,hv⟩ := hg
  exact two_free hp hq hr hu hv

def five (N : ℕ) := (row N 5).filter fun p =>
  0.7055 < V04.size N (N-p) ∧
    ∀ q ∈ rest N p, 0.411 + V04.size N q < V04.size N (N-p)

theorem five_hits (hp : p ∈ five N) : Base60.b N p ≤ 3 := by
  obtain ⟨hr,hg⟩ := mem_filter.mp hp
  have h := (five_sign hr).mpr hg
  have hc := (le_min_iff.mp (rank_cap hr)).2
  by_contra! hn
  have hb : (4:ℝ) ≤ Base60.b N p := by exact_mod_cast hn
  unfold paid at hc
  linarith only [h,hc,hb,(anchor_range (mem_filter.mp hr).1).2,
    Nat.cast_nonneg (α := ℝ) (Direct60.bandHits N p 1).card]

def fiveCost (N : ℕ) : ℝ := ∑ p ∈ five N,
  min (V04.size N (N-p) - 0.7055) (0.4725 + BN19.anchorSum N p - paid N p)

theorem five_upper (N : ℕ) :
    (∑ p ∈ row N 5, (boosted N p + 0.2945)) ≤ fiveCost N := by
  rw [fiveCost, five, sum_filter]
  refine sum_le_sum fun p hp => ?_
  have h := rank_cap hp
  rw [Nat.cast_ofNat, sub_self, mul_zero, sub_zero] at h
  split
  · exact h
  · exact le_of_not_gt (fun hpos => ‹¬ _› ((five_sign hp).mp hpos))

/-- Only the restricted fifth row remains beyond the two low rows.
Rows 6 to 9 can be dropped, or retained as a size-only credit. -/
theorem signed_reduction (N : ℕ) :
    shiftedNet N 0.2945 + clipped N 4 + 0.2945 * beyond N +
      (∑ j ∈ Icc 6 9, ∑ p ∈ row N j, (1 - V04.size N (N-p))) ≤
      expense N 3 + expense N 4 + fiveCost N := by
  have h := truncation_eq N
  rw [tail_counts] at h
  have hc : (∑ j ∈ Icc 6 9, ∑ p ∈ row N j, (1 - V04.size N (N-p))) ≤
      ∑ j ∈ Icc 6 9, ∑ p ∈ row N j, BQ18.gap N p :=
    sum_le_sum fun _ _ => sum_le_sum fun p _ =>
      le_add_of_nonneg_right (BP19.excess_nonneg N p)
  linarith only [h,hc,row_balance N 5,five_upper N]

/-- Cancellation by counts only: a seventh factor pays for one surviving
fifth row, an eighth pays for two and a ninth pays for three. -/
theorem drop_five (N : ℕ) (h : ((five N).card : ℝ) ≤ beyond N) :
    shiftedNet N 0.2945 ≤ expense N 3 + expense N 4 := by
  have hc : fiveCost N ≤ 0.2945 * ((five N).card : ℝ) := by
    rw [fiveCost, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => min_le_of_left_le ?_
    have ht := BP19.size_lt_one (mem_filter.mp (mem_filter.mp hp).1).1
    linarith only [ht]
  have hd : 0 ≤ ∑ j ∈ Icc 6 9, ∑ p ∈ row N j, (1 - V04.size N (N-p)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ hp =>
      sub_nonneg.mpr (BP19.size_lt_one (mem_filter.mp hp).1).le
  linarith only [signed_reduction N, clipped_nonneg N 4, hd, hc, h]

/-- A sufficient condition expressed in the short count, five row counts
and their total logarithmic sizes. -/
theorem count_of_sizes (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hr : 0.41100587322335 * H N ≤
      (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) +
        ∑ j ∈ Icc 5 9, rankCost N j) :
    (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) :=
  lt_of_not_ge fun h => (rank_obstruction hn he hb h).not_ge hr

#print axioms Article169.R64A16.count_of_sizes
#print axioms Article169.R64A16.drop_five
#print axioms Article169.R64A16.size_window
#print axioms Article169.R64A16.obstruction
#print axioms Article169.R64A16.rank_window
#print axioms Article169.R64A16.rank_obstruction
#print axioms Article169.R64A16.rank_cap
#print axioms Article169.R64A16.five_sign
#print axioms Article169.R64A16.five_hits
#print axioms Article169.R64A16.signed_reduction
end Article169.R64A16
