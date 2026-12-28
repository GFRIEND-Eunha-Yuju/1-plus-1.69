import Cover94

/-! An L1 condition involving the upper sieve on nonprime remainders.
The sign set is chosen after evaluating the costs. This avoids multiplying
the distribution error by the number of individual first primes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Deviation94
open Real Finset Annulus94
open A88N05 (region survivors)
open A90N09.Joint (mass)
open Clip94 (score choose kept)
open Extent94 (box)
open C86N05 (rem)
variable {N : ℕ}

def main (N : ℕ) := mass N * (box N).card
def delta (N r : ℕ) :=
  mass N * (region {r} (tall N) N).card - cost N true (region {r} (tall N) N)
def deviation (N : ℕ) := ∑ r ∈ small N, |delta N r|
def extra (N : ℕ) := Clip94.total N / 2 + ((A93N10.hits N).card:ℝ)

theorem extra_nn (N : ℕ) : 0 ≤ extra N := by
  have hk (S T : Finset ℕ) : 0 ≤ kept N S T :=
    sum_nonneg fun _ _ ↦ le_max_left _ _
  exact add_nonneg (div_nonneg (add_nonneg (hk _ _) (hk _ _)) (by norm_num)) (Nat.cast_nonneg _)

theorem scale (hn : threshold ≤ N) :
    1.25270225388437821462 * H N < CN N / log N * (box N).card := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have h := mul_lt_mul_of_pos_left (Extent94.volume hn) (div_pos hc hl)
  refine lt_of_eq_of_lt ?_ h
  unfold H
  ring

theorem mass_floor (hn : threshold ≤ N) (he : Even N) :
    6.737513802802622037 * (CN N / log N) ≤ mass N := by
  rw [A93N19.decompose hn,← mul_div_assoc]
  exact (A93N19.base hn he).trans (le_add_of_nonneg_right (A93N19.extra_nn hn he))

theorem main_floor (hn : threshold ≤ N) (he : Even N) :
    8.44009872634795276795 * H N < main N := by
  unfold main
  linarith only [mul_le_mul_of_nonneg_right (mass_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (box N).card),scale hn,P13.hpos (above hn)]

theorem tiny (hn : threshold ≤ N) (he : Even N) :
    0 ≤ epsilon N ∧ epsilon N * (box N).card ≤ 2e-40 * main N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hp : 0 ≤ CN N / log N := div_nonneg hc (log_natCast_nonneg N)
  unfold epsilon main
  rw [mul_div_assoc,← mul_assoc (2e-40:ℝ)]
  exact ⟨mul_nonneg (by norm_num) hp,mul_le_mul_of_nonneg_right
    (by linarith only [mass_floor hn he,hp]) (Nat.cast_nonneg _)⟩

theorem row_sum (N : ℕ) (S : Finset ℕ) :
    ∑ r ∈ S, delta N r =
      mass N * (region S (tall N) N).card - cost N true (region S (tall N) N) := by
  have ha : ∑ r ∈ S, ((region {r} (tall N) N).card:ℝ) = ((region S (tall N) N).card:ℝ) := by
    simpa using Clip94.fibers N S (tall N) (fun _ ↦ True) (fun _ ↦ 1)
  simp only [delta,cost,reject,sum_sub_distrib,← mul_sum,ha]
  rw [Clip94.fibers]

theorem above_main (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ small N, max 0 (-delta N r)) ≤
      epsilon N * (box N).card + H N / 10^241 := by
  let S := (small N).filter fun r ↦ 0 ≤ -delta N r
  have hs : S ⊆ small N := filter_subset _ _
  have ht : (∑ r ∈ small N, max 0 (-delta N r)) = ∑ r ∈ S, -delta N r := by
    unfold S
    rw [sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  rw [ht,sum_neg_distrib,row_sum]
  have hu := (abs_le.mp (upper_approx hn he (hs.trans (filter_subset _ _))
    ((Cover94.tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num)))).2
  have hc : 0 ≤ ∑ x ∈ survivors S (tall N) N, pay N true x := by
    refine sum_nonneg fun x hx ↦ ?_
    exact (B90N03.test_nn N x).trans (test_bounds hn (mem_filter.mp hx).1).2
  have hb : region S (tall N) N ⊆ box N :=
    filter_subset_filter _ (product_subset_product hs (Subset.refl _))
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hb)) (tiny hn he).1
  linarith only [h,hu,hc,Annulus94.exact N S (tall N) true]

theorem below_main (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ small N, max 0 (delta N r)) ≤
      kept N (small N) (tall N) + epsilon N * (box N).card := by
  have ha : ∑ r ∈ small N, ((region {r} (tall N) N).card:ℝ) = ((box N).card:ℝ) := by
    simpa [Extent94.box] using Clip94.fibers N (small N) (tall N) (fun _ ↦ True) (fun _ ↦ 1)
  unfold kept
  rw [← ha,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ ?_
  have hc : score N (tall N) true r ≤ choose N (tall N) r :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hd : 0 ≤ choose N (tall N) r := le_max_left _ _
  unfold score at hc
  simp only [price,ite_true] at hc
  unfold delta
  refine max_le (add_nonneg hd (mul_nonneg (tiny hn he).1 (Nat.cast_nonneg _))) ?_
  linarith only [hc]

theorem deviation_bound (hn : threshold ≤ N) (he : Even N) :
    deviation N + extra N < (D b170 N:ℝ) + 7e-40 * main N := by
  have h : deviation N = (∑ r ∈ small N, max 0 (delta N r)) +
      (∑ r ∈ small N, max 0 (-delta N r)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rcases le_total 0 (delta N r) with a|a
    · rw [abs_of_nonneg a,max_eq_right a,max_eq_left (neg_nonpos.mpr a),add_zero]
    · rw [abs_of_nonpos a,max_eq_left a,max_eq_right (neg_nonneg.mpr a),zero_add]
  have b := Cover94.bound hn he
  unfold Cover94.harvest at b
  unfold extra
  linarith only [h,b,above_main hn he,below_main hn he,(tiny hn he).2,main_floor hn he,P13.hpos (above hn)]

theorem failure (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    deviation N + extra N < 4.074902571061e-7 * main N := by
  linarith only [hd,deviation_bound hn he,main_floor hn he,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : 4.074902571061e-7 * main N ≤ deviation N + extra N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  exact lt_of_not_ge fun hd ↦ (not_le.mpr (failure hn he hd)) h

#print axioms main_floor
#print axioms deviation_bound
#print axioms point
end Article169.Deviation94
