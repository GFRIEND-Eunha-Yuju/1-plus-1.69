import Tagged89
import Projection89

/-! A switched upper bound with a possibly nonunit first coordinate
and a free choice of prime interval for the second one. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Shift89
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod)
open Product85 (w U)
open Product86 (exceptionSet)
open A86N09 (weight cutPrimes)
open A88N05 (PrimeBand region onAP proj twist)
variable {N n q r u : ℕ} (S B : Finset ℕ)

open Switch88 (atom total test Tagged Admissible single_cost tau moment)

open A88N05 (corrected collect exception_cost outputs switch)
open C86N05 (rem pay_prime)
open A86N20 (coefficient)
open A86N09 (z)
open A86N16 (divisorSum)

theorem unit_loss (hn : threshold ≤ N) (hb : PrimeBand B N) (hs : Admissible S N) :
    (∑ q ∈ Product85.moduli N, weight N q * ((onAP S B N q).card:ℝ)) -
      (∑ q ∈ Product85.moduli N, weight N q * full S B N q) ≤ H N / 10^130 := by
  rw [← sum_sub_distrib]
  simp_rw [test_eq,full_eq,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  refine (sum_le_sum fun x hx => ?_).trans (moment_cost hb hn hs.range)
  refine le_trans ?_ (single_cost hn (mem_filter.mp hx).2 (product_tag hn hb hs hx))
  refine sum_le_sum fun q _ => ?_
  rw [← mul_sub,← neg_sub, mul_neg]
  exact neg_le_abs _

theorem weighted_loss (hn : threshold ≤ N) (hb : PrimeBand B N) (he : Even N) (hs : Admissible S N) :
    (∑ q ∈ Product85.moduli N, weight N q * ((onAP S B N q).card:ℝ)) -
      (∑ q ∈ Product85.moduli N, weight N q * corrected S B N (exceptionSet N) q) ≤ H N / 10^125 := by
  have h : (∑ q ∈ Product85.moduli N, weight N q * full S B N q) -
      (∑ q ∈ Product85.moduli N, weight N q * corrected S B N (exceptionSet N) q) ≤ H N / 10^241 := by
    rw [← sum_sub_distrib]
    refine le_trans ?_ (distribution S B hn hb he hs.range)
    refine sum_le_sum fun q _ => ?_
    rw [← mul_sub]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (A86N09.unit N q))
  linarith only [h,unit_loss S B hn hb hs,P13.hpos (above hn)]

theorem switched_average (hn : threshold ≤ N) (hb : PrimeBand B N) (he : Even N) (hr : Admissible S N) :
    (∑ q ∈ Product85.moduli N, weight N q * ((onAP S B N q).card:ℝ)) ≤
        (8.001617522 * CN N / log N) * (region S B N).card + H N / 10^125 := by
  have h := weighted_loss S B hn hb he hr
  rw [collect S B, show coefficient N (weight N) 1 = A86N09.mass N from by
    simp [coefficient,A86N09.mass]] at h
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hc' : 8.001617521 * CN N / log N + 8.001617521 * (1/10^40) * CN N / log N ≤
      8.001617522 * CN N / log N := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hc]) hl
  have h1 := mul_le_mul_of_nonneg_right ((add_le_add (A86N09.mass_bound hn he)
    (le_refl _)).trans hc') (Nat.cast_nonneg (α:=ℝ) (region S B N).card)
  linarith only [h,h1,exception_cost S B hn he]

theorem switch_count (hn : threshold ≤ N) (hb : PrimeBand B N) (he : Even N) (hr : Admissible S N) :
    ((outputs S B N).card:ℝ) ≤ (8.001617522 * CN N / log N) * (region S B N).card +
      H N / 10^99 := by
  let good := (region S B N).filter fun x => (rem N x).Prime ∧ z N < rem N x
  have sub : outputs S B N ⊆ range (z N+1) ∪ good.image (rem N) := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rcases le_or_gt (rem N x) (z N) with hle|hlt
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le hle))
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hp',hlt⟩,rfl⟩)
  have hcard := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [card_range] at hcard
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hcard
  simp only [Nat.cast_add,Nat.cast_one] at hc
  have hg : (good.card:ℝ) ≤ ∑ x ∈ region S B N, divisorSum N (weight N) (rem N x) := by
    rw [← mul_one (good.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=fun x => divisorSum N (weight N) (rem N x)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Product86.nonnegative hn _)
    intro x hx
    exact (pay_prime hn (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2).ge
  rw [switch] at hg
  linarith only [hc,hg,switched_average S B hn hb he hr,Product86.cutoff_small hn,P13.hpos (above hn)]
#print axioms switch_count
end Article169.Shift89
