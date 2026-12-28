import A95N11
import A95N18
import A95N10
import High95

/-! R95. Retain the endpoint of the wide Abel sum and isolate the guaranteed
part of the signed shell credit. All sets in the count are those of R94. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.B95N03
open Finset Real Annulus94
open A76N09 (z)
open A86N05 (kernel primitive)
open private Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.Wide94.lower_abel Article169.Wide94.prefix_lower from Wide94
open Wide94 (facts)
open Extent94 (box row_lower area)
open Composite94 (wide saved)
open Cover94 (primeBox primeShell)
open A94N19 (tight)
open A93N11 (strip mid outer shell)
open A88N05 (region)
open Distinct94 (W outputs accepted orientations W_sub separate)
open Square94 (simple repeated rest part tiny pieces)
local notation "ω" => Article169.BE13.w
variable {N : ℕ}

theorem endpoint : 1.252702253884378214645309667 ≤ primitive 0.41175 - primitive (1/6) := by
  have h := Real.sum_range_le_log_div (x:=((5*1647:ℝ)-2*2353)/(5*1647+2*2353))
    (by norm_num) (by norm_num) 25
  have h₂ := Real.sum_range_le_log_div (x:=(1:ℝ)/3) (by norm_num) (by norm_num) 29
  norm_num [sum_range_succ] at h h₂
  have heq : primitive 0.41175 - primitive (1/6) = log 2 + log ((5*1647:ℝ)/(2*2353)) := by
    unfold primitive
    rw [← log_div (by norm_num : (0.41175:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  norm_num
  linarith only [h,h₂]

theorem weighted (hn : threshold ≤ N) :
    1.252702253884378214645309666 ≤ ∑ p ∈ small N, ω N p * kernel (z N p) := by
  have hL := log_pos (Article169.BG06.large hn)
  have ht := Article169.Wide94.lower_abel hn (s:=small N) le_rfl (by norm_num : (1:ℝ)/6 ≤ 0.41175) (by norm_num)
    (fun _ h ↦ (facts hn h).2.1) (fun _ h ↦ (facts hn h).2.2)
    (fun _ h h' ↦ Article169.Wide94.prefix_lower hn h h')
  have hmass : 0.41175 - 1/6 - 11/log N ≤ ∑ p ∈ small N, ω N p :=
    (Article169.Wide94.prefix_lower hn (by norm_num : (1:ℝ)/6 ≤ 0.41175) le_rfl).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ ↦ div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le))
  have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmass)
    (by norm_num [kernel] : 0 ≤ kernel 0.41175)
  have hd : 11/log N * kernel (1/6) ≤ 1/10^30 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  linarith only [he,ht,hd,endpoint]


theorem volume (hn : threshold ≤ N) :
    1.25270225388437821464530966 * ((N:ℝ)/log N) < ((box N).card:ℝ) := by
  have hL := Grid80.tall hn
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hv : 2/log N ≤ 2/10^40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have hc : 1.25270225388437821464530966 < (1-2/log N)*1.252702253884378214645309666 := by
    linarith only [hv]
  have h := sum_le_sum (s:=small N) fun r hr ↦
    row_lower hn hr ((Wide94.facts hn hr).2.2.trans (by norm_num))
  rw [← mul_sum,← area] at h
  refine lt_of_lt_of_le ?_ h
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_right (hc.trans_le
    (mul_le_mul_of_nonneg_left (weighted hn) (by linarith only [hv]))) (div_pos hp hl)


theorem scale (hn : threshold ≤ N) :
    1.25270225388437821464530966 * H N < CN N / log N * (box N).card := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have h := mul_lt_mul_of_pos_left (volume hn) (div_pos hc hl)
  refine lt_of_eq_of_lt ?_ h
  unfold H
  ring


theorem wide_bound (hn : threshold ≤ N) (he : Even N) :
    6.94645628288836445338258362 * H N + saved N + A95N11.gain N <
      ((wide N).card:ℝ) + (primeBox N).card := by
  have h := A95N11.wide_live hn he
  unfold A95N11.net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold wide saved
  unfold A95N11.rate at h
  linarith only [h,Composite94.wide_live hn,scale hn,
    A92N20.four_small hn,P13.hpos (above hn)]


/-- The conductor estimate is stronger than the deduction in the signed bid. -/
theorem tilt_floor (hn : threshold ≤ N) (he : Even N) (S T : Finset ℕ) :
    ((1/10^12 - 1/10^45) * CN N / log N) * (region S T N).card ≤
      A94N19.tilt N S T := by
  unfold A94N19.tilt
  rw [sub_mul,sub_div,sub_mul]
  linarith only [(abs_le.mp (A94N11.exceptional_cost S T hn he)).1]

theorem grouping_floor (hn : threshold ≤ N) (he : Even N) :
    1.15714927967549575858e-16 * H N ≤ A94N19.grouping N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (Shell93.volume hn).1
    (show 0 ≤ (1/10^12 - 1/10^45) * CN N / log N from
      div_nonneg (mul_nonneg (by norm_num) hc) hl)
  rw [show (1/10^12 - 1/10^45) * CN N / log N *
      (0.00011571492796754957585810 * ((N:ℝ)/log N)) =
      (1/10^12 - 1/10^45) * 0.00011571492796754957585810 * H N by unfold H; ring] at h
  obtain ⟨hs,hd⟩ := A93N11.split_shell hn
  rw [hs,card_union_of_disjoint hd,Nat.cast_add,mul_add] at h
  linarith only [h,tilt_floor hn he (strip N) (outer N),tilt_floor hn he (mid N) (strip N),
    A94N19.grouping_tilt hn,P13.hpos (above hn)]

/-- Only the excess over the proved floor is counted again. -/
def excess (N : ℕ) := A94N19.gain N - 1.15714927967549575858e-16 * H N

theorem excess_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ excess N := by
  have hb : 0 ≤ A94N19.negativeSaved N := sum_nonneg fun _ _ ↦ le_max_left _ _
  unfold excess A94N19.gain
  linarith only [grouping_floor hn he,hb]

theorem narrow_bound (hn : threshold ≤ N) (he : Even N) :
    0.00064165980855523320927437 * H N + excess N <
      ((tight N).card:ℝ) + (primeShell N).card := by
  unfold excess
  linarith only [A95N11.narrow_bound hn he,P13.hpos (above hn)]

theorem aggregate (hn : threshold ≤ N) (he : Even N) :
    13.89355422558528413997444 * H N + 2 * saved N + 2 * A95N11.gain N + excess N <
      2 * ((outputs N).card:ℝ) := by
  have dw : Disjoint (wide N) (primeBox N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have dt : Disjoint (tight N) (primeShell N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp (mem_sdiff.mp k).1).2
  have h := Nat.cast_le (α:=ℝ) |>.mpr (orientations N)
  rw [show (Distinct94.T N).card = _ from card_union_of_disjoint dt] at h
  push_cast at h
  unfold outputs
  rw [image_union,card_union_of_disjoint (separate hn),
    card_image_of_injOn ((Composite94.residue_injective hn).mono (W_sub N)),
    show (W N).card = _ from card_union_of_disjoint dw]
  push_cast
  linarith only [h,wide_bound hn he,narrow_bound hn he,P13.hpos (above hn)]

theorem many (hn : threshold ≤ N) (he : Even N) :
    6.946777112792642069987219 * H N + saved N + A95N11.gain N + excess N / 2 <
      ((accepted N).card:ℝ) := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at h
  linarith only [h,aggregate hn he,Distinct94.tail hn,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) :
    6.946777112792642069987218 * H N + saved N + A95N11.gain N + excess N / 2 <
      ((simple N).card:ℝ) := by
  have h : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have ht := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add] at ht
  linarith only [ht,many hn he,tiny hn,P13.hpos (above hn)]


#print axioms wide_bound
#print axioms grouping_floor
#print axioms excess_nn
#print axioms many
#print axioms count
/-- Format preserving every R94 credit and the additional wide row gain. -/
theorem many_full (hn : threshold ≤ N) (he : Even N) :
    6.946777112792642012129755 * H N + saved N + A95N11.gain N + A94N19.gain N / 2 <
      ((accepted N).card:ℝ) := by
  have h := many hn he
  unfold excess at h
  linarith only [h,P13.hpos (above hn)]

theorem count_full (hn : threshold ≤ N) (he : Even N) :
    6.946777112792642012129754 * H N + saved N + A95N11.gain N + A94N19.gain N / 2 <
      ((simple N).card:ℝ) := by
  have h := count hn he
  unfold excess at h
  linarith only [h,P13.hpos (above hn)]

open A95N18 (low)
open B90N16 (spare)

/-- Extra rows in the complement of the accepted prime rows and inner hits. -/
def extra (N : ℕ) := A95N11.gain N + ((low N).card:ℝ) + (spare N).card

theorem extra_nn (N : ℕ) : 0 ≤ extra N :=
  add_nonneg (add_nonneg (A95N11.gain_nn N) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Keep the original credit intact for combining alternative estimates on parts 3 to 6. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 6.946773673534642012129753 * H N +
      Composite94.credit N / 2 + extra N < (D b170 N:ℝ) + (rest N).card := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at hs
  unfold Composite94.credit extra
  linarith only [count_full hn he,hs,A95N18.supplement_lower hn,P13.hpos (above hn)]

theorem part2 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.518576745760624311329752 * H N +
      Composite94.credit N / 2 + extra N + A95N10.refund N <
      (D b170 N:ℝ) + (part N 2).card := by
  have h := margin hn he
  rw [pieces hn,show Icc 2 6 = ({2,3,4,5,6} : Finset ℕ) by decide] at h
  rw [sum_insert (by decide : 2 ∉ ({3,4,5,6} : Finset ℕ)),
    sum_insert (by decide : 3 ∉ ({4,5,6} : Finset ℕ)),
    sum_insert (by decide : 4 ∉ ({5,6} : Finset ℕ)),
    sum_insert (by decide : 5 ∉ ({6} : Finset ℕ)),sum_singleton] at h
  linarith only [h,A95N10.upper hn he,High95.four hn he,High95.five hn he,High95.six hn he,
    P13.hpos (above hn)]

def residual (N : ℕ) := saved N + (A93N10.hits N).card + excess N / 2 +
  extra N + A95N10.refund N

theorem residual_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ residual N :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (Composite94.saved_nn N) (Nat.cast_nonneg _))
    (div_nonneg (excess_nn hn he) (by norm_num))) (extra_nn N)) (A95N10.refund_nn hn)

theorem part2_floor (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.518576745760624369187215 * H N + residual N <
      (D b170 N:ℝ) + (part N 2).card := by
  have h := part2 hn he
  unfold Composite94.credit at h
  unfold residual excess
  linarith only [h,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : ((part N 2).card:ℝ) ≤ 0.518576745760624369187215 * H N + residual N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [part2_floor hn he,h]

#print axioms many_full
#print axioms count_full
#print axioms margin
#print axioms part2
#print axioms residual_nn
#print axioms part2_floor
#print axioms point
end Article169.B95N03
