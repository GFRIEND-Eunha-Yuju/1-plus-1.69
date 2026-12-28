import Gap98

/-! Keep the area as a cardinality until the prime images have been
counted. Only the old shell offer needs an angular upper bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.A99N16
open Finset Real
open A95N11 (net rate)
open A93N11 (shell)
open A94N19 (tight live)
open Composite94 (wide saved)
open Cover94 (primeBox primeShell)
open Distinct94 (outputs W accepted orientations W_sub separate)
open Square94 (simple repeated)
open C86N05 (rem)
open A97N11 (best shellBest)
variable {N : ℕ}

/-- The two original regions can be bounded separately. Subtract the
opposite lower estimate from the common angular hull. -/
theorem volumes (hn : threshold ≤ N) :
    ((Extent94.box N).card:ℝ) ≤
      1.252702253884378214645309667221051967856 * ((N:ℝ)/log N) ∧
    ((shell N).card:ℝ) ≤
      0.000115714927967549575858108813478816442 * ((N:ℝ)/log N) := by
  have h := A97N12.area_le hn
  unfold A95N19.area A97N12.exactVol at h
  have hx := div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N)
  constructor
  · linarith only [h,A97N12.Lower.shell_volume hn,hx]
  · linarith only [h,A97N12.Lower.volume hn]

/-- The shell allowance already covers switching to the old lower price.
The difference of the two rates is strictly less than 10^(-12). -/
theorem shell_switch (hn : threshold ≤ N) (he : Even N) :
    rate * (CN N / log N) * (shell N).card + 6e-26 * H N ≤
      A94N19.lowPrice N * (shell N).card + 0.0000000000000001157149279125 * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  have h := mul_le_mul_of_nonneg_left (volumes hn).2 (div_nonneg hc hl.le)
  rw [show CN N / log N * (0.000115714927967549575858108813478816442 *
      ((N:ℝ)/log N)) = 0.000115714927967549575858108813478816442 * H N by unfold H; ring] at h
  have k := mul_le_mul_of_nonneg_right (A95N11.low_price hn he)
    (Nat.cast_nonneg (α:=ℝ) (shell N).card)
  rw [mul_div_assoc] at k
  unfold rate
  linarith only [k,h,P13.hpos (above hn)]

theorem narrow (hn : threshold ≤ N) (he : Even N) :
    rate * (CN N / log N) * (shell N).card + shellBest N ≤
      ((tight N).card:ℝ) + (primeShell N).card + 3 * (H N / 10^98) := by
  rw [shellBest,add_max,max_le_iff]
  constructor
  · linarith only [A97N11.shell_live hn he,Composite94.live_cap hn,P13.hpos (above hn)]
  · linarith only [shell_switch hn he,A94N19.shell_live hn he,A94N19.best_eq N,
      Composite94.live_cap hn,P13.hpos (above hn)]

theorem wide_price (hn : threshold ≤ N) (he : Even N) :
    rate * (CN N / log N) * (Extent94.box N).card + saved N + best N ≤
      ((wide N).card:ℝ) + (primeBox N).card + 2 * (H N / 10^98) := by
  have h := A97N11.improved hn he
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold wide saved
  linarith only [h,Composite94.wide_live hn,A92N20.four_small hn,P13.hpos (above hn)]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    rate * (CN N / log N) * A95N19.area N + saved N + best N + shellBest N / 2 ≤
      ((outputs N).card:ℝ) + 4 * (H N / 10^98) := by
  have dw : Disjoint (wide N) (primeBox N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have dt : Disjoint (tight N) (primeShell N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp (mem_sdiff.mp k).1).2
  have h := Nat.cast_le (α:=ℝ) |>.mpr (orientations N)
  rw [show (Distinct94.T N).card = _ from card_union_of_disjoint dt] at h
  push_cast at h
  unfold outputs A95N19.area
  rw [image_union,card_union_of_disjoint (separate hn),
    card_image_of_injOn ((Composite94.residue_injective hn).mono (W_sub N)),
    show (W N).card = _ from card_union_of_disjoint dw]
  push_cast
  linarith only [h,wide_price hn he,narrow hn he,P13.hpos (above hn)]

theorem to_simple (hn : threshold ≤ N) (he : Even N) :
    rate * (CN N / log N) * A95N19.area N + saved N + best N + shellBest N / 2 ≤
      ((simple N).card:ℝ) + 5 * (H N / 10^98) := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at h
  have h' : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have ht := congrArg (Nat.cast (R:=ℝ)) h'
  rw [Nat.cast_add] at ht
  linarith only [h,ht,joint hn he,Distinct94.tail hn,Square94.tiny hn,P13.hpos (above hn)]

/-- Exact cancellation of the charges which were previously priced
using a rounded lower bound for the wide rectangle. -/
theorem balance (hn : threshold ≤ N) :
    Gap98.rest N + ((Square94.rest N).card:ℝ) =
      (B95N17.bad N).card + rate * (CN N / log N) * A95N19.area N +
      saved N + best N + shellBest N / 2 := by
  have h := A97N12.joint_eq hn
  unfold A97N12.applied at h
  unfold Gap98.rest A96N11.supplement A97N11.gain A97N11.rebate
  linarith only [h]

theorem recovered_direct (hn : threshold ≤ N) (he : Even N) :
    A98N12.recovered N < (D b170 N:ℝ) + 6e-98 * H N := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at hs
  rw [Gap98.split]
  linarith only [hs,balance hn,to_simple hn he,B95N17.bad_tiny hn,P13.hpos (above hn)]

theorem rest_direct (hn : threshold ≤ N) (he : Even N) :
    Gap98.rest N < (D b170 N:ℝ) + 6e-98 * H N := by
  have h := recovered_direct hn he
  rw [Gap98.split] at h
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

#print axioms volumes
#print axioms shell_switch
#print axioms balance
#print axioms recovered_direct
#print axioms rest_direct
end Article169.A99N16

