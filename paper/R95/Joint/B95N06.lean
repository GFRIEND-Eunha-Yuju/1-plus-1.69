import A95N02
import A95N06
import A95N09
import A95N10
import High95

/-! The first ten widened rectangles and the extended eleventh rectangle
are disjoint. Charge the diagonal once, retaining the excess over its
guaranteed floor, then switch the far part of the two-factor count. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.B95N06
open Finset Real Sift Charge55
open private Article169.Next75A17.fee from Next75A17
open A94N09 (bonus scale)
open Best94 (gain)
open A90N18 (Y Y_lt joint_product)
open A92N18 (scored)
open Reverse92 (score)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)
open Best93 (anchorCredit reserve credit)
open A95N02 (far near leftOver other)
open Square94 (part)
variable {N : ℕ}

theorem pairs_joint (hn : threshold ≤ N) (he : Even N) :
    0.1335124925132254668117 * BE11.base N + 4 * A78N17.plus00 N + 2 * A93N09.excess N -
      3 * A80N17.wideErr N + 6 * bonus N <
      A90N08.pairs N + BQ16.cross N 0 11 := by
  have h00 : 0.01651472386280223624 * BE11.base N +
      2 * A78N17.plus00 N + A93N09.excess N - Article169.Next75A17.fee N 0 = BQ16.diag N 0 := by
    unfold A93N09.excess A93N09.benchmark BE11.base
    ring
  unfold A90N08.pairs bonus
  linarith only [A95N09.ten hn he,A95N06.Edge.mix011 hn he,A92N06.cell_le (N:=N) 11 (by decide),
    h00,A93N09.fee_le N]

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.52648880195211717641 * H N + 6.52648880195752117741 * (H N / log N) +
      4/3 * A78N17.plus00 N + anchorCredit N + 2 * bonus N < scored N + BQ16.cross N 0 11 / 3 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hp := P13.hpos (above hn)
  unfold scored Best93.anchorCredit
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (A94N17.grid hn) hb,
    A94N17.first hn he,pairs_joint hn he,B90N06.corrected hn he,
    A93N16.base_two hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76657083729893830926 * H N + 0.00000769681656559417 * (H N / log N) +
      reserve N + gain N + bonus N) + 2 * H N / 10^107 < score N := by
  unfold score Best93.reserve Best92.reserve Best94.gain
  have h := anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  linarith only [h,Union92.combined hn,A94N15.short_bound hn he,B90N08.cross_lower hn he,
    A94N20.switch_total hn he,Quartic93.fourth hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.76657083729893830926 * H N + 0.00000769681656559417 * (H N / log N) +
      reserve N + gain N + bonus N + paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76657083729893830926 * H N + 0.00000769681656559417 * (H N / log N) +
      credit N + gain N + bonus N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,clean hn he]


/-- The part of the signed credit left after taking the new diagonal floor.
The logarithmic term is retained separately from Best94.gain. -/
def surplus (N : ℕ) : ℝ :=
  credit N - (2.90855e-7 / 3) * scale N +
    0.000009030388232260836666666666666666 * (H N / log N)

theorem surplus_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ surplus N := by
  unfold surplus
  linarith only [A94N09.credit_floor hn,(A95N09.diagonal_gain hn he).1,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.766572170870604975926666666666666 * H N + gain N + surplus N < (D12 N:ℝ) := by
  have h := signed hn he
  unfold bonus scale at h
  unfold surplus scale
  linarith only [h,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The same far set and leftOver as A95N02. The term Best94.gain
already occurs inside leftOver. -/
theorem far_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + ((far N).card:ℝ) + leftOver N + surplus N -
      2.08685367707276432176985369099413 * H N < (D b170 N:ℝ) := by
  have hc := chen hn he
  rw [P01.split b170,Nat.cast_add] at hc
  unfold leftOver
  linarith only [hc,A95N02.account hn,A93N08.mass_bound hn he,A93N10.bad_exact hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

/-- Direct substitution in statements that do not retain the extra credit. -/
theorem substitute (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + ((far N).card:ℝ) + leftOver N -
      2.08685367707276432176985369099413 * H N < (D b170 N:ℝ) := by
  linarith only [far_margin hn he,surplus_nonneg hn he]

#print axioms pairs_joint
#print axioms anchor
#print axioms signed
#print axioms surplus_nonneg
#print axioms chen
#print axioms far_margin
#print axioms substitute

/-- Keep the refund on the high components when passing to the two-factor problem. -/
theorem high (hn : threshold ≤ N) (he : Even N) :
    (∑ k ∈ Icc 3 6, ((part N k).card:ℝ)) + A95N10.refund N <
      6.4281969277740177009 * H N := by
  rw [show Icc 3 6 = ({3,4,5,6} : Finset ℕ) by decide]
  norm_num only [sum_insert,mem_insert,mem_singleton,not_false_eq_true,
    or_self,sum_singleton]
  linarith only [A95N10.upper hn he,High95.four hn he,High95.five hn he,High95.six hn he,
    P13.hpos (above hn)]

def budget (N : ℕ) :=
  0.5185767457606211852498 * H N + Composite94.credit N / 2 + A95N10.refund N

def farCap (N : ℕ) :=
  2.08685367707276432176985369099413 * H N - leftOver N - surplus N

/-- The old far threshold drops by the displayed multiple of H
even if the additional nonnegative surplus is discarded. -/
theorem improvement (hn : threshold ≤ N) (he : Even N) :
    farCap N + leftOver N + 0.00000895199656559417666666666667 * H N ≤
      2.0868626290693299159465203576608 * H N := by
  unfold farCap
  linarith only [surplus_nonneg hn he]

theorem two_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + budget N - ((part N 2).card:ℝ) < (D b170 N:ℝ) := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn,show Icc 2 6 = insert 2 (Icc 3 6 : Finset ℕ) by decide,
    sum_insert (by decide : 2 ∉ Icc (3:ℕ) 6),Square94.limit] at h
  unfold budget
  linarith only [h,high hn he]

theorem partition (N : ℕ) :
    ((near N).card:ℝ) + ((far N).card:ℝ) = ((part N 2).card:ℝ) := by
  exact_mod_cast card_sdiff_add_card_eq_card
    (show far N ⊆ part N 2 from filter_subset _ _)

/-- The two one-sided tests approximate the same count, with opposite
signs on far. The max keeps both tests without averaging them. -/
theorem envelope (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      max (budget N - ((near N).card:ℝ) - ((far N).card:ℝ))
        (((far N).card:ℝ) - farCap N) < (D b170 N:ℝ) := by
  rw [← lt_sub_iff_add_lt',max_lt_iff]
  unfold farCap
  constructor
  · linarith only [two_margin hn he,partition N]
  · linarith only [far_margin hn he]

/-- In the original far-free comparison the lower coefficient was
4.8599110444653089702032796423392. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (4.85991999646187456437994630900587 * H N + Composite94.credit N / 2 +
        leftOver N + surplus N - A95N02.remaining N)/2 < (D b170 N:ℝ) := by
  have h := Square94.margin hn he
  rw [A95N02.split hn,Square94.limit] at h
  linarith only [h,far_margin hn he]

theorem near_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (budget N - farCap N - ((near N).card:ℝ)) / 2 < (D b170 N:ℝ) := by
  unfold farCap
  linarith only [two_margin hn he,partition N,far_margin hn he]

/-- Any failure forces a strict interval for the count on the unchanged far set. -/
theorem window (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    budget N - ((near N).card:ℝ) < ((far N).card:ℝ) ∧
      ((far N).card:ℝ) < farCap N := by
  have hu := envelope hn he
  have hm := max_lt_iff.mp (show max (budget N - ((near N).card:ℝ) - ((far N).card:ℝ))
      (((far N).card:ℝ) - farCap N) < 0 by linarith only [hd,hu])
  exact ⟨sub_neg.mp hm.1,sub_neg.mp hm.2⟩

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : ((part N 2).card:ℝ) ≤ budget N ∨ farCap N ≤ ((far N).card:ℝ) ∨
      ((near N).card:ℝ) ≤ budget N - farCap N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  obtain ⟨hl,hu⟩ := window hn he hd
  rcases h with h|h|h <;> linarith only [h,hl,hu,partition N]

#print axioms improvement
#print axioms high
#print axioms two_margin
#print axioms envelope
#print axioms margin
#print axioms near_margin
#print axioms window
#print axioms sufficient

end Article169.B95N06
