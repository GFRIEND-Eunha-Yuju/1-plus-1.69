import Gap98

/-! Keep the cardinalities in the lower sieve until the prime and
composite counts cancel. The fixed wide-box reserve is made explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.Unrounded99
open Finset Real
open A93N11 (shell strip outer mid)
open A94N19 (tight live)
open A95N11 (net rate)
open A97N11 (joint shellBest shellOffer shellCash)
open A97N12 (primary secondary)
open B95N11 (bonus)
open Composite94 (wide)
open Cover94 (primeBox primeShell)
open Distinct94 (W outputs accepted W_sub separate orientations)
open Square94 (simple repeated)
open A95N19 (exclusions)
variable {N : ℕ}

def side (N : ℕ) := secondary N + (shellBest N - bonus N)

theorem side_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ side N := by
  have h (S T : Finset ℕ) : 0 ≤ A97N12.score N S T :=
    (A96N17.kept_nn _ _ _).trans (A97N12.score_ge N S T)
  have hb : B95N11.shellGain N ≤ bonus N := le_max_left _ _
  unfold side secondary
  linarith only [h (strip N) (outer N),h (mid N) (strip N),hb,A97N11.shell_le hn he]

theorem joint_nn (N : ℕ) : 0 ≤ joint N := by
  have h := A97N11.value_le (empty_subset (A97N11.cuts N))
  simpa [A97N11.value,A97N11.overlap,A97N11.load] using h

theorem primary_eq (N : ℕ) :
    primary N + A96N11.supplement N + A97N11.rebate N = joint N + H N / 10^98 := by
  have h : (∑ x ∈ Extent94.box N, net N x) =
      rate * (CN N / log N) * (Extent94.box N).card + Composite94.saved N -
        (wide N).card := by
    unfold net
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
    unfold wide Composite94.saved
    ring
  unfold A96N11.supplement A97N11.rebate A97N11.best
  linarith only [h,A97N12.primary_eq N]

/-- Deduct the fixed term before treating the old balance as usable. -/
theorem identity (N : ℕ) :
    Gap98.rest N = H N / 10^98 + (B95N17.bad N).card + exclusions N +
      joint N + side N / 2 := by
  unfold Gap98.rest A97N12.clipped A97N11.gain side
  linarith only [primary_eq N]

theorem floor (hn : threshold ≤ N) (he : Even N) :
    1e-98 * H N ≤ Gap98.rest N := by
  have hx : 0 ≤ exclusions N := by unfold exclusions; positivity
  linarith only [identity N,joint_nn N,side_nn hn he,hx,Nat.cast_nonneg (α:=ℝ) (B95N17.bad N).card]

theorem side_cap (hn : threshold ≤ N) (he : Even N) :
    side N ≤ shellCash N + 2 * A97N11.fee N := by
  have e : side N = rate * (CN N / log N) * (shell N).card - (tight N).card +
      shellBest N := by
    unfold side
    linarith only [A97N12.secondary_eq hn]
  rw [e,shellBest,add_max,max_le_iff]
  constructor
  · have h : (∑ x ∈ shell N, net N x) + A96N11.score N (strip N,outer N) +
        A96N11.score N (mid N,strip N) - 2 * A97N11.fee N ≤ shellCash N :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    unfold net at h
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
    unfold tight shellOffer A94N19.negativeSaved
    linarith only [h]
  have h : A94N19.best N - 2 * (H N / 10^241) ≤ shellCash N :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hp := P13.hpos (above hn)
  have hx : 0 ≤ CN N / log N :=
    div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg _)
  have hm : rate * (CN N / log N) - A94N19.lowPrice N ≤
      0.000000000000999999999 * (CN N / log N) := by
    unfold rate
    have hlow := A95N11.low_price hn he
    rw [mul_div_assoc] at hlow
    linarith only [hlow]
  have hh := (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) (shell N).card)).trans
    (mul_le_mul_of_nonneg_left (Shell93.volume hn).2 (by positivity))
  rw [show 0.000000000000999999999 * (CN N / log N) *
      (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
      0.000000000000999999999 * 0.00011571492796754957585811 * H N by unfold H; ring] at hh
  unfold A97N11.fee
  linarith only [h,hh,A94N19.best_eq N,hp]

theorem orientation (hn : threshold ≤ N) :
    ((wide N).card:ℝ) + (primeBox N).card +
      (((tight N).card:ℝ) + (primeShell N).card) / 2 ≤ (outputs N).card := by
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
  linarith only [h]

theorem count (hn : threshold ≤ N) :
    ((primeBox N).card:ℝ) + ((primeShell N).card:ℝ) / 2 + exclusions N +
      (A93N10.hits N).card + (A95N18.supplement N).card ≤
      (D b170 N:ℝ) + 2*(H N / 10^150) := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  have ht : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have hv := congrArg (Nat.cast (R:=ℝ)) ht
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at h hv hu
  linarith only [h,hv,hu,orientation hn,A95N19.bill_eq hn,Distinct94.tail hn,Square94.tiny hn]

theorem source_bound (hn : threshold ≤ N) (he : Even N) :
    joint N + shellCash N / 2 + exclusions N +
      (A93N10.hits N).card + (A95N18.supplement N).card ≤
      (D b170 N:ℝ) + 2 + (H N / 10^99)/2 + 2*(H N / 10^150) := by
  linarith only [count hn,A97N11.joint_bound hn he,A97N11.shell_cash_bound hn he,
    Composite94.wide_live hn,Composite94.live_cap hn]

theorem comparison (hn : threshold ≤ N) (he : Even N) :
    Gap98.rest N + (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + 1.20001e-98 * H N := by
  have h := side_cap hn he
  unfold A97N11.fee at h
  linarith only [source_bound hn he,identity N,h,A92N20.four_small hn,B95N17.bad_tiny hn,
    P13.hpos (above hn)]

#print axioms floor
#print axioms side_cap
#print axioms orientation
#print axioms count
#print axioms comparison
end Article169.Unrounded99
