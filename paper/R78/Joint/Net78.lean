import A78N17
import Balance78
/-! Cancel the whole singleton price on labels one and two before
applying the upper sieve. All weights left in the sum are nonnegative. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 25000000
open scoped Classical
namespace Article169.Net78
open Finset Sift Base57 Charge55 Filter Tables Anchor57
open A78N17 (plus00 singleCost netCost)
open private Article169.A78N17.bounded Article169.A78N17.net_band
  Article169.A78N17.topY Article169.A78N17.per Article169.A78N17.net_bound from A78N17
open private Article169.A77N04.tailFee Article169.A77N04.tail_nn
  Article169.A77N04.early_pairs from A77N04
open private Article169.Next75A17.fee from Next75A17
variable {N q i : ℕ}

def rate (N q : ℕ) := if level N q = 1 ∨ level N q = 2 then 0 else A78N17.net N q
private def ceiling (i : ℕ) : ℚ := if i = 1 ∨ i = 2 then 0 else Article169.A78N17.per i

theorem cancel (hn : threshold ≤ N) :
    netCost N - Gap78.gross N = ∑ q ∈ G19.late N, rate N q * S14.count N q := by
  rw [A78N17.netCost,Gap78.gross]
  simp only [Gap78.extra,sum_add_distrib,Gap78.swap]
  simp only [J12a.band,sum_filter,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun q hq ↦ ?_
  by_cases h1 : level N q = 1
  · have h := Article169.A78N17.net_band hn (by decide : 1 ≠ 0)
      (show q ∈ J12a.band N 1 from mem_filter.mpr ⟨hq,h1⟩)
    rw [h]
    norm_num [rate,h1,Article169.A78N17.topY,Gap78.distance,Range52.edge,edges,List.getD]
  by_cases h2 : level N q = 2
  · have h := Article169.A78N17.net_band hn (by decide : 2 ≠ 0)
      (show q ∈ J12a.band N 2 from mem_filter.mpr ⟨hq,h2⟩)
    rw [h]
    norm_num [rate,h2,Article169.A78N17.topY,Gap78.distance,Range52.edge,edges,List.getD]
  simp [rate,h1,h2]

private theorem band (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, rate N q * BD19.multiplier N q / ((q:ℝ)-1)) ≤
      (ceiling i : ℝ) := by
  by_cases h : i = 1 ∨ i = 2
  · rw [ceiling,ite_eq_left h,Rat.cast_zero]
    exact le_of_eq (sum_eq_zero fun q hq ↦ by simp only [rate,(mem_filter.mp hq).2,
      ite_eq_left h,zero_mul,zero_div])
  rw [ceiling,ite_eq_right h]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (Article169.A78N17.net_bound hn hi)
  exact fun q hq ↦ by rw [rate,(mem_filter.mp hq).2,ite_eq_right h]

theorem mass (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, rate N q * BD19.multiplier N q / ((q:ℝ)-1)) ≤
      0.10935100549293821617 := by
  have h : (∑ i ∈ range 16, ceiling i) ≤ 0.10935100549293821617 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  have hlev (q : ℕ) (hq : q ∈ G19.late N) : level N q < 16 :=
    (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
      (F18.mem_late.mp (mem_filter.mp hq).1).2.2
  refine le_trans ?_ ((sum_le_sum fun i hi => band hn (mem_range.mp hi)).trans hr)
  simp only [J12a.band,sum_filter]
  rw [sum_comm (s := range 16)]
  exact le_of_eq (sum_congr rfl fun q hq ↦ by simp [hlev q hq])

theorem price (hn : threshold ≤ N) (he : Even N) :
    netCost N - Gap78.gross N ≤ 0.10935100549293821617 *
      (T09.X N * Q11.density (small N ordinary)) + 0.178 * singleCost N := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_right (mass hn) hm
  refine le_trans ?_ (add_le_add h le_rfl)
  rw [cancel hn,A78N17.singleCost,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have ⟨hl,hu⟩ : 0 ≤ rate N q ∧ rate N q ≤ 0.178 := by
    unfold rate
    split
    · norm_num
    exact Article169.A78N17.bounded hn hq
  refine (mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq (BL18.radius N)) hl).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  unfold Charge55.scalar BD19.multiplier
  ring

theorem lower (hn : threshold ≤ N) (he : Even N) :
    0.9853616129494378766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N -
      0.17800000000000356 * totalErr N - 0.178 * Base58.triples N ≤ Exact78.total N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * plus00 N - Article169.Next75A17.fee N 0 ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := A78N17.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    A78N17.joint hn he,A77N04.gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]
#print axioms lower
end Article169.Net78
