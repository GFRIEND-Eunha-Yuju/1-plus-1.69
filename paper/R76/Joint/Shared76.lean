import B76N04
import B76N17
import B76N16
import Support76

/-! Pay the pair errors once, and charge each triple to its own code.
Keep the actual pure triple until the two disjoint families are joined. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Shared76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open Next75A17 (pairErr tripleErr pureErr)
open private Article169.Next75A17.fee Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.pair01 Article169.Next75A17.pair02 Article169.Next75A17.price00
  Article169.Next75A17.pair11 Article169.Next75A17.pair12 Article169.Next75A17.pair22
  Article169.Next75A17.full from Next75A17
open private Article169.B76N17.improvedRate Article169.B76N17.lower from B76N17
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
open private Article169.R70A16.code Article169.R70A16.loss from R70A16
local notation "f" => Article169.Next75A17.fee
local notation "loss" => Article169.R70A16.loss

private theorem pairs (N : ℕ) :
    (5340 * f N 0 + 5250 * f N 1 + 4800 * f N 4 + 5160 * f N 2 +
      3880 * f N 5 + 3730 * f N 8) / 30000 +
    (0.14275 * f N 14 + 0.12775 * f N 15 + 0.11075 * f N 16 +
      0.0991875 * f N 17) / 2 ≤ 0.178 * pairErr N := by
  have hf (k : ℕ) : 0 ≤ Article169.Next75A17.fee N k := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h : (∑ k ∈ ({0,1,4,2,5,8,14,15,16,17} : Finset ℕ), f N k) ≤ pairErr N := by
    unfold Article169.Next75A17.fee pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at h
  linarith only [h,hf 1,hf 4,hf 2,hf 5,hf 8,hf 14,hf 15,hf 16,hf 17]

private theorem triples (N : ℕ) :
    1750 * loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) + 1280 * loss N (fun k ↦ k = 6) +
    3120 * loss N (fun k ↦ k = 9) + 2940 * loss N (fun k ↦ k = 3) +
    2670 * loss N (fun k ↦ k = 8) + 830 * loss N (fun k ↦ k = 2) +
    3120 * pureErr N ≤ 3120 * tripleErr N := by
  simp only [pureErr, Article169.R70A16.loss, tripleErr, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  have hx : 0 ≤ BG17.err N t := abs_nonneg _
  generalize Article169.R70A16.code N t = k
  by_cases hk : k ≤ 12
  · interval_cases k <;> norm_num <;> linarith only [hx]
  · simp only [ite_eq_right (show ¬(4 ≤ k ∧ k ≤ 6) by omega),
      ite_eq_right (show k ≠ 6 by omega),ite_eq_right (show k ≠ 9 by omega),
      ite_eq_right (show k ≠ 3 by omega),ite_eq_right (show k ≠ 8 by omega),
      ite_eq_right (show k ≠ 2 by omega),ite_eq_right (show k ≠ 12 by omega)]
    linarith only [hx]

theorem common (hn : threshold ≤ N) (he : Even N) :
    0.221378580920834536 * H N + 0.21223710516994854 * (H N / Real.log N) -
    0.227625 * totalErr N - 0.029467798085293 * R70A12.markedErr N -
    0.178 * pairErr N - 0.175 * tripleErr N + 0.104 * pureErr N -
    0.486375 * Base58.triples N < Clip76.refund N := by
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hg := B76N04.anchor_gap hn he
  change _ < B76N04.anchorExtra N at hg
  have ha := B76N04.anchors hn he
  unfold BE11.base at ha
  have h3 := Pair74.lower hn he (by decide : 3 ≤ 3) (by decide)
  have h4 := Article169.B76N17.lower hn he (by decide : 4 ≤ 4) (by decide)
  have h5 := Article169.B76N17.lower hn he (by decide : 4 ≤ 5) (by decide)
  have h6 := Article169.B76N17.lower hn he (by decide : 4 ≤ 6) (by decide)
  have h7 := Article169.B76N17.lower hn he (by decide : 4 ≤ 7) (by decide)
  norm_num [Article169.B76N17.improvedRate,Pair74.rate,List.getD] at h3 h4 h5 h6 h7
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      f N 0 ≤ ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) :=
    Article169.Next75A17.price00 hn he
  linarith only [hm,hg,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),B76N04.moments hn,
    ha,R71A08.base_tight hn he,h3,h4,h5,h6,h7,h00,Article169.Next75A17.base_id N,
    Article169.Next75A17.pair01 hn he,Article169.Next75A17.pair02 hn he,
    Article169.Next75A17.pair11 hn he,Article169.Next75A17.pair12 hn he,
    Article169.Next75A17.pair22 hn he,Article169.Next75A17.full hn he,
    Article169.Side75A17.side_explicit_local hn he,Article169.Side75A17.tri01_local hn he,
    Article169.Side75A17.tri10_local hn he,Article169.Side75A17.cube1_local hn he,
    Article169.Side75A17.tri20_local hn he,Article169.Side75A17.tri21_local hn he,
    pairs N,triples N]

#print axioms common
end Article169.Shared76
