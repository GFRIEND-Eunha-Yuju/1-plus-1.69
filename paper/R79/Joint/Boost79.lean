import Pooled79
import A79N17

/-! Charge one common bias across the root and every marked test.
The analytic input left on this route is an absolute bound on the
corrected prime counts in progressions. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.Boost79
open Finset Real Sift Charge55 Filter Bias79
open A78N17 (radius plus00 plus_nonneg price00)
variable {N : ℕ} {B : Finset ℕ} {Y : ℝ}

open Anchor57
open private Article169.Next75A17.fee from Next75A17
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.price_loss Article169.Next75A17.together from Next75A17
open private Article169.A77N17.reserve Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
open private Article169.A79N17.local_loss from A79N17
open A79N17 (moments single_price singleCredit pairCredit singleCredit_nonneg pairCredit_nonneg)
set_option maxHeartbeats 30000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
private theorem shared (hM : Model N B Y) (hn : threshold ≤ N) (he : Even N) :
    10.773594877588378431124400000 * Article169.Next75A17.base N +
      (12.656683214676258474301901056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + singleCredit N + pairCredit N +
      4.709434 * A78N06.tripleSlack N + 23.3207546 * plus00 N + 18 * hard N (modulus B) Y - 14.8301887 * singleErr N +
      27.4940184 * (Next75A17.cap N - Base58.triples N) + 11.3335897 * pureErr N -
      18.00000000000018 * Bias79.error N (modulus B) Y - 0.00000234 * H N - 11.6603773 * pairErr N - 16.0430237 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [moments hn, Article169.A77N17.reserve hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    Pooled79.root_lower hM hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.A79N17.local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hM : Model N B Y) (hn : threshold ≤ N) (he : Even N) :
    65.207200516529793855 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + singleCredit N + pairCredit N +
      4.709434 * A78N06.tripleSlack N + 23.3207546 * plus00 N + 18 * hard N (modulus B) Y - 14.8301887 * singleErr N +
      27.4940184 * (Next75A17.cap N - Base58.triples N) + 11.3335897 * pureErr N -
      18.00000000000018 * Bias79.error N (modulus B) Y - 0.00000234 * H N - 11.6603773 * pairErr N - 16.0430237 * tripleErr N ≤ Budget64.S N := by
  have h := shared hM hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem floor_bound (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y) :
    65.2071437 * H N - 32.203453 * Bias79.error N (modulus B) Y ≤ Budget64.S N := by
  have h₁ := Mixed79.joint_error hn he hM
  have h₂ : hard N (modulus B) Y ≤ Bias79.error N (modulus B) Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have h₃ : 0 ≤ hard N (modulus B) Y := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht : 0 ≤ tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  obtain ⟨ha,hb⟩ := Next75A17.pure_bounds hn he
  have hpos := P13.hpos (above hn)
  linarith only [directional hM hn he,h₁,h₂,h₃,hs,hp,ht,hf,plus_nonneg N,hpos,
    singleCredit_nonneg N,pairCredit_nonneg N,A78N06.tripleSlack_nonneg hn he,
    (le_max_right _ _).trans ha,hb,div_nonneg hpos.le (log_natCast_nonneg N)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y)
    (hr : Bias79.error N (modulus B) Y ≤ 0.04535 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  have hs : 63.7465 * H N < Budget64.S N := by
    linarith only [floor_bound hn he hM,hr,P13.hpos (above hn)]
  have hp : Joint.Pooled N 1.699998 := by
    refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    unfold Budget64.S at hs
    unfold R
    linarith only [hs,P13.hpos (above hn)]
  exact ⟨hp,(Budget64.exact_rows hn _).mp hp,hs⟩

#print axioms directional
#print axioms floor_bound
#print axioms pooled
end Article169.Boost79
