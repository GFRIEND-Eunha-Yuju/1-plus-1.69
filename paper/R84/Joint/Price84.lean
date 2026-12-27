import Close83

/-! Transport the R80 mixed-support estimate and R81 signed lower bound
to the R79 corrected prime model. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Price84
open Finset Real Sift Charge55
variable {N : ℕ} {L : Finset ℕ} {Y : ℝ}
open Filter Real
open A78N17 (price00 plus00 plus_nonneg)
open private Article169.Next75A17.fee from Next75A17

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17

open A79N17 (singleCredit singleCredit_nonneg single_price)

open A80N17 (wideErr)
open A81N17 (moments pairCredit)
open private Article169.A81N17.reserve_price Article169.A81N17.local_loss from A81N17
private theorem shared (hM : Bias79.Model N L Y) (hn : threshold ≤ N) (he : Even N) :
    12.572047118773448060126400000 * Article169.Next75A17.base N +
      (12.559363152919924565162247312 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + 18 * Bias79.hard N (modulus L) Y - 0.00000234 * H N - 14.8301887 * singleErr N +
      12.5894186 * (Next75A17.cap N - Base58.triples N) + 12.2101089 * pureErr N -
      18.00000000000018 * Bias79.error N (modulus L) Y - 10.8679245 * wideErr N - 17.5982898 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [moments hn, Article169.A81N17.reserve_price hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    Pooled79.root_lower hM hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.A81N17.local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hM : Bias79.Model N L Y) (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / log N)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + 18 * Bias79.hard N (modulus L) Y - 0.00000234 * H N - 14.8301887 * singleErr N +
      12.5894186 * (Next75A17.cap N - Base58.triples N) + 12.2101089 * pureErr N -
      18.00000000000018 * Bias79.error N (modulus L) Y - 10.8679245 * wideErr N - 17.5982898 * tripleErr N ≤ Budget64.S N := by
  have h := shared hM hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms directional
