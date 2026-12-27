import Unified77
import A77N17
import A77N09

/-! The charge for the off-diagonal prime pairs is absorbed in the
eventual lower bound. The cost on the other supports remains explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000
open scoped Classical
namespace Article169.Surplus77
open Finset Sift Charge55 Anchor57 Filter
open private Article169.A77N04.joint Article169.A77N04.tail_nn
  Article169.A77N04.early_pairs from A77N04
open private Article169.A77N17.root_lower from A77N17
open private Article169.Next75A17.price00 Article169.Next75A17.fee from Next75A17
variable {N : ℕ}

theorem lower (hn : threshold ≤ N) (he : Even N) :
    0.94944715412304086 * (H N + 0.999999999999 * (H N / Real.log N)) -
      1.42 * totalErr N - 0.178 * Base58.triples N ≤ Unified77.total N := by
  rw [Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      Article169.Next75A17.fee N 0 ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) :=
    Article169.Next75A17.price00 hn he
  have h1 := A76N18.label1 hn he
  have h2 := A76N18.label2 hn he
  have ha := B76N04.anchors hn he
  have hg := B76N04.gap_base hn he
  unfold BE11.base at ha hg h1 h2
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,h1,h2,ha,hg,ht,hm,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    Article169.A77N04.joint hn he,Article169.A77N04.tail_nn N,A77N04.gain_rows hn he,
    A77N04.marked hn he,Article169.A77N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he]

def cost (N : ℕ) : ℝ := Short76.cost N + (500/89) * Unified77.expense N

theorem count (hn : threshold ≤ N) (he : Even N) :
    5.956252742707748 * H N + 5.963748024437799 * (H N / Real.log N) -
      40.493 * totalErr N - cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold cost
  linarith only [lower hn he,Unified77.book hn,A77N16.before hn he,
    R71A13.triples_with_log_finer hn he,ht,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem finite (hn : threshold ≤ N) (he : Even N) :
    -(4.550624074663028 * H N) + 5.963748024437799 * (H N / Real.log N) -
      40.493 * totalErr N - cost N + A77N09.finiteGain N < (D b170 N:ℝ) := by
  linarith only [count hn he,A77N09.finite_count hn he,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.70281433402237869 * H N + 5.963748024437799 * (H N / Real.log N) -
      cost N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms count
#print axioms eventual
end Article169.Surplus77
