import Fine90
import A90N02
import A90N04
import A90N07
import A90N09
import A90N12
import A90N14
import A90N15

/-! Pointwise bounds. All charges in an inequality use the same even N. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Ledger90
open C89N08 (mainRate linearLoss)
open A90N09.Coupled (pairWave pair_estimate)
open Close86 (gap)
variable {N : ℕ}

theorem balance (hn : threshold ≤ N) (he : Even N) :
    1.012627331333 * H N + A90N07.credit N ≤
      (D b170 N:ℝ) + B b170 N + linearLoss N := by
  linarith only [A90N07.b170_balance N,A90N15.loss_bound hn he]

/-- A single signed estimate suffices. The off-diagonal multiplicities
are paid by the pair estimate. The first two ranks use the AP estimate. -/
def cost (N : ℕ) : ℝ :=
  pairWave N 4 / 8 + (mainRate * H N - A90N02.linearFloor N) - A90N07.credit N

theorem wave (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) ≤ 0.713355602171342326 * H N + pairWave N 4 / 8 := by
  have h := pair_estimate hn he (k:=4) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.299271729158387674 * H N ≤ (D b170 N:ℝ) + cost N := by
  have h := balance hn he
  unfold linearLoss at h
  unfold cost
  linarith only [h,wave hn he,A90N02.linear_lower hn he]

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    0.048603390952892045331 * H N + 2/3 * A78N17.plus00 N <
      (D b170 N:ℝ) + pairWave N 4 / 8 := by
  have h := Anchor90.signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,wave hn he]

def receipts (N : ℕ) : ℝ :=
  Tight89.credit N + A90N04.gain N + A88N14.unusedError N + A90N14.credit N

theorem receipt_bound (hn : threshold ≤ N) (he : Even N) :
    receipts N < 0.50341431130447685341 * H N + 0.178 * gap N := by
  unfold receipts A90N14.credit
  linarith only [A90N04.left_pairs hn he,A90N14.direct hn he]

theorem unused (hn : threshold ≤ N) (he : Even N) :
    A88N14.unusedError N < 0.50341431130447685341 * H N + 0.178 * gap N := by
  have h := receipt_bound hn he
  unfold receipts at h
  linarith only [h,A90N14.credit_nn hn he,A90N04.gain_nn N,Tight89.credit_nn hn he]

#print axioms balance
#print axioms signed
#print axioms anchor
#print axioms receipt_bound
end Article169.Ledger90

