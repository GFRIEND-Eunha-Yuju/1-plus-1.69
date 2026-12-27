import Reduced77
import A77N03
import A77N08

/-! Price the left panel and the adjacent strip up to 0.22808
before using the common positive charge on ranks three through five. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Strip77
open Finset Sift Charge55 Filter
variable {N : ℕ}

def rest (N : ℕ) : ℝ := A77N08.remaining N 0.22808 -
  max 0 (A77N03.Left.base N - 0.076584186333421 * H N) - (409/566) * B76N08.error N

theorem price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N ≤ rest N + 0.628145138777458 * H N + 1.856 * totalErr N := by
  have hl := A77N03.reduce hn he
  have hf := A77N03.reduce_full hn he
  unfold A77N03.error at hl hf
  unfold rest
  rcases max_choice (0:ℝ) (A77N03.Left.base N - 0.076584186333421 * H N) with hx|hx <;>
    rw [hx] <;> linarith only [hl,hf,A77N08.shared_22808 hn he,Band55.total_nonneg N]

theorem short (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.00163468520354088 * H N + 0.63727510571630905 * (H N / Real.log N) -
      35.529 * totalErr N - rest N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [A77N16.short hn he,price hn he,Band55.total_nonneg N]

def cost (N : ℕ) := rest N + (500/89) * Support77.charge N

theorem count (hn : threshold ≤ N) (he : Even N) :
    5.31683635866474454 * H N + 5.963748024437799 * (H N / Real.log N) -
      44.22 * totalErr N - cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Reduced77.count hn he
  unfold Reduced77.cost at h
  unfold cost
  linarith only [h,price hn he]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.06339794997937523 * H N + 5.963748024437799 * (H N / Real.log N) -
      cost N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms short
#print axioms eventual
end Article169.Strip77
