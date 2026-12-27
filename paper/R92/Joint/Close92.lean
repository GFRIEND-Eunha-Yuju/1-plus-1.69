import Best92
import Close91
import A92N02
import A92N04
import A92N10
import A92N15
import A92N20
import B90N04
import B90N09
import B90N10
import A92N11
import B90N15

/-! Independent unconditional row and counting estimates, followed by
a pointwise test for the exponent required in the article. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Close92
open Close86 (gap)
open A90N09.Coupled (pairWave)
variable {N : ℕ}

theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 66.841546145623182611 * H N < Budget64.S N ∧
    Joint.Pooled N 1.528047395792079529 ∧ Budget64.rowFee N < 1.528047395792079529 := by
  refine ⟨(Close91.rows N he hn).1,?_⟩
  rw [← Nero.e] at hn
  exact ⟨A92N11.positive hn he,A92N11.rows hn he⟩

open A92N01 (missed)
open Correlation92 (difference)
open B90N20 (actual)

theorem missed_bounds (hn : threshold ≤ N) (he : Even N) :
    (D b170 N:ℝ) - 6.41e-21 * H N ≤ (missed N).card ∧
    ((missed N).card:ℝ) ≤ (D b170 N:ℝ) + 2.5e-100 * H N := by
  have hl : 2 * (B b170 N:ℝ) ≤ B90N09.primeMass N + 5 * (H N / 10^100) :=
    B90N03.prime_floor hn
  constructor <;> linarith only [A92N01.cover_real N,A92N01.reverse hn he,
    A92N01.prime_upper N,hl]

theorem charged (hn : threshold ≤ N) (he : Even N) :
    0.301520926759542803 * H N ≤ (D b170 N:ℝ) + Ledger90.cost N := by
  have h := A92N15.balance hn he
  unfold C89N08.linearLoss at h
  unfold Ledger90.cost
  linarith only [h,Ledger90.wave hn he,A90N02.linear_lower hn he,B90N07.recovery_ge N]

theorem normalized (hn : threshold ≤ N) (he : Even N) :
    (A92N02.net N - 4.003905669298290197) * H N + A90N07.credit N -
      pairWave N 4 / 8 ≤ (D b170 N:ℝ) := by
  linarith only [charged hn he,A92N02.normalized hn he]

def limit (N : ℕ) : ℝ :=
  0.425014257869217972408 * H N + 8 * Best92.reserve N + 8 * (B90N16.spare N).card

theorem six (hn : threshold ≤ N) :
    2 * pairWave N 6 + 12 * B90N09.rank N 5 ≤ 3 * limit N + B90N09.mass N ↔
    pairWave N 4 ≤ limit N := by
  rw [← B90N09.four_six hn]
  constructor <;> intro h <;> linarith only [h]

/-- All inequalities are necessary at the very same counterexample. -/
theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.766482384404994572551 * H N + Best92.reserve N + (B90N16.spare N).card < (B b170 N:ℝ) ∧
    limit N < pairWave N 4 ∧
    0.301517487501542803 * H N ≤ Ledger90.cost N ∧
    ((missed N).card:ℝ) ≤ (0.000003439258 + 2.5e-100) * H N ∧
    |difference N| ≤ (0.000041271096 + 30/10^100 + 12/10^107) * H N ∧
    Ledger90.receipts N + B90N04.discount N + B90N04.slack N < 0.49887600630627269325 * H N + 0.047584 * A88N02.mixedPairs N ∧
    0.097513355905906729 * H N + A90N12.bonus N + A90N14.prefixCredit N <
      Bill88.net N (Reduce88.survivor N) := by
  have hc := Best92.signed hn he
  rw [P01.split b170,Nat.cast_add] at hc
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  unfold limit
  exact ⟨by linarith only [hc,hd],by linarith only [hc,hd,Ledger90.wave hn he],
    by linarith only [charged hn he,hd],by linarith only [(missed_bounds hn he).2,hd],
    Correlation92.matched hn hd,
    by linarith only [A92N04.mixed_bound hn he,hg],
    by linarith only [A92N10.improved hn he,hg]⟩

def Remaining (N : ℕ) : Prop :=
  pairWave N 4 ≤ limit N ∨
  ¬ 0.301517487501542803 * H N ≤ Ledger90.cost N ∨
  (0.000003439258 + 2.5e-100) * H N < ((missed N).card:ℝ) ∨
  (0.000041271096 + 30/10^100 + 12/10^107) * H N < |difference N| ∨
  0.49887600630627269325 * H N + 0.047584 * A88N02.mixedPairs N ≤ Ledger90.receipts N + B90N04.discount N + B90N04.slack N ∨
  Bill88.net N (Reduce88.survivor N) ≤
    0.097513355905906729 * H N + A90N12.bonus N + A90N14.prefixCredit N ∨
  ¬ A92N20.restrictions (actual N) ∨
  Close91.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  obtain ⟨_,ha,hb,hm,hx,hc,hf⟩ := forced hn he hd
  rcases h with h|h|h|h|h|h|h|h
  · exact ha.not_ge h
  · exact h hb
  · exact hm.not_gt h
  · exact hx.not_gt h
  · exact hc.not_ge h
  · exact hf.not_ge h
  · exact (A92N20.point hn he h).not_ge hd
  · exact (Close91.point hn he h).not_ge hd

theorem from_six (hn : threshold ≤ N) (he : Even N)
    (h : 2 * pairWave N 6 + 12 * B90N09.rank N 5 ≤ 3 * limit N + B90N09.mass N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  point hn he (.inl ((six hn).mp h))

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := point hn he h
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩

#print axioms missed_bounds
#print axioms charged
#print axioms normalized
#print axioms rows
#print axioms point
#print axioms forced
#print axioms from_six
#print axioms printed
#print axioms public_point
end Article169.Close92

