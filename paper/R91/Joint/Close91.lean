import Best91
import B90N04
import B90N09
import B90N10
import B90N11
import B90N15

/-! Independent unconditional row and counting estimates, followed by
a pointwise test for the exponent required in the article. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Close91
open Close86 (gap)
open A90N09.Coupled (pairWave)
variable {N : ℕ}

theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 66.841536565495886736 * H N < Budget64.S N ∧
    Joint.Pooled N 1.528047928021373745 ∧ Budget64.rowFee N < 1.528047928021373745 := by
  refine ⟨(Close90.rows N he hn).1,?_⟩
  rw [← Nero.e] at hn
  exact ⟨B90N11.positive hn he,B90N11.rows hn he⟩

def limit (N : ℕ) : ℝ :=
  0.407458094115564081072 * H N + 16/3 * A78N17.plus00 N

theorem six (hn : threshold ≤ N) :
    2 * pairWave N 6 + 12 * B90N09.rank N 5 ≤ 3 * limit N + B90N09.mass N ↔
    pairWave N 4 ≤ limit N := by
  rw [← B90N09.four_six hn]
  constructor <;> intro h <;> linarith only [h]

/-- All inequalities are necessary at the very same counterexample. -/
theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.764287863935787836134 * H N + 2/3 * A78N17.plus00 N < (B b170 N:ℝ) ∧
    limit N < pairWave N 4 ∧
    0.300782551175387674 * H N ≤ Ledger90.cost N ∧
    Ledger90.receipts N + B90N04.discount N + B90N04.slack N < 0.50160274603694684925 * H N ∧
    0.097509403267228839 * H N + A90N12.bonus N + A90N14.prefixCredit N <
      Bill88.net N (Reduce88.survivor N) := by
  have hc := Best91.signed hn he
  rw [P01.split b170,Nat.cast_add] at hc
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  unfold limit
  exact ⟨by linarith only [hc,hd],by linarith only [hc,hd,Ledger90.wave hn he],
    by linarith only [B90N15.signed hn he,hd],
    by linarith only [B90N04.simultaneous hn he,hg],
    by linarith only [B90N10.survivor_sharp hn he,hg]⟩

def Remaining (N : ℕ) : Prop :=
  pairWave N 4 ≤ limit N ∨
  ¬ 0.300782551175387674 * H N ≤ Ledger90.cost N ∨
  0.50160274603694684925 * H N ≤ Ledger90.receipts N + B90N04.discount N + B90N04.slack N ∨
  Bill88.net N (Reduce88.survivor N) ≤
    0.097509403267228839 * H N + A90N12.bonus N + A90N14.prefixCredit N ∨
  Close90.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  obtain ⟨_,ha,hb,hc,hf⟩ := forced hn he hd
  rcases h with h|h|h|h|h
  · exact ha.not_ge h
  · exact h hb
  · exact hc.not_ge h
  · exact hf.not_ge h
  · exact (Close90.point hn he h).not_ge hd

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

#print axioms rows
#print axioms point
#print axioms forced
#print axioms from_six
#print axioms printed
#print axioms public_point
end Article169.Close91

