import Focus94
import Count94
import Pressure94
import A94N05
import A94N14

/-! Pointwise alternatives for the printed coefficient. The large-even
hypothesis and threshold stay unchanged. The disjunction is still open. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Close94
open A90N09.Coupled (pairWave)
open A94N02 (firstFour cap7)
variable {N : ℕ}

def narrow (N : ℕ) :=
  0.0006347812925552332091916531 * H N + 2 * (A93N10.hits N).card + A94N11.gain N

theorem simultaneous (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Deviation94.deviation N + Deviation94.extra N < 4.074902571061e-7 * Deviation94.main N ∧
    Pressure94.limit N < Pressure94.lowerCost N ∧
    Cover94.harvest N < ((3439258:ℝ)/10^12 + 3/10^99) * H N ∧
    Focus94.limit N < Rows93.ranks N ∧ Focus94.limit N < firstFour N + cap7 N ∧
    Focus94.balance N < A90N09.Joint.mass N * (B90N09.box N).card ∧
    Best94.waveLimit N < pairWave N 4 ∧
    narrow N < ((A93N11.excess N).card:ℝ) ∧
    0.010328235740672256 * H N < A93N14.risk N ∧
    0.097675481764311759 * H N + A90N12.bonus N + A90N14.prefixCredit N <
      Bill88.net N (Reduce88.survivor N) := by
  have hg : Close86.gap N ≤ 0 := sub_nonpos.mpr hd
  exact ⟨Deviation94.failure hn he hd,
    lt_of_not_ge fun h ↦ (not_lt.mpr hd) (Pressure94.point hn he h),
    lt_of_not_ge fun h ↦ (not_lt.mpr hd) (Cover94.point hn he h),
    by linarith only [hd,Focus94.ranked hn he],
    by linarith only [hd,Focus94.four hn he],
    by linarith only [hd,Focus94.euler hn he],
    by linarith only [hg,Best94.wave hn he],
    lt_of_not_ge fun h ↦ (not_lt.mpr hd) (A94N11.point hn he h),
    (A94N14.risk_test hn he).resolve_left (not_lt.mpr hd),
    (A94N05.forced hn he hd).1⟩

def Remaining (N : ℕ) : Prop :=
  4.074902571061e-7 * Deviation94.main N ≤ Deviation94.deviation N + Deviation94.extra N ∨
  Pressure94.lowerCost N ≤ Pressure94.limit N ∨
  ((3439258:ℝ)/10^12 + 3/10^99) * H N ≤ Cover94.harvest N ∨
  Rows93.ranks N ≤ Focus94.limit N ∨ firstFour N + cap7 N ≤ Focus94.limit N ∨
  A90N09.Joint.mass N * (B90N09.box N).card ≤ Focus94.balance N ∨
  pairWave N 4 ≤ Best94.waveLimit N ∨ ((A93N11.excess N).card:ℝ) ≤ narrow N ∨
  A93N14.risk N ≤ 0.010328235740672256 * H N ∨
  Bill88.net N (Reduce88.survivor N) ≤
    0.097675481764311759 * H N + A90N12.bonus N + A90N14.prefixCredit N ∨
  A94N19.Remaining N

set_option linter.constructorNameAsVariable false in
theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  obtain ⟨a,b,c,d,e,f,g,i,j,k⟩ := simultaneous hn he hd
  unfold Remaining at h
  have h₁ := h.resolve_left (not_le.mpr a)
  have h₂ := h₁.resolve_left (not_le.mpr b)
  have h₃ := h₂.resolve_left (not_le.mpr c)
  have h₄ := h₃.resolve_left (not_le.mpr d)
  have h₅ := h₄.resolve_left (not_le.mpr e)
  have h₆ := h₅.resolve_left (not_le.mpr f)
  have h₇ := h₆.resolve_left (not_le.mpr g)
  have h₈ := h₇.resolve_left (not_le.mpr i)
  have h₉ := h₈.resolve_left (not_le.mpr j)
  exact (not_lt.mpr hd) (A94N19.merged_point hn he (h₉.resolve_left (not_le.mpr k)))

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

#print axioms simultaneous
#print axioms printed
#print axioms public_point
end Article169.Close94
