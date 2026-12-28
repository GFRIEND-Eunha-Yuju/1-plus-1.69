import Rows93
import Count93
import Shell93
import A93N08
import A93N05
import A93N14
import Frontier92
import Close92

/-! Pointwise lower bounds with a common normalization. The final implication
requires a uniform proof of at least one of the stated tests at each even N. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Close93
open Close86 (gap)
open A90N09.Coupled (pairWave)
open B90N09 (rank)
variable {N : ℕ}

def fourth (N : ℕ) :=
  0.42554931644942322036 * H N + 8 * Best93.credit N + 4 * rank N 5 +
    A93N08.rebate N + 8 * (A93N10.hits N).card

theorem wave (hn : threshold ≤ N) (he : Even N) :
    fourth N < pairWave N 4 + 8 * gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold fourth gap
  linarith only [hr, Best93.signed hn he, A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2, (A93N08.joint hn he).1, P13.hpos (above hn)]

def cost (N : ℕ) :=
  ((A93N11.excess N).card:ℝ) - 2 * (A93N10.hits N).card

theorem simultaneous (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.00063478112540726897193 * H N < cost N ∧
    cost N < 0.000925723264897430489674 * H N ∧
    Rows93.limit N < Rows93.ranks N ∧ Rows93.cap N < Top.total N ∧
    fourth N < pairWave N 4 ∧ 0 < A93N14.risk N ∧
    0.097640389027578939 * H N + A90N12.bonus N + A90N14.prefixCredit N <
      Bill88.net N (Reduce88.survivor N) := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  obtain ⟨h,k⟩ := Shell93.interval hn he
  unfold cost
  exact ⟨by linarith only [h,hd],
    by linarith only [k,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card],
    by linarith only [hd,Rows93.ranked hn he],by linarith only [hd,Rows93.margin hn he],
    by linarith only [hg,wave hn he],by linarith only [hg,A93N14.margin hn he],
    A93N05.forced hn he hd⟩

def Remaining (N : ℕ) : Prop :=
  cost N ≤ 0.00063478112540726897193 * H N ∨
  Rows93.ranks N ≤ Rows93.limit N ∨ Top.total N ≤ Rows93.cap N ∨
  pairWave N 4 ≤ fourth N ∨ A93N14.risk N ≤ 0 ∨
  Bill88.net N (Reduce88.survivor N) ≤
    0.097640389027578939 * H N + A90N12.bonus N + A90N14.prefixCredit N ∨
  Close92.Remaining N

-- Restrict a slow name-style lint to avoid reducing the nested alternatives.
set_option linter.constructorNameAsVariable false in
theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  obtain ⟨a,_,b,c,d,e,f⟩ := simultaneous hn he hd
  apply h.elim (not_le.mpr a)
  intro h₁
  apply h₁.elim (not_le.mpr b)
  intro h₂
  apply h₂.elim (not_le.mpr c)
  intro h₃
  apply h₃.elim (not_le.mpr d)
  intro h₄
  apply h₄.elim (not_le.mpr e)
  intro h₅
  exact h₅.elim (not_le.mpr f) (fun u ↦ (not_lt.mpr hd) (Close92.point hn he u))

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

#print axioms wave
#print axioms simultaneous
#print axioms printed
#print axioms public_point
end Article169.Close93
