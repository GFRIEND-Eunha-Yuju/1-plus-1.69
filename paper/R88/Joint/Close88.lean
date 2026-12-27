import Bill88
/-! All bounds through 'density' are unconditional. The two counting
theorems at the end still require one of the remaining estimates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Close88
open Real Charge55
open Close86 (gap)
open A88N04 (three)
open Reduce88 (survivor)
open Bill88 (net)
variable {N : ℕ}

theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 66.841366575971383557 * H N < Budget64.S N ∧
    Joint.Pooled N 1.528057371883846143 ∧ Budget64.rowFee N < 1.528057371883846143 :=
  Close86.rows N he hn


theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N ≤ 0.8073792 * H N ∧ Close87.left N ≤ 0.8723918978 * H N ∧
    Balance87.thinNet N ≤ 0.9546801678 * H N := by
  obtain ⟨h₁,h₂,_⟩ := A88N11.absolute hn he
  exact ⟨by linarith only [Bill88.absolute hn he,Bill88.saved_nn hn he],h₂,h₁⟩

theorem budget (hn : threshold ≤ N) (he : Even N) :
    0.232831611770805341 * H N < Close87.net N + 0.178 * gap N := by
  linarith only [Bill88.panel hn he,A88N14.unused_nn N]

theorem counts (hn : threshold ≤ N) (he : Even N) :
    0.168887616770805341 * H N < Cut87.bill N (three N) + 0.178 * gap N ∧
    0.091598747986103125 * H N < Cut87.bill N (survivor N) + 0.178 * gap N := by
  have h := Bill88.triples hn he
  have h' := Bill88.residual hn he
  unfold net at h h'
  have hf : 0.0003075 * H N ≤ Bill88.reserve N := by
    linarith only [Bill88.floor hn he,A78N17.plus_nonneg N,Balance87.credit_nn hn he]
  exact ⟨by linarith only [h,hf],by linarith only [h',hf]⟩

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.948806835791041241 * H N < ((three N).card:ℝ) + gap N ∧
    0.514599707787096207 * H N < ((survivor N).card:ℝ) + gap N := by
  have hs : three N ⊆ Panel87.remaining N := Finset.filter_subset _ _
  have ht : survivor N ⊆ Panel87.remaining N := Finset.Subset.trans Finset.sdiff_subset hs
  obtain ⟨h,h'⟩ := counts hn he
  exact ⟨by linarith only [h,Reduce88.subset_price hn hs,P13.hpos (above hn)],
    by linarith only [h',Reduce88.subset_price hn ht,P13.hpos (above hn)]⟩

def Remaining (N : ℕ) : Prop :=
  net N (survivor N) ≤ 0.091291247986103125 * H N ∨
  net N (three N) ≤ 0.168580116770805341 * H N ∨
  Close87.net N ≤ 0.232831611770805341 * H N + A88N14.unusedError N ∨
  Close87.left N ≤ 0.309524307657205341 * H N + A88N14.unusedError N ∨
  Close87.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  rcases h with h|h|h|h|h
  · linarith only [h,Bill88.residual hn he]
  · linarith only [h,Bill88.triples hn he]
  · linarith only [h,Bill88.panel hn he]
  · linarith only [h,Bill88.left hn he]
  exact sub_pos.mpr (Close87.point hn he h)

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : ((survivor N).card:ℝ) ≤ 0.514599707787096207 * H N ∨
      ((three N).card:ℝ) ≤ 0.948806835791041241 * H N ∨
      0.574547588229194659 * H N ≤ Bill88.saved N + A88N14.unusedError N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  rcases h with h|h|h
  · linarith only [h,(density hn he).2]
  · linarith only [h,(density hn he).1]
  linarith only [h,Bill88.panel hn he,Bill88.absolute hn he]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.514599707787096207 * H N < ((survivor N).card:ℝ) ∧
    0.948806835791041241 * H N < ((three N).card:ℝ) ∧
    Bill88.saved N + A88N14.unusedError N < 0.574547588229194659 * H N ∧
    ¬ Remaining N := by
  have h := mt (sufficient hn he) (not_lt.mpr hd)
  push Not at h
  exact ⟨h.1,h.2.1,h.2.2,mt (point hn he) (not_lt.mpr hd)⟩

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
#print axioms absolute
#print axioms budget
#print axioms density
#print axioms obstruction
#print axioms printed
#print axioms public_point
end Article169.Close88
