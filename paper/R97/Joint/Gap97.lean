import Score97
import A97N01
import A97N02
import A97N07
import A97N11

/-! Three independent prices for the original coefficient. Each suffices
pointwise. No assumption that the best price has the required sign. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.Gap97
open Finset Real
open A95N02 (far)
open B95N17 (actual)
variable {N : ℕ}

def credit (N : ℕ) := ((far N).card:ℝ) + B95N09.refund N + Score97.savedCredit N

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N :=
  add_nonneg (add_nonneg (Nat.cast_nonneg _) (B95N09.refund_nn hn he)) (Score97.saved_nn hn he)

theorem far_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (credit N - 2.086567759589232816427130357660792 * H N) < (D b170 N:ℝ) := by
  have h := Score97.chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold credit
  linarith only [h,B95N09.two_price hn he]

def fee (N : ℕ) := ((actual N).card:ℝ) - (Risk96.limit N + A97N11.increment N)
def deficit (N : ℕ) := min (min (fee N) (A97N07.deficit N)) (2.086567759589232816427130357660792 * H N - credit N)

theorem combined (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - deficit N < (D b170 N:ℝ) := by
  rw [sub_lt_comm,deficit,lt_min_iff,lt_min_iff]
  unfold fee
  refine ⟨⟨?_, sub_lt_comm.mp (A97N07.combined hn he)⟩,?_⟩
  · linarith only [A97N11.margin hn he]
  · linarith only [far_margin hn he]

theorem strict (hn : threshold ≤ N) (he : Even N) :
    deficit N < ((actual N).card:ℝ) - Risk96.limit N := by
  have h : deficit N ≤ fee N := le_trans (min_le_left _ _) (min_le_left _ _)
  unfold fee at h
  linarith only [h,A97N11.increment_pos hn he]

theorem gap (hn : threshold ≤ N) (he : Even N) :
    deficit N ≤ min (2.086567759589232816427130357660792 * H N - credit N)
      (min (2.387888726654505781525 * H N - A97N07.kept N Narrow96.paperCut)
        (3.075307217252253845879572411 * H N - A97N01.best N - A97N11.increment N)) := by
  refine le_min (min_le_right _ _) (le_min ?_ ?_)
  · have h : deficit N ≤ A97N07.deficit N := le_trans (min_le_left _ _) (min_le_right _ _)
    exact h.trans (lt_min_iff.mp (A97N07.combined_both hn he)).2.le
  · have h : deficit N ≤ fee N := le_trans (min_le_left _ _) (min_le_left _ _)
    unfold fee at h
    linarith only [h,A97N01.risk hn he]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hf : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0 < deficit N ∧ credit N < 2.086567759589232816427130357660792 * H N ∧
    Risk96.limit N + A97N11.increment N < ((actual N).card:ℝ) ∧
    ∀ l t : ℝ, 1/6 ≤ l → l ≤ t → t ≤ 0.41175 →
      A97N02.available l t * H N + A97N02.allowance N l t < ((A97N02.core N l t).card:ℝ) := by
  refine ⟨?_,?_,?_,(A97N02.forced hn he).resolve_left (not_lt.mpr hf)⟩
  · linarith only [hf,combined hn he]
  · linarith only [hf,far_margin hn he]
  · linarith only [hf,A97N11.margin hn he]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N → deficit N ≤ 0) : Statement312 := by
  intro N he hn
  linarith only [combined hn he,h N he hn]

#print axioms far_margin
#print axioms combined
#print axioms strict
#print axioms gap
#print axioms forced
#print axioms article
end Article169.Gap97
