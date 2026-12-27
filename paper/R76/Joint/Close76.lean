import Sieve76
import Middle76
import B76N18

/-! Each inequality suffices separately, at the printed threshold.
The lower estimates below are unconditional. The upper estimates
in Remaining are still hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Close76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open Filter

def singleCost (N : ℕ) : ℝ := Short76.cost N + (B76N18.single N).card

theorem single_count (hn : threshold ≤ N) (he : Even N) :
    2.09694215156175310 * H N + 0.6370625970131294 * (H N / Real.log N) -
      (3592432402273/119878800000 + 50.4) * totalErr N - singleCost N < (D b170 N:ℝ) := by
  have ht : ((Band59.short N).card:ℝ) + (A76N18.short N).card ≤ D b170 N := by
    exact_mod_cast A76N18.lower_count hn (show A76N18.index ≤ b170 by norm_num [A76N18.index,b170])
  unfold singleCost
  linarith only [Fusion76.short hn he,B76N18.short_single hn he,ht]

theorem short_count (hn : threshold ≤ N) (he : Even N) :
    0.62876351077119910 * H N + 0.6362587925065194 * (H N / Real.log N) -
      (3592432402273/119878800000 + 9) * totalErr N - Short76.cost N < (D b170 N:ℝ) :=
  (Fusion76.short hn he).trans_le (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))

def Remaining (N : ℕ) : Prop :=
  Short76.cost N + (3592432402273/119878800000 + 9) * totalErr N ≤
    0.62876007151319910 * H N + 0.6362587925065194 * (H N / Real.log N) ∨
  singleCost N + (3592432402273/119878800000 + 50.4) * totalErr N ≤
    2.09693871230375310 * H N + 0.6370625970131294 * (H N / Real.log N) ∨
  Short76.cost N + Clip76.burden N + 50.069 * totalErr N ≤
    3.36429452206611834 * H N + 3.32 * (H N / Real.log N) ∨
  Short76.combined N + 69.49 * totalErr N ≤
    5.1311632573470163 * H N + 3.32 * (H N / Real.log N) ∨
  Middle76.charge N + (3592432402273/119878800000 + 9 + Middle76.error) * totalErr N ≤
    0.16531288559624810 * H N + 0.6362587925065194 * (H N / Real.log N) ∨
  Pool76.bill N + 40.504052400000585040524 * totalErr N ≤
    65.058934146837312873 * H N ∨
  Sieve76.low N + 280.481560800000585040524 * totalErr N ≤
    51.664658680067312873 * H N ∨
  Sieve76.marked N + 292.950788010000585040524 * totalErr N ≤
    19.033676890067312873 * H N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hshort := short_count hn he
  have hmid := Middle76.count hn he (show Band59.index ≤ b170 by norm_num [Band59.index,b170])
  rcases h with h|h|h|h|h|h|h|h
  · linarith only [h,hshort]
  · linarith only [h,single_count hn he]
  · linarith only [h,Fusion76.count hn he]
  · linarith only [h,Fusion76.combined hn he]
  · linarith only [h,hmid]
  · linarith only [h,Sieve76.count hn he]
  · linarith only [h,Sieve76.low_count hn he]
  · linarith only [h,Sieve76.marked_count hn he]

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

theorem obstruction : ∀ᶠ N : ℕ in atTop, Even N →
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
    0.62876007151319909 * H N < Short76.cost N ∧
    2.09693871230375309 * H N < singleCost N ∧
    3.36429452206611833 * H N < Short76.cost N + Clip76.burden N ∧
    5.1311632573470162 * H N < Short76.combined N ∧
    0.16531288559624809 * H N < Middle76.charge N ∧
    65.058934146837312872 * H N < Pool76.bill N ∧
    51.664658680067312872 * H N < Sieve76.low N ∧
    19.033676890067312872 * H N < Sieve76.marked N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he hf
  have hp := P13.hpos (above hn)
  have hs := Band55.small_error hn hb
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hshort := short_count hn he
  have hmid := Middle76.count hn he (show Band59.index ≤ b170 by norm_num [Band59.index,b170])
  unfold Middle76.error at hmid
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [hf,hp,hs,hq,hshort]
  · linarith only [hf,hp,hs,hq,single_count hn he]
  · linarith only [hf,hp,hs,hq,Fusion76.count hn he]
  · linarith only [hf,hp,hs,hq,Fusion76.combined hn he]
  · linarith only [hf,hp,hs,hq,hmid]
  · linarith only [hf,hp,hs,hq,Sieve76.count hn he]
  · linarith only [hf,hp,hs,hq,Sieve76.low_count hn he]
  · linarith only [hf,hp,hs,hq,Sieve76.marked_count hn he]

#print axioms public_point
#print axioms obstruction
end Article169.Close76
