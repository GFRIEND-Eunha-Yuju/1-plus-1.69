import Correlation92
import A92N16
import A92N18
import A92N08
import Union92

/-! The moving-cut score has an unconditional lower bound before counting
D12. Its upper comparison uses the genuinely clean two-factor rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Best92
open Finset Real
open A90N18 (Y)
open Reverse92 (score)
open Sift V04 Charge55 GoldbachBelowTwo.Sieve
open A90N18 (Y_lt joint_product)
open A92N18 (scored)
open A92N16 (recovery)
variable {N : ℕ}

def reserve (N : ℕ) :=
  2/3 * A78N17.plus00 N + Union92.liftSum N / 36 +
  recovery N (B90N16.tailS N) (Tail90.tailT N) / 6

theorem reserve_nn (hn : threshold ≤ N) : 0 ≤ reserve N := by
  unfold reserve
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))
    (div_nonneg (Union92.lift_nn N) (by norm_num)))
    (div_nonneg (A92N16.recovery_nn hn _ _) (by norm_num))

theorem shared (hn : threshold ≤ N) (he : Even N) :
    (2 * 0.999778930155677 - 1.475380470444727869391 - 0.188531767166932454/3) * BE11.base N +
      (1.710753537229264/3 - 5.04e-13 - 4e-61 - 4.900001e-12) * H N +
      4/3 * A78N17.plus00 N ≤ scored N := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold scored
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (A92N18.grid hn) hbase,
    A92N18.first hn he,A92N06.pair_price hn he,B90N06.corrected hn he,h1,h3]

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.522531937311758456 * H N + 5.95228075823478884 * (H N / log N) + 4/3 * A78N17.plus00 N < scored N := by
  have h := shared hn he
  unfold BE11.base at h
  have hp := P13.hpos (above hn)
  linarith only [h,D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    1.532971647325989145102 * H N + 2 * reserve N + 2 * H N / 10^107 < score N := by
  unfold score reserve
  have h := anchor hn he
  unfold scored at h
  linarith only [h,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    A92N06.boost hn he,Union92.combined hn,Union92.crowded_le hn,A92N08.short_bound hn he,B90N08.cross_lower hn he,
    A92N16.wing_bound hn he,Fine91.core_cap hn he,
    A92N16.tail_bound hn he,(B89N19.moments hn he).2,P13.hpos (above hn)]

theorem fresh (hn : threshold ≤ N) (he : Even N) :
    0.766485823662994572551 * H N + reserve N < ((B90N16.fresh N).card:ℝ) := by
  have h := lower hn he
  unfold score at h
  linarith only [h,B90N16.fresh_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.766485823662994572551 * H N + reserve N + (B90N16.spare N).card < (D12 N:ℝ) := by
  rw [← B90N16.two_split N,Nat.cast_add,add_comm ((B90N16.spare N).card:ℝ)]
  exact add_lt_add_left (fresh hn he) _

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.766485823662994572551 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,reserve_nn hn,Nat.cast_nonneg (α:=ℝ) (B90N16.spare N).card]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    0.053130221491652246551 * H N + reserve N + (B90N16.spare N).card <
      (D b170 N:ℝ) + A90N09.Coupled.pairWave N 4 / 8 := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,Ledger90.wave hn he]

#print axioms lower
#print axioms fresh
#print axioms signed
#print axioms chen
#print axioms wave


theorem log_cut :
    log ((1-0.476065731630651980572)/0.476065731630651980572) ≤ 0.095810298050624219575 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476065731630651980572) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580008 * H N < (D 0.9086363698108957 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.9086363698108957, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.9086363698108957) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',A90N09.refund_nn hn 0.476065731630651980572,P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.9086363698108957 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p9086363698108957 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.9086363698108957 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms chen
#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p9086363698108957
end Article169.Best92
