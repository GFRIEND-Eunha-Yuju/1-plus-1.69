import Route57.Richert57
import Route57.M01
import Route57.M02
import Route57.M03
import Route57.M05
import Route57.M06
import Route57.M07
import Route57.M08
import Route57.M09
import Route57.M10
import Route57.M14
import Route57.M15

/-! A lower bound obtained by distinguishing a divisor in the first band. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5200000
open scoped Classical
namespace Article169.AnchorPrice57
open Finset Filter Real Sift Anchor57
variable {N i p : ℕ}

theorem scale (hn : threshold ≤ N) (he : Even N) :
    0.99999999 * 12.9023389317 * H N ≤ BE11.base N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hm := Pair54.mass_lower hn
  have ha : 4 ≤ N := by
    have hx : (4:ℝ) ≤ N := by
      linarith only [K15.huge hn,log_le_sub_one_of_pos (by have := above hn; positivity : (0:ℝ)<N)]
    exact_mod_cast hx
  rw [Sharp54.mass_eq ha] at hm
  refine le_trans ?_ (mul_le_mul hm (BE03.density hn he)
    (by positivity) (BL01.mass_nonneg N))
  unfold H
  exact le_of_eq (by ring)

theorem band (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    paid N i ≤ 12.902353 * H N * 0.187682164 *
      ((BM10.cap i : ℝ) * (0.2945 * (BL09.width i : ℝ) -
        (Range52.edge (i+1) - Range52.edge i - 1/10^10))) + 6 * Charge55.totalErr N := by
  have hf := BM10.cap0 hi
  have hh := P13.hpos (above hn)
  have hw : (BL09.width 0 : ℝ) = 0.187682164 := by norm_num [BL09.width,List.getD]
  refine (BM03.paid hn he hi (BM10.factor hn hi) hf).trans ?_
  rw [hw]
  refine add_le_add ?_ (BM08.error hn he hi (BM06.eligible hn hi) (fun _ ht => BM07.size hn hi ht))
  refine (mul_le_mul_of_nonneg_left (Richert57.reciprocal hn hi) (by positivity)).trans_eq ?_
  ring

theorem cost (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, paid N i) ≤ 12.902353 * H N * 0.187682164 *
      0.206376260546 + 96 * Charge55.totalErr N := by
  have hh := P13.hpos (above hn)
  have h := sum_le_sum (s := range 16) (fun _ hi => band hn he (mem_range.mp hi))
  rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left BM10.numeric_sharp (by positivity))
    (le_of_eq (by norm_num; ring)))

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.161941388287 * H N < mass N := by
  rw [BM01.mass hn]
  linarith only [BE11.level0_lower hn he,scale hn he,BM15.explicit_error hn he,
    Band55.small_error hn hb,P13.hpos (above hn)]

theorem many (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.6110995784 * H N < ((survivors N).card:ℝ) := by
  linarith only [lower hn he hb,BM09.mass hn (fun _ hp => BM14.upper hn hp),P13.hpos (above hn)]

theorem residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.161941388286 * H N < 0.265 * (D b170 N:ℝ) + charge N 3 + charge N 4 := by
  have hu := BM09.balance hn (fun _ hp => BM14.upper hn hp)
    (fun _ hp => BM02.late hn hp) (fun _ hp => BM05.fits hn hp)
  linarith only [lower hn he hb,hu,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : charge N 3 + charge N 4 ≤ 0.16194047688 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [residual hn he hb,h,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.6110995784 * H N < ((survivors N).card:ℝ) ∧
    0.161941388286 * H N < 0.265 * (D b170 N:ℝ) + charge N 3 + charge N 4 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨many hn he hb,residual hn he hb⟩

end Article169.AnchorPrice57
