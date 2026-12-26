import Route57.G01
import Route57.G02
import Route57.G03
import Route57.G04
import Route57.G05
import Route57.G09
import Route57.G10
import Route57.G15
import Route57.G19

/-! The unmarked logarithmic score gives a positive count with at most
three prime factors. The charge for the excluded sector remains explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000
open scoped Classical
namespace Article169.Richert57
open Finset Filter Sift Base57 Real
variable {N p i : ℕ}

theorem reciprocal (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, pay N q / ((q:ℝ)-1)) ≤
      0.2945 * (BL09.width i:ℝ) - (Range52.edge (i+1) - Range52.edge i - 1/10^10) := by
  refine le_trans ?_ (sub_le_sub
    (mul_le_mul_of_nonneg_left (BL09.band_numeric hn hi) (by norm_num : (0:ℝ) ≤ 0.2945))
    (BG03.lower hn hi))
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [BG01.pay_eq hn (mem_filter.mp hq).1]
  unfold V04.size y
  exact le_of_eq (by ring)

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.26847348709 * H N < Base57.total N := by
  rw [BG01.transpose hn]
  linarith only [Integrated56.ordinary_count hn he hb,BG10.upper_sharp hn he hb,P13.hpos (above hn)]

theorem many (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    1.508278017 * H N < ((candidates N).card : ℝ) := by
  linarith only [lower hn he hb,BG09.candidates_unconditional hn,P13.hpos (above hn)]

theorem properties (hp : p ∈ candidates N) :
    p.Prime ∧ p < N ∧ Squarefree (N-p) ∧
    1 ≤ (N-p).primeFactorsList.length ∧ (N-p).primeFactorsList.length ≤ 3 ∧
    ∀ q ∈ (N-p).primeFactors, 0.1165 < V04.size N q := by
  obtain ⟨hc,_,hpos⟩ := mem_filter.mp hp
  obtain ⟨hs,hc⟩ := mem_inter.mp hc
  have h := Exceptions.conditions hc (mem_filter.mp hs).2
  exact ⟨h.1,h.2.1,h.2.2.2.2,(BG19.candidate_rank hp).1,
    (BG19.candidate_rank hp).2,fun _ hq => BG19.factor_floor hpos hq⟩

theorem regular (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    1.508278017 * H N < (D b170 N:ℝ) + (OffDiagonal.count N:ℝ) + ((trios N).card:ℝ) := by
  linarith only [lower hn he hb,BG09.candidates_unconditional hn,BG05.split hn,P13.hpos (above hn)]

theorem residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.26847348708 * H N < 0.178 * (D b170 N:ℝ) +
      0.178 * (OffDiagonal.count N:ℝ) + due N := by
  linarith only [lower hn he hb,BG09.balance_dead_unconditional hn,
    (abs_le.mp (BE16.pair hn)).1,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : 0.178 * (OffDiagonal.count N:ℝ) + due N ≤ 0.26847287489 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [residual hn he hb,h,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    1.508278017 * H N < ((candidates N).card : ℝ) ∧
    0.26847348708 * H N < 0.178 * (D b170 N:ℝ) +
      0.178 * (OffDiagonal.count N:ℝ) + due N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨many hn he hb,residual hn he hb⟩

end Article169.Richert57
