import C15Row
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R6

/-- A single reference height works for *all* nonzero modes and all
sufficiently large evaluation heights, for either type of spectrum. -/
theorem W_scale (ν : ℂ) (y : ℝ) (_hy : 0 ≤ y) (n : ℕ) :
    ‖W0 ν (4*Real.pi*n*y)‖ =
      2 * Real.sqrt n * Real.sqrt y * ‖besselK ν (2*Real.pi*y*n)‖ := by
  rw [W0,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show 4*Real.pi*(n:ℝ)*y/Real.pi = 4*(n:ℝ)*y by field_simp,
    show 4*Real.pi*(n:ℝ)*y/2 = 2*Real.pi*y*n by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  norm_num

def High (ν : ℂ) : Prop :=
  ∃ l D Y : ℝ, 0 < l ∧ 0 < D ∧ 0 < Y ∧ ∀ y : ℝ, Y ≤ y →
    ∀ n : ℕ, 0 < n → ‖W0 ν (4*Real.pi*n*y)‖ ≤
      D / Real.sqrt y * ‖W0 ν (4*Real.pi*n*l)‖

theorem high_osc (t : ℝ) : High (Complex.I*t) := by
  obtain ⟨A,c,R,hA,hc,hr⟩ := Lower.eventual_lower t
  obtain ⟨l,hl⟩ := exists_gt (max 0 (R / (2*Real.pi)))
  have hp := (max_lt_iff.mp hl).1
  have hlt : R < 2*Real.pi*l := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp (max_lt_iff.mp hl).2
  refine ⟨l,1/(Real.pi*Real.sqrt l*c),2*l*A,hp,by positivity,by positivity,?_⟩
  intro y hy n hn
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hlo := hr (2*Real.pi*l*n) (hlt.trans_le
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn : 1 ≤ (n:ℝ))))
  have hhi := Review208.bessel_decay t (by positivity : 0 < 2*Real.pi*y) hn
  have hex : Real.exp (-(2*Real.pi*y/2)) ^ n ≤ Real.exp (-(2*Real.pi*l*n)*A) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hy
      (by positivity : 0 ≤ Real.pi*(n:ℝ))]
  rw [W_scale _ _ hy'.le, W_scale _ _ hp.le]
  refine (mul_le_mul_of_nonneg_left (hhi.trans (mul_le_mul_of_nonneg_right hex
    (by positivity))) (by positivity : 0 ≤ 2*Real.sqrt (n:ℝ)*Real.sqrt y)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2*Real.sqrt (n:ℝ)*Real.sqrt l))
    (by positivity))
  apply le_of_eq
  have hsy := Real.sq_sqrt hy'.le
  have hs : 0 < Real.sqrt y := by positivity
  have hsl : 0 < Real.sqrt l := by positivity
  field_simp
  rw [hsy]

theorem high_real {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : High t := by
  refine ⟨1,1,1,one_pos,one_pos,one_pos,?_⟩
  intro y hy n hn
  have hy' : 0 < y := by linarith
  have hw : 1 ≤ 2*Real.pi*(n:ℝ) := by
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_gt_three]
  have hz : y - 1 ≤ 2*Real.pi*y*n - 2*Real.pi*1*n := by
    linarith only [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hy)]
  have h := K_drop ht hu (by positivity : 0 < 2*Real.pi*1*(n:ℝ))
    (show 2*Real.pi*1*(n:ℝ) ≤ 2*Real.pi*y*n by linarith)
  have he : Real.exp (2*Real.pi*1*(n:ℝ) - 2*Real.pi*y*n) ≤ 1/y := by
    rw [← neg_sub, Real.exp_neg,one_div]
    have hle := Real.add_one_le_exp (2*Real.pi*y*(n:ℝ) - 2*Real.pi*1*n)
    exact inv_anti₀ hy' (by linarith)
  rw [W_scale _ _ hy'.le,W_scale _ _ zero_le_one, Real.sqrt_one]
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right he
    (norm_nonneg _))) (by positivity : 0 ≤ 2*Real.sqrt (n:ℝ)*Real.sqrt y)).trans ?_
  apply le_of_eq
  have hs : 0 < Real.sqrt y := by positivity
  field_simp
  rw [Real.sq_sqrt hy'.le]

theorem high_spec {a : ℝ} (ha : 0 < a) : High (Complex.I * spec a) := by
  by_cases he : a < 1/4
  · obtain ⟨_,hp,hs,hu,_⟩ := exceptional_param ha he
    rw [hp]
    exact high_real hs.le (by linarith)
  · simp only [spec, ite_eq_right he]
    exact high_osc _
#print axioms high_spec
end R6
end GoldbachBelowTwo.Hydra051.Independent
