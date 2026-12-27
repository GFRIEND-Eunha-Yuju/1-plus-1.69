import Harmonic81
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Finset Real LeanLab.PNTPort.DirichletZF
open scoped Classical
namespace Article169.Gap81

variable {b : ℕ} {χ : DirichletCharacter ℂ b}

open Filter
open scoped LSeries.notation Topology

lemma tail [NeZero b] (hc : χ ≠ 1) {X Y : ℕ} (hx : 1 ≤ X) (hy : X ≤ Y)
    {s : ℝ} (hs : 1 < s) :
    finiteL χ X s - 2 * (b:ℝ) / X ≤ finiteL χ Y s := by
  let w (i : ℕ) := 1 / ((max X i:ℕ):ℝ)^s
  have hs0 := zero_le_one.trans hs.le
  have a := abel (fun i => -v χ i) (B:=(b:ℝ)) (fun n => by
    rw [sum_neg_distrib]
    exact (neg_le_abs _).trans (partial_bound hc n)) (hx.trans hy) w
    (by intros; unfold w; positivity) (by
      intro i hi j hj hij
      apply one_div_le_one_div_of_le
      · positivity
      exact rpow_le_rpow (by positivity) (by exact_mod_cast max_le_max_left X hij) hs0)
  simp only [neg_mul,sum_neg_distrib] at a
  have e : finiteL χ Y s - (∑ i ∈ Icc 1 Y, v χ i * w i) =
      finiteL χ X s - (∑ i ∈ Icc 1 X, v χ i) * w 1 := by
    simp only [finiteL, sum_mul, ← sum_sub_distrib]
    symm
    calc
      _ = ∑ i ∈ Icc 1 X, (v χ i / (i:ℝ)^s - v χ i * w i) := by
        refine sum_congr rfl fun i hi => ?_
        simp only [w,max_eq_left hx,max_eq_left (mem_Icc.mp hi).2]
      _ = _ := by
        apply sum_subset (Icc_subset_Icc_right hy)
        intro i hi h
        have hh : X < i := lt_of_not_ge fun hh => h (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hh⟩)
        simp only [w,max_eq_right hh.le,div_eq_mul_inv,one_mul,sub_self]
  have hw : w 1 ≤ 1 / (X:ℝ) := by
    simp only [w,max_eq_left hx]
    apply one_div_le_one_div_of_le (by positivity)
    simpa using rpow_le_rpow_of_exponent_le (show 1 ≤ (X:ℝ) by exact_mod_cast hx) hs.le
  have l := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (partial_bound hc X))
    (show 0 ≤ w 1 by unfold w; positivity)
  have u := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg b)
  nth_rw 2 [mul_one_div] at u
  rw [mul_div_assoc]
  linarith

lemma limit [NeZero b] (χ : DirichletCharacter ℂ b) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun Y => finiteL χ Y s) atTop (𝓝 (DirichletCharacter.LFunction χ s).re) := by
  have hsc : 1 < (s : ℂ).re := hs
  rw [DirichletCharacter.LFunction_eq_LSeries χ hsc]
  have hS : LSeriesSummable ↗χ (s:ℂ) :=
    (DirichletCharacter.LSeriesSummable_iff (NeZero.ne b) χ).mpr hsc
  have t := Complex.continuous_re.continuousAt.tendsto.comp
    (hS.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  apply t.congr'
  filter_upwards with n
  change (∑ i ∈ range (n+1), LSeries.term ↗χ (s:ℂ) i).re = _
  rw [sum_range_succ',finiteL,← Finset.Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  simp only [LSeries.term_def,ite_true,Nat.add_sub_cancel,add_zero,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : 0 < ((i+1:ℕ):ℝ) := by positivity
  rw [if_neg (by omega),← Complex.ofReal_natCast (i+1), ← Complex.ofReal_cpow h.le,
    Complex.div_ofReal_re]
  rw [Nat.add_comm 1 i]
  rfl

lemma tail_one [NeZero b] (hc : χ ≠ 1) {X : ℕ} (hx : 1 ≤ X) :
    finiteL χ X 1 - 2 * (b:ℝ) / X ≤ (DirichletCharacter.LFunction χ 1).re := by
  have a : Continuous (fun s : ℝ => finiteL χ X s - 2 * (b:ℝ) / X) := by
    apply Continuous.sub _ continuous_const
    refine continuous_finsetSum (f:=fun i s => v χ i / (i:ℝ)^s) (Icc 1 X) ?_
    intro i hi
    have h := (mem_Icc.mp hi).1
    exact continuous_const.div (continuous_const_rpow (by positivity)) (fun s => (Real.rpow_pos_of_pos (by positivity : 0 < (i:ℝ)) s).ne')
  have c : Continuous (fun s : ℝ => (DirichletCharacter.LFunction χ s).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hc).continuous.comp
      Complex.continuous_ofReal)
  rw [← Complex.ofReal_one]
  apply le_of_tendsto_of_tendsto
    (a.continuousWithinAt (s:=Set.Ioi 1) (x:=1)).tendsto c.continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine ge_of_tendsto (limit χ hs) ?_
  filter_upwards [eventually_ge_atTop X] with Y hy
  exact tail hc hx hy hs

