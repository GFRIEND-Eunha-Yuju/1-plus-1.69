import Route52.Density52
import Route52.Tower52

/-! An all-level two-variable product bound for pre-sieved prime sets. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Mertens52
open Finset Real Density52
variable {P : Finset ℕ} {w z u e : ℝ}

theorem empty (hu : ∀ p ∈ P, u ≤ (p:ℝ)) (hw : w ≤ u) : sectionV P w = 1 := by
  have h : P.filter (fun p : ℕ => (p:ℝ) < w) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    exact (mem_filter.mp hp).2.not_ge (hw.trans (hu p (mem_filter.mp hp).1))
  simp [sectionV,h,Q11.density]

theorem large (hp : ∀ p ∈ P, Nat.Prime p) (hu : 4 ≤ u)
    (he : 0 ≤ e) (hlog : (1+e)*6.5 ≤ e * log u) (hw : u ≤ w) (hz : w ≤ z) :
    sectionV P w * log w ≤ (1+e) * (sectionV P z * log z) := by
  have hm := log_le_log (by linarith only [hu] : 0 < u) hw
  have hn : 0 ≤ sectionV P w := Q11.density_nonneg _ (fun p h => hp p (mem_filter.mp h).1)
  have h : log w ≤ (1+e) * (log w - 6.5) := by
    linarith only [hlog,mul_le_mul_of_nonneg_left hm he]
  refine le_trans (mul_le_mul_of_nonneg_left h hn) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (comparison hp (hu.trans hw) hz) (by positivity)

theorem all_levels (hp : ∀ p ∈ P, Nat.Prime p) (hu : 4 ≤ u)
    (hm : ∀ p ∈ P, u ≤ (p:ℝ)) (he : 0 ≤ e) (hlog : (1+e)*6.5 ≤ e*log u)
    (hw : 1 < w) (hz : w ≤ z) :
    sectionV P w ≤ (1+e) * (log z / log w) * sectionV P z := by
  have hl := log_pos hw
  have hw' := log_le_log (zero_lt_one.trans hw) hz
  suffices h : sectionV P w * log w ≤ (1+e) * (sectionV P z * log z) by
    rw [← mul_div_assoc,div_mul_eq_mul_div, le_div_iff₀ hl]
    convert h using 1
    ring
  rcases le_total u w with h|h
  · exact large hp hu he hlog h hz
  rw [empty hm h,one_mul]
  rcases le_total u z with h'|h'
  · have h₁ := large hp hu he hlog le_rfl h'
    rw [empty hm le_rfl,one_mul] at h₁
    exact (log_le_log (zero_lt_one.trans hw) h).trans h₁
  rw [empty hm h',one_mul]
  exact hw'.trans (le_mul_of_one_le_left (hl.le.trans hw') (by linarith))

def eps : ℝ := 4 / 10^10000
def start : ℕ := E 2 10000

theorem eps_bounds : 0 < eps ∧ eps ≤ 1/1000 := by
  have hu : (10:ℝ)^4 ≤ 10^10000 :=
    pow_le_pow_right₀ (by norm_num) (by decide)
  unfold eps
  exact ⟨by positivity, (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu).trans
    (by norm_num)⟩

theorem eps_nonneg : 0 ≤ eps := by unfold eps; positivity

private theorem sufficient {x y t : ℝ} (h : 2*x ≤ y) (hx : 0 < x)
    (he : t = 4 / x) (hb : t ≤ 1/1000) : (1+t)*6.5 ≤ t*y := by
  have ht : 0 ≤ t := by rw [he]; positivity
  have hh : t * x = 4 := by rw [he,div_mul_cancel₀ _ hx.ne']
  linarith only [mul_le_mul_of_nonneg_left h ht,hh,hb]

theorem threshold_product : (1+eps)*6.5 ≤ eps * log start := by
  apply sufficient (x:=(10:ℝ)^10000)
  · exact Tower52.large
  · positivity
  · rfl
  · exact And.right eps_bounds

theorem presieve (hp : ∀ p ∈ P, Nat.Prime p) (w z : ℝ) (hw : 1 < w) (hz : w ≤ z) :
    Q11.density ((P.filter (fun p => ¬p < start)).filter (fun p : ℕ => (p:ℝ) < w)) ≤
      (1+eps) * (log z / log w) *
      Q11.density ((P.filter (fun p => ¬p < start)).filter (fun p : ℕ => (p:ℝ) < z)) := by
  exact all_levels (e:=eps) (u:=(start:ℝ)) (P:=P.filter (fun p => ¬p < start))
    (fun p h => hp p (mem_filter.mp h).1) (by exact_mod_cast Tower52.four)
    (fun p h => Nat.cast_le.mpr (le_of_not_gt (mem_filter.mp h).2))
    eps_nonneg threshold_product hw hz

end Article169.Mertens52
