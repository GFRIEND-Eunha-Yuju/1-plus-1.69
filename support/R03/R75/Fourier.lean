import R75.Envelope
set_option autoImplicit false
open Set MeasureTheory
namespace R75
/-- The numerator before the hyperbolic change of variables is bounded by
3 and by 5/w². No division by w at zero is required. -/
def Cut (Y R : ℝ) (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc 0 R) ∧ ∀ w ∈ Icc 0 R,
    F w * Real.sqrt (Y^2 + w^2) ≤ 3 ∧ F w * Real.sqrt (Y^2 + w^2) * w^2 ≤ 5

theorem cut_envelope {Y R : ℝ} {F : ℝ → ℝ} (hy : 0 < Y) (hr : 1 ≤ R)
    (h : Cut Y R F) : Envelope Y R F := by
  have low (w : ℝ) : max Y w ≤ Real.sqrt (Y^2+w^2) := by
    apply max_le <;> apply Real.le_sqrt_of_sq_le <;> nlinarith [sq_nonneg w,sq_nonneg Y]
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro w hw
    apply (le_div_iff₀ hy).mpr
    rcases le_total 0 (F w) with h0|h0
    · exact (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (low w)) h0).trans (h.2 w hw).1
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 hy.le).trans (by norm_num)
  · intro w hw
    apply (le_div_iff₀ (hy.trans_le hw.1)).mpr
    rcases le_total 0 (F w) with h0|h0
    · exact (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (low w)) h0).trans
        (h.2 w ⟨hy.le.trans hw.1,hw.2.trans hr⟩).1
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 (hy.le.trans hw.1)).trans (by norm_num)
  · intro w hw
    have hw0 := zero_lt_one.trans_le hw.1
    rw [le_div_iff₀ (by positivity : 0 < w^2), le_div_iff₀ (by positivity : 0 < max 1 Y)]
    have hmax : max 1 Y ≤ Real.sqrt (Y^2+w^2) :=
      (max_le (hw.1.trans (le_max_right Y w)) (le_max_left _ _)).trans (low w)
    rcases le_total 0 (F w) with h0|h0
    · rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax h0) (sq_nonneg w)).trans
        (h.2 w ⟨hw0.le,hw.2⟩).2
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg w))
        (by positivity : 0 ≤ max 1 Y)).trans (by norm_num)

def FourierCut (Y U : ℝ) := ∀ ε : ℝ, 0 < ε → ∃ (R : ℝ) (F : ℝ → ℝ), 1 ≤ R ∧
  Cut Y R F ∧ U ≤ 8 * (∫ w in (0:ℝ)..R, F w) + ε

theorem global_bound {Y U : ℝ} (hy : 0 < Y) (h : FourierCut Y U) :
    U ≤ 128 * ((1 + |Real.log Y|) / (1 + Y)) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R,F,hr,hF,hu⟩ := h ε hε
  exact hu.trans (add_le_add_left (cap hy hr (cut_envelope hy hr hF)) ε)
end R75
