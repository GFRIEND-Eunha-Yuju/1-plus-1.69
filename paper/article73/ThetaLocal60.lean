import ThetaBase60

/-! Passage from compact real parameter sets to the whole line, and the
horizontal parameters used by the theta family (including the dummy height). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
open scoped Topology UpperHalfPlane
open Set Filter Review208 GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.ThetaBase60

/-- Clamp only the first argument to a compact interval around the point.
The complex argument remains unrestricted, so the conclusion is joint continuity. -/
theorem local_joint (F : ℝ → ℂ → ℂ)
    (h : ∀ K : Set ℝ, IsCompact K → Continuous (fun p : K × ℂ ↦ F p.1.val p.2)) :
    Continuous (fun p : ℝ × ℂ ↦ F p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let a := p.1 - 1
  let b := p.1 + 1
  have ha : a < p.1 := sub_one_lt _
  have hb : p.1 < b := lt_add_one _
  have hab : a ≤ b := (ha.trans hb).le
  have hp : Continuous (fun q : ℝ × ℂ ↦ (projIcc a b hab q.1, q.2)) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have hnear : ∀ᶠ q : ℝ × ℂ in 𝓝 p, q.1 ∈ Icc a b :=
    (continuous_fst.tendsto p) (Icc_mem_nhds ha hb)
  have hc := (h (Icc a b) isCompact_Icc).comp hp
  refine hc.continuousAt.congr ?_
  filter_upwards [hnear] with q hq
  change F (projIcc a b hab q.1).val q.2 = F q.1 q.2
  rw [projIcc_of_mem hab hq]

/-- At `k = 0`, `horizontal` uses the constant point `I`. -/
theorem line_cont (k : ℕ) : Continuous (line k) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  by_cases hk : 0 < k
  · simp only [Function.comp_def, line, one_smul, coe_horizontal hk]
    exact Complex.continuous_ofReal.add continuous_const
  · simp only [Function.comp_def, line, one_smul, horizontal, dite_eq_right hk]
    exact continuous_const

/-- The imaginary part is independent of the horizontal parameter at every index. -/
theorem line_im (k : ℕ) (x : ℝ) : (line k x).im = (line k 0).im := by
  by_cases hk : 0 < k
  · simp only [line, one_smul, ← UpperHalfPlane.coe_im, coe_horizontal hk,
      Complex.add_im, Complex.ofReal_im]
  · simp only [line, one_smul, horizontal, dite_eq_right hk]

#print axioms local_joint
#print axioms line_cont
#print axioms line_im
end GoldbachBelowTwo.Hydra051.ThetaBase60
