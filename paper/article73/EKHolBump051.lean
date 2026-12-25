import EKHolJoint051

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

/-- One nonnegative profile gives smooth tests supported in `[x, 2*x]` at every positive scale. -/
theorem small_bump : ∃ η : ℝ → ℝ, Continuous η ∧ (∀ y, 0 ≤ η y) ∧
    0 < η (3/2) ∧ tsupport η ⊆ Set.Icc (1 : ℝ) 2 ∧
    ∀ x : ℝ, 0 < x →
      ContDiff ℝ ∞ (fun t : ℝ => (η (t/x) : ℂ)) ∧
      HasCompactSupport (fun t : ℝ => (η (t/x) : ℂ)) ∧
      tsupport (fun t : ℝ => (η (t/x) : ℂ)) ⊆ Set.Ioi 0 := by
  let b : ContDiffBump ((3 : ℝ) / 2) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have hs : tsupport (b : ℝ → ℝ) ⊆ Set.Icc (1 : ℝ) 2 := by
    intro y hy
    rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hy
    change |y - 3 / 2| ≤ 1 / 2 at hy
    obtain ⟨hl, hu⟩ := abs_le.mp hy
    constructor <;> linarith
  refine ⟨b, b.continuous, b.nonneg',
    b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos), hs, ?_⟩
  intro x hx
  have hscale : ContDiff ℝ ∞ (fun t : ℝ ↦ t / x) := contDiff_id.div_const x
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hc : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have ht : tsupport (fun t : ℝ ↦ (b (t / x) : ℂ)) ⊆ Set.Icc x (2 * x) := by
    refine closure_minimal ?_ isClosed_Icc
    intro t h
    change (b (t / x) : ℂ) ≠ 0 at h
    have hm : t / x ∈ Function.support (b : ℝ → ℝ) := Complex.ofReal_ne_zero.mp h
    have hy := hs (subset_tsupport _ hm)
    exact ⟨by simpa only [one_mul] using (le_div_iff₀ hx).mp hy.1, (div_le_iff₀ hx).mp hy.2⟩
  exact ⟨hc.comp (hb.comp hscale),
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ht,
    fun _ h ↦ hx.trans_le (ht h).1⟩

#check small_bump
#print axioms small_bump
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
