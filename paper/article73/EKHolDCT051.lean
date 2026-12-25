import EKHolJoint051
/-! Integrate a scaled integer order J kernel over a fixed bump. Work with
actual Bochner integrals, and only the positive real approach to zero. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section
open scoped Classical ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print (holo)
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

theorem measurable_Jnat (m : ℕ) (x : ℝ) : Measurable (fun y : ℝ => besselJ (m:ℂ) (x*y)) := by
  unfold besselJ
  apply Measurable.tsum
  intro j
  rw [show 2*(j:ℂ)+m = ((2*j+m:ℕ):ℂ) by push_cast; rfl]
  simp only [Complex.cpow_natCast]
  fun_prop

def bumpSize (η : ℝ → ℝ) : ℝ :=
  4 * Real.exp 1 * ∫ y in Set.Icc (1:ℝ) 2, ‖(η y:ℂ) / (y:ℂ)‖

theorem bumpSize_nonneg (η : ℝ → ℝ) : 0 ≤ bumpSize η :=
  mul_nonneg (by positivity) (integral_nonneg (fun y => norm_nonneg _))

theorem leading_by_integration (η : ℝ → ℝ) (hc : Continuous η)
    (sub : ∀ (k : Weights false) {x : ℝ}, 0 < x →
      holo (fun t => (η (t/x):ℂ)) k.val / (x:ℂ)^(k.val-1) =
        4 * Complex.I^k.val * ∫ y in Set.Icc (1:ℝ) 2,
          (besselJ ((k.val-1:ℕ):ℂ) (x*y) / (x:ℂ)^(k.val-1)) * ((η y:ℂ) / (y:ℂ)))
    (hlim : ∀ (m : ℕ) {y : ℝ}, y ∈ Set.Icc (1:ℝ) 2 →
      Tendsto (fun x : ℝ => besselJ (m:ℂ) (x*y) / (x:ℂ)^m) (𝓝[>] 0)
        (𝓝 (((y/2:ℝ):ℂ)^m / (m.factorial:ℂ))))
    (hb : ∀ (m : ℕ) {x y : ℝ}, 0 < x → x ≤ 1 → y ∈ Set.Icc (1:ℝ) 2 →
      ‖besselJ (m:ℂ) (x*y) / (x:ℂ)^m‖ ≤ Real.exp 1 / (m.factorial:ℝ))
    (hn : ∀ m : ℕ, (∫ y in Set.Icc (1:ℝ) 2,
      (((y/2:ℝ):ℂ)^m / (m.factorial:ℂ)) * ((η y:ℂ) / (y:ℂ))) ≠ 0) :
    Leading (fun x t => (η (t/x):ℂ)) (fun k => bumpSize η / ((k.val-1).factorial:ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (1:ℝ) 2)
  let g := fun y : ℝ => (η y:ℂ) / (y:ℂ)
  let F := fun (m : ℕ) (x y : ℝ) => (besselJ (m:ℂ) (x*y) / (x:ℂ)^m) * g y
  let L := fun (m : ℕ) (y : ℝ) => (((y/2:ℝ):ℂ)^m / (m.factorial:ℂ)) * g y
  let D := fun (m : ℕ) (y : ℝ) => Real.exp 1 / (m.factorial:ℝ) * ‖g y‖
  have hi : Integrable g μ := by
    have h : ContinuousOn g (Set.Icc (1:ℝ) 2) := by
      refine (Complex.continuous_ofReal.comp hc).continuousOn.div
        Complex.continuous_ofReal.continuousOn ?_
      exact fun y hy => Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one hy.1).ne'
    exact h.integrableOn_compact isCompact_Icc
  have hid (m : ℕ) : Integrable (D m) μ := hi.norm.const_mul _
  have hmem : ∀ᵐ y ∂μ, y ∈ Set.Icc (1:ℝ) 2 := ae_restrict_mem measurableSet_Icc
  have dom (m : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
      ∀ᵐ y ∂μ, ‖F m x y‖ ≤ D m y := by
    filter_upwards [hmem] with y hy
    simp only [F, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb m hx hx' hy) (norm_nonneg _)
  have small : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx h1 using ⟨hx,le_of_lt h1⟩
  constructor
  · intro k
    let m := k.val-1
    have it : Tendsto (fun x => ∫ y, F m x y ∂μ) (𝓝[>] 0) (𝓝 (∫ y, L m y ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (D m) ?_ ?_ (hid m) ?_
      · filter_upwards with x
        exact ((measurable_Jnat m x).div measurable_const).aestronglyMeasurable.mul hi.aestronglyMeasurable
      · exact small.mono (fun _ hx => dom m hx.1 hx.2)
      · filter_upwards [hmem] with y hy using (hlim m hy).mul_const (g y)
    refine ⟨_,mul_ne_zero (show (4:ℂ) * Complex.I^k.val ≠ 0 from
      mul_ne_zero (by norm_num) (pow_ne_zero _ Complex.I_ne_zero)) (hn m),?_⟩
    apply (it.const_mul ((4:ℂ) * Complex.I^k.val)).congr'
    filter_upwards [small] with x hx using (sub k hx.1).symm
  · filter_upwards [small] with x hx
    intro k
    rw [sub k hx.1,norm_mul,norm_mul,norm_pow,Complex.norm_I,one_pow,mul_one]
    have hi' := norm_integral_le_of_norm_le (hid (k.val-1)) (dom _ hx.1 hx.2)
    refine (mul_le_mul_of_nonneg_left hi' (norm_nonneg _)).trans ?_
    dsimp only [D,μ,g,bumpSize]
    rw [integral_const_mul, show ‖(4:ℂ)‖ = 4 by norm_num]
    exact le_of_eq (by ring)

#print axioms leading_by_integration
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
