import ThetaBase60

/-! Joint continuity of the residue theta sum on the positive time axis. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane Topology
open Real Set
namespace GoldbachBelowTwo.Hydra051.ThetaBase60
open SeedMeasure60
variable {q : ℕ}

/-- On every strip `δ ≤ t` with `δ > 0`, the series is dominated uniformly in
both arguments by the heat sum of `μ` at time `δ`. -/
theorem cont (r : Res q) {X : Type} [TopologicalSpace X] (z : X → ℍ) (hz : Continuous z)
    (μ : Rows r → ℝ) (hμ : ∀ v, 0 < μ v) (hs : Summable (fun v ↦ (μ v)⁻¹ ^ 2))
    (hle : ∀ x v, μ v ≤ lam r (z x) v) :
    ContinuousOn (fun p : X × ℝ ↦ theta r (z p.1) p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  have hz' : Continuous (fun p : X × ℝ ↦ z p.1) := hz.comp continuous_fst
  have hterm (v : Rows r) :
      Continuous (fun p : X × ℝ ↦ Real.exp (-π * p.2 * lam r (z p.1) v)) := by
    have hl : Continuous (fun p : X × ℝ ↦ lam r (z p.1) v) := by
      unfold lam form
      refine Continuous.div ?_ (UpperHalfPlane.continuous_im.comp hz')
        (fun p ↦ (z p.1).im_pos.ne')
      exact ((continuous_const.mul (UpperHalfPlane.continuous_coe.comp hz')).add
        continuous_const).norm.pow 2
    exact Real.continuous_exp.comp ((continuous_const.mul continuous_snd).mul hl)
  have strip (δ : ℝ) (hd : 0 < δ) :
      ContinuousOn (fun p : X × ℝ ↦ theta r (z p.1) p.2) {p | δ ≤ p.2} := by
    have hu : Summable (fun v ↦ Real.exp (-π * δ * μ v)) :=
      (ThetaLarge60.theta_exp_bound hμ hs (L := μ) (fun _ ↦ le_rfl) hd).1
    unfold theta modes
    refine ContinuousOn.add (continuousOn_tsum (f := fun v (p : X × ℝ) ↦
      Real.exp (-π * p.2 * lam r (z p.1) v)) (fun v ↦ (hterm v).continuousOn) hu ?_)
      continuousOn_const
    intro v p hp
    change δ ≤ p.2 at hp
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonpos_left (mul_le_mul hp (hle p.1 v) (hμ v).le (hd.le.trans hp))
      (neg_nonpos.mpr Real.pi_pos.le)
  intro p hp
  have ht : 0 < p.2 := hp.2
  have hmem : {w : X × ℝ | p.2 / 2 ≤ w.2} ∈ 𝓝 p :=
    (continuous_snd.tendsto p) (Ici_mem_nhds (half_lt_self ht))
  exact ((strip _ (half_pos ht)).continuousAt hmem).continuousWithinAt

#check cont
#print axioms cont
end GoldbachBelowTwo.Hydra051.ThetaBase60
