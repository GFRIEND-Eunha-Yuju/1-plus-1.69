import Mathlib

/-! TwoRays051, R.3: the last geometric step after horizontal dependence disappears.
The range and overlap arguments need no regularity or structure on the codomain. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped UpperHalfPlane MatrixGroups
namespace GoldbachBelowTwo.Hydra051.Calibration

variable {A : Type*}

/-- All heights reached by varying the real coordinate, including the upper endpoint. -/
theorem ray_height_range {q y : ℝ} (hq : 0 < q) (hy : 0 < y) :
    Set.range (fun x : ℝ ↦ y / ((q * x + 1) ^ 2 + q ^ 2 * y ^ 2)) =
      Set.Ioc 0 (1 / (q ^ 2 * y)) := by
  ext t
  simp only [Set.mem_range, Set.mem_Ioc]
  constructor
  · rintro ⟨x, rfl⟩
    have hd : 0 < (q * x + 1) ^ 2 + q ^ 2 * y ^ 2 := by positivity
    refine ⟨div_pos hy hd, (div_le_div_iff₀ hd (by positivity)).mpr ?_⟩
    nlinarith only [sq_nonneg (q * x + 1)]
  · rintro ⟨ht, hmax⟩
    have hty : t * (q ^ 2 * y) ≤ 1 := (le_div_iff₀ (by positivity)).mp hmax
    have hs : 0 ≤ y / t - q ^ 2 * y ^ 2 := by
      rw [sub_nonneg, le_div_iff₀ ht]
      nlinarith only [mul_le_mul_of_nonneg_right hty hy.le]
    let r := Real.sqrt (y / t - q ^ 2 * y ^ 2)
    refine ⟨(r - 1) / q, ?_⟩
    have hx : q * ((r - 1) / q) + 1 = r := by rw [mul_div_cancel₀ _ hq.ne', sub_add_cancel]
    rw [hx, show r ^ 2 = _ from Real.sq_sqrt hs, sub_add_cancel, div_div_cancel₀ hy.ne']

/-- Two positive heights have a common image; no condition is imposed at zero. -/
theorem ray_constant {q : ℝ} {g : ℝ → A} (hq : 0 < q)
    (h : ∀ y : ℝ, 0 < y → ∀ x : ℝ, g y = g (y / ((q * x + 1) ^ 2 + q ^ 2 * y ^ 2)))
    {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : g y = g z := by
  let t := min (1 / (q ^ 2 * y)) (1 / (q ^ 2 * z))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have link {w : ℝ} (hw : 0 < w) (hw' : t ≤ 1 / (q ^ 2 * w)) : g w = g t := by
    have hm : t ∈ Set.Ioc 0 (1 / (q ^ 2 * w)) := ⟨ht, hw'⟩
    rw [← ray_height_range hq hw] at hm
    obtain ⟨x, hx⟩ := hm
    exact (h w hw x).trans (congrArg g hx)
  exact (link hy (min_le_left ..)).trans (link hz (min_le_right ..)).symm

/-- The lower unipotent from R.2 at the original level. -/
def rayMatrix (q : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (q : ℤ), 1], by simp [Matrix.det_fin_two]⟩

theorem rayMatrix_mem (q : ℕ) : rayMatrix q ∈ CongruenceSubgroup.Gamma0 q := by
  rw [CongruenceSubgroup.Gamma0_mem]
  change ((q : ℤ) : ZMod q) = 0
  simp

/-- Height under the actual modular group action, not an assumed change of variables. -/
theorem rayMatrix_im (q : ℕ) (z : ℍ) :
    (rayMatrix q • z).im = z.im / (((q : ℝ) * z.re + 1) ^ 2 + (q : ℝ) ^ 2 * z.im ^ 2) := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  change z.im / Complex.normSq (((q : ℤ) : ℂ) * (z : ℂ) + ((1 : ℤ) : ℂ)) = _
  simp [Complex.normSq_apply]
  ring

/-- Invariance under just this one matrix suffices for a function of the height. -/
theorem ray_constant_of_mobius {q : ℕ} {F : ℍ → A} {g : ℝ → A} (hq : 0 < q)
    (hinv : ∀ u : ℍ, F (rayMatrix q • u) = F u) (hg : ∀ u : ℍ, F u = g u.im)
    (z w : ℍ) : F z = F w := by
  rw [hg z, hg w]
  refine ray_constant (q := (q : ℝ)) (by exact_mod_cast hq) ?_ z.im_pos w.im_pos
  intro y hy x
  let u : ℍ := ⟨⟨x, y⟩, hy⟩
  have h := (hinv u).symm
  rw [hg u, hg (rayMatrix q • u), rayMatrix_im] at h
  exact h

/-- With the weight-zero invariance field, equality along horizontals implies constancy. -/
theorem ray_constant_of_gamma0 {q : ℕ} {F : ℍ → A} (hq : 0 < q)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, F (γ • z) = F z)
    (hor : ∀ z w : ℍ, z.im = w.im → F z = F w) (z w : ℍ) : F z = F w := by
  let g : ℝ → A := fun y ↦ F (UpperHalfPlane.ofComplex ⟨0, y⟩)
  have hg (u : ℍ) : F u = g u.im := by
    refine hor u (UpperHalfPlane.ofComplex ⟨0, u.im⟩) ?_
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨0, u.im⟩) u.im_pos]
    rfl
  exact ray_constant_of_mobius hq (hinv _ (rayMatrix_mem q)) hg z w

/-- A nonzero eigenvalue kills the constant. The operator is written out exactly as in
`V7Port.Spectral.laplacian` so this module needs only Mathlib, also for noncuspidal rows. -/
theorem ray_zero_of_eigen {q : ℕ} {F : ℍ → ℂ} {μ : ℂ} (hq : 0 < q)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, F (γ • z) = F z)
    (hor : ∀ z w : ℍ, z.im = w.im → F z = F w) (hμ : μ ≠ 0)
    (heig : ∀ z : ℂ, 0 < z.im → -((z.im : ℂ) ^ 2) *
      (iteratedFDeriv ℝ 2 (↑ₕ F) z ![1, 1] + iteratedFDeriv ℝ 2 (↑ₕ F) z ![Complex.I, Complex.I]) =
        μ * (↑ₕ F) z) : F = 0 := by
  funext z
  have hc : (↑ₕ F) = fun _ : ℂ ↦ F z :=
    funext fun _ ↦ ray_constant_of_gamma0 hq hinv hor _ z
  have he := heig (z : ℂ) z.im_pos
  rw [hc, iteratedFDeriv_const_of_ne (by decide)] at he
  have hz : μ * F z = 0 := by simpa using he.symm
  exact (mul_eq_zero.mp hz).resolve_left hμ

end GoldbachBelowTwo.Hydra051.Calibration
