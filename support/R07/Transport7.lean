import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

variable {q : ℕ}

/-- A real unimodular Mobius transformation preserving every height acts
by one horizontal translation, even for a negative matrix representative. -/
theorem shear_of_height (A : SL2R) (p : ∀ z : ℍ, (A • z).im = z.im) :
    ∃ t : ℝ, ∀ z : ℍ, A • z = Review205.shift t • z := by
  let c := ent A 1 0
  let d := ent A 1 1
  have den (w : ℍ) : Complex.normSq ((c:ℂ)*(w:ℂ)+(d:ℂ)) = 1 := by
    have h := p w
    rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
      Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul] at h
    change w.im / Complex.normSq ((c:ℂ)*(w:ℂ)+(d:ℂ)) = w.im at h
    apply mul_left_cancel₀ w.im_pos.ne'
    have ne : Complex.normSq ((c:ℂ)*(w:ℂ)+(d:ℂ)) ≠ 0 := by
      intro e
      rw [e, div_zero] at h
      exact w.im_pos.ne' h.symm
    rw [mul_one]
    exact ((div_eq_iff ne).mp h).symm
  have eval (y : ℝ) (hy : 0 < y) : d * d + c*y*(c*y) = 1 := by
    simpa [Complex.normSq_apply,hpt] using (den (hpt 0 y hy))
  have h1 := eval 1 one_pos
  have h2 := eval 2 (by norm_num)
  have hc : c = 0 := by nlinarith
  have hd : d*d = 1 := by simpa [hc] using h1
  have hne : d ≠ 0 := by intro e; simp [e] at hd
  have det : ent A 0 0 * d - ent A 0 1 * c = 1 := by
    simpa only [Matrix.det_fin_two,ent,c,d] using A.property
  have ha : ent A 0 0 = d := by apply mul_right_cancel₀ hne; simpa [hc,hd] using det
  refine ⟨ent A 0 1 / d, fun z => ?_⟩
  apply UpperHalfPlane.ext
  rw [Review205.shift_action, UpperHalfPlane.specialLinearGroup_apply]
  change ((ent A 0 0 : ℂ) * (z:ℂ) + ent A 0 1) / ((c:ℂ) * z + d) = _
  rw [ha,hc,Complex.ofReal_zero,zero_mul,zero_add,Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hne]

/-- Equality of height orbits gives the actual translation, in the direction
needed to transport the signed Fourier coefficients. -/
theorem move (hq : 0 < q) {f : ℍ → ℂ} (hf : Invar q f)
    {σ τ : SL2R} (h : Review205.orbit q σ = Review205.orbit q τ) :
    ∃ t : ℝ, ∀ z : ℍ, f (τ • z) = f (σ • (Review205.shift t • z)) := by
  have hi : InGamma0 q 1 := by
    have ht : InGamma0 q (Review205.shift 1) :=
      (Geo208.BookSieve.chart_periods hq 1).1.mpr ⟨1, by simp⟩
    simpa using inGamma0_mul ht (inGamma0_inv ht)
  have mem : (fun z : ℍ => (τ⁻¹ • z).im) ∈ Review205.orbit q σ := by
    rw [h]
    exact ⟨1, hi, by rw [mul_one]⟩
  obtain ⟨γ,hγ,eq⟩ := mem
  obtain ⟨t,ht⟩ := shear_of_height (σ⁻¹ * γ * τ) (by
    intro z
    simpa only [mul_smul,inv_smul_smul] using (congrFun eq (τ • z)).symm)
  refine ⟨t,fun z => ?_⟩
  rw [← ht,mul_smul,mul_smul,smul_inv_smul]
  exact (C15.invariant_real hf hγ _).symm

#print axioms move
end R7
end GoldbachBelowTwo.Hydra051.Independent
