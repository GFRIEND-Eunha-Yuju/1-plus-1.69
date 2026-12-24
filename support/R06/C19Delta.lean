import OnlyValue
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

namespace C19
open ZeroRow60 RealStrip
variable {q : ℕ}

def deltaInf (i : IndexB q) : ℂ := if SameCusp q (chart i) 1 then 1 else 0

lemma flat_rep (i : IndexB q) (c : ↥((nonzero i)ᶜ)) :
    ∃ γ : GammaAt q, Quotient.mk (parabolicRel (chart_ok i).1) γ = c.val ∧
      ent ((chart i)⁻¹ * γ.val) 1 0 = 0 := by
  have hc : ¬ ∀ γ : GammaAt q, Quotient.mk _ γ = c.val →
      ent ((frame i).mat⁻¹ * γ.val) 1 0 ≠ 0 := c.property
  push Not at hc
  obtain ⟨γ, he, h⟩ := hc
  have hz := triangle (chart_ok i).2 h
  rw [mul_assoc, mul_inv_cancel_left] at hz
  exact ⟨γ, he, hz⟩

lemma flat_unique (i : IndexB q) (c d : ↥((nonzero i)ᶜ)) : c = d := by
  obtain ⟨γ, he, h⟩ := flat_rep i c
  obtain ⟨δ, hf, k⟩ := flat_rep i d
  apply Subtype.ext
  rw [← he, ← hf]
  apply Quotient.sound
  change ent ((chart i)⁻¹ * (γ.val * δ.val⁻¹) * chart i) 1 0 = 0
  rw [show (chart i)⁻¹ * (γ.val * δ.val⁻¹) * chart i =
    ((chart i)⁻¹ * γ.val) * ((chart i)⁻¹ * δ.val)⁻¹ by group]
  exact triangle h (Projective59.reverse k)

lemma flat_exists (i : IndexB q) (hi : SameCusp q (chart i) 1) (s : HalfPlane) :
    ∃ c : ↥((nonzero i)ᶜ), RealZero.term i s one_pos c.val = 1 := by
  have ho := (same_iff_orbit (chart_ok i).1 (isScalingMatrix_one q)).mp hi
  have hid : InGamma0 q 1 := by
    simpa using ((isScalingMatrix_one q 1).mpr
      ⟨0, by simp [ent], by simp [ent], Or.inl ⟨by simp [ent], by simp [ent]⟩⟩).2
  have hm : (fun z : ℍ ↦ z.im) ∈ Review205.orbit q (chart i) := by
    rw [ho]
    exact ⟨1, hid, by simp⟩
  obtain ⟨γ, hg, he⟩ := hm
  let g := (chart i)⁻¹ * γ
  have hval (z : ℍ) : (g • z : ℍ).im = z.im := (congrFun he z).symm
  have hden (y : ℝ) (hy : 0 < y) :
      (ent g 1 1)^2 + (ent g 1 0*y)^2 = 1 := by
    have h := hval (upperLine y hy 0)
    rw [RealRows.horizontal_im, mul_zero, zero_add] at h
    have hy' : (upperLine y hy 0).im = y := by
      change (upperLine y hy 0 : ℂ).im = y
      rw [coe_upperLine hy]; simp
    rw [hy'] at h
    let D := (ent g 1 1)^2 + (ent g 1 0*y)^2
    have hd : D ≠ 0 := by
      intro e
      change y / D = y at h
      rw [e, div_zero] at h
      exact hy.ne h
    exact mul_left_cancel₀ hy.ne' (((div_eq_iff hd).mp h).symm.trans (mul_one y).symm)
  have hz : ent g 1 0 = 0 := by
    nlinarith [hden 1 one_pos, hden 2 two_pos]
  have hr := triangle (Projective59.reverse (chart_ok i).2) hz
  change ent (((chart i)⁻¹ * (frame i).mat)⁻¹ * ((chart i)⁻¹ * γ)) 1 0 = 0 at hr
  rw [show ((chart i)⁻¹ * (frame i).mat)⁻¹ * ((chart i)⁻¹ * γ) =
    (frame i).mat⁻¹ * γ by group] at hr
  let a : GammaAt q := ⟨γ,hg⟩
  refine ⟨⟨Quotient.mk _ a, fun hc ↦ ((RawClass60.nonzero_mk_iff i a).mp hc) hr⟩, ?_⟩
  change RealZero.term i s one_pos (Quotient.mk _ a) = 1
  have hi1 (x : ℝ) : (((chart i)⁻¹ * a.val) • upperLine 1 one_pos x : ℍ).im = 1 :=
    (hval _).trans (by change ((upperLine 1 one_pos x : ℂ)).im = 1
                       rw [coe_upperLine one_pos]; simp)
  simp [RealZero.term, real_waveTerm, cosetTerm, hi1, eAdd]

theorem A_eq_delta (i : IndexB q) (s : HalfPlane) : RealZero.A i s = deltaInf i := by
  unfold RealZero.A deltaInf
  split
  · next hi =>
    obtain ⟨c, hc⟩ := flat_exists i hi s
    rw [tsum_eq_single c (fun d hd ↦ (hd (flat_unique i d c)).elim)]
    exact hc
  · next hi =>
    have : IsEmpty ↥((nonzero i)ᶜ) := by
      constructor
      intro c
      obtain ⟨γ, _, hg⟩ := flat_rep i c
      exact hi ⟨γ.val, γ.property, by rw [mul_one]; exact hg⟩
    simp

#print axioms A_eq_delta

variable [NeZero q]

/-- Height one determines the other coefficient once the incoming column is fixed.
    No division by the determinant of two powers, including at the central point. -/
theorem zero_axis (i : IndexB q) (t : ℝ) (y : ℝ) (hy : 0 < y) :
    RealProjection.coeff (Regular60.E i) 0 hy (spectral t) =
      deltaInf i * (y : ℂ) ^ spectral t +
      (RealProjection.coeff (Regular60.E i) 0 one_pos (spectral t) - deltaInf i) *
        (y : ℂ) ^ (1 - spectral t) := by
  let N := fun (k : ℝ) (hk : 0 < k) ↦ RealProjection.coeff (Regular60.N i) 0 hk
  let D := Packet60.D q
  have hn (k : ℝ) (hk : 0 < k) : Differentiable ℂ (N k hk) := RealProjection.entire i 0 hk
  have hd : Differentiable ℂ (fun s ↦ deltaInf i * D s) :=
    (Packet60.entire_D q).const_mul _
  have ha : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hp : Differentiable ℂ (fun s : ℂ ↦ (y : ℂ) ^ s) :=
    differentiable_id.const_cpow (.inl ha)
  have hm : Differentiable ℂ (fun s : ℂ ↦ (y : ℂ) ^ (1 - s)) :=
    ((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow (.inl ha)
  have hf : AnalyticOnNhd ℂ (N y hy) univ := fun s _ ↦ (hn y hy).analyticAt s
  have hg : AnalyticOnNhd ℂ (fun s ↦ deltaInf i * D s * (y : ℂ) ^ s +
      (N 1 one_pos s - deltaInf i * D s) * (y : ℂ) ^ (1-s)) univ :=
    fun s _ ↦ ((hd.mul hp).add (((hn 1 one_pos).sub hd).mul hm)).analyticAt s
  have eq := hf.eq_of_eventuallyEq hg (z₀ := (2:ℂ))
  have he : N y hy (spectral t) = deltaInf i * D (spectral t) * (y : ℂ) ^ spectral t +
      (N 1 one_pos (spectral t) - deltaInf i * D (spectral t)) * (y : ℂ) ^ (1-spectral t) := by
    refine congrFun (eq ?_) (spectral t)
    have hopen : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto 2).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hopen] with s hs
    have h (k : ℝ) (hk : 0 < k) :
        N k hk s = (deltaInf i * (k : ℂ)^s + RealZero.B i ⟨s,hs⟩ * (k : ℂ)^(1-s)) * D s := by
      apply (div_eq_iff (Packet60.D_ne q hs)).mp
      unfold N
      rw [← RealProjection.div]
      simpa [RealProjection.coeff, eAdd, A_eq_delta] using RealZero.projection_E i hs hk
    simp only [h, Complex.ofReal_one, Complex.one_cpow]
    ring
  rw [RealProjection.div, RealProjection.div]
  change N y hy (spectral t) / D (spectral t) = _ +
    (N 1 one_pos (spectral t) / D (spectral t) - deltaInf i) * _
  rw [he]
  have hne : D (spectral t) ≠ 0 := Regular60.denominator q t
  field_simp

theorem constant_all (i : IndexB q) (t : ℝ) :
    ∃ r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
      (∫ x in (0:ℝ)..1, Regular60.E i (upperLine k hk x) (spectral t)) =
        dc (1/2 + (t : ℂ)*Complex.I) (1/2 - (t : ℂ)*Complex.I) (deltaInf i) r k := by
  refine ⟨RealProjection.coeff (Regular60.E i) 0 one_pos (spectral t) - deltaInf i, ?_⟩
  intro k hk
  have h := zero_axis i t k hk
  rw [show 1 - spectral t = 1/2 - (t : ℂ)*Complex.I by unfold spectral; ring] at h
  simpa [dc, RealProjection.coeff, eAdd, spectral] using h

#print axioms zero_axis
#print axioms constant_all

/-- The two actual signed Fourier expansions pointwise in t, even at the
    countable exceptional set of the two-height determinant. -/
theorem paired_all (i : IndexB q) (t : ℝ) :
    Independent.Fourier t (fun z ↦ Regular60.E i z (spectral t)) (infinityW q t i) ∧
    Independent.Fourier t (fun z ↦ Regular60.E i (fricke q (NeZero.pos q) • z) (spectral t))
      (frickeRows (infinityW q) t i) := by
  have h (j : IndexB q) : Independent.Fourier t
      (fun z ↦ Regular60.E j z (spectral t)) (infinityW q t j) := by
    obtain ⟨r,hr⟩ := constant_all j t
    exact fourier_of_upperLine_integrals (fun _ hk ↦ real_line_continuous j hk (spectral t))
      (fun _ hk ↦ RealProjection.periodic j hk t) (coefficients_summable j t)
      (fun _ hk ↦ RealProjection.signed j hk t) hr
  refine ⟨h i, ?_⟩
  simp only [regular_fricke]
  exact h (frickePerm q i)

theorem constant_fricke (i : IndexB q) (t : ℝ) :
    ∃ r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
      (∫ x in (0:ℝ)..1, Regular60.E i (fricke q (NeZero.pos q) • upperLine k hk x)
        (spectral t)) = dc (1/2 + (t : ℂ)*Complex.I) (1/2 - (t : ℂ)*Complex.I)
          (deltaInf (frickePerm q i)) r k := by
  simp only [regular_fricke]
  exact constant_all (frickePerm q i) t

#print axioms paired_all
#print axioms constant_fricke
end C19
