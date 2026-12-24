import JournalFinal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17

open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace Independent
open Review189 Review161 Cut59

/-! Real regularity of the original rows. The space variable is two-dimensional.
Spectral regularity of a continuation is used only to identify its values. -/

variable {q m : ℕ} {w : ℍ → ℂ} {t : ℝ}

/-- Use the integral parabolic already in the group. No cuspidality is needed. -/
theorem smoothRow_of_auto
    (ha : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, w (γ • z) = w z)
    (hd : ∀ z : ℍ, DifferentiableAt ℝ (↑ₕ w) (z : ℂ)) : SmoothRow q w := by
  refine ⟨?_, hd⟩
  intro z
  rw [rayGamma_eq_rayMatrix, ha _ (Calibration.rayMatrix_mem q)]

/-- Positive real differentiability order on the open chart is enough. -/
theorem smoothRow_of_contDiffOn {n : ℕ∞ω} (hn : n ≠ 0)
    (ha : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, w (γ • z) = w z)
    (hs : ContDiffOn ℝ n (↑ₕ w) UpperHalfPlane.upperHalfPlaneSet) : SmoothRow q w :=
  smoothRow_of_auto ha fun z ↦ (hs.differentiableOn hn).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

/-- Local real analytic representatives in the paper's independent x and y variables.
There is no requirement on the extension of the row outside the upper half-plane. -/
theorem rowDiff_of_local_analytic (z : ℍ) (f : ℝ × ℝ → ℂ)
    (hf : AnalyticAt ℝ f (z.re, z.im))
    (he : ∀ᶠ u : ℍ in 𝓝 z, w u = f (u.re, u.im)) :
    DifferentiableAt ℝ (↑ₕ w) (z : ℂ) := by
  have hc : ContinuousAt UpperHalfPlane.ofComplex (z : ℂ) :=
    (UpperHalfPlane.mdifferentiableAt_ofComplex z.coe_im_pos).continuousAt
  have ht : Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
    simpa only [UpperHalfPlane.ofComplex_apply] using hc.tendsto
  have hxy : DifferentiableAt ℝ (fun a : ℂ ↦ (a.re, a.im)) (z : ℂ) :=
    Complex.reCLM.differentiableAt.prodMk Complex.imCLM.differentiableAt
  refine (hf.differentiableAt.comp (z : ℂ) hxy).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually he,
    UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with a ha hpos
  change w (UpperHalfPlane.ofComplex a) = f (a.re, a.im)
  rw [ha, UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
  rfl

/-- The continuous-spectrum field of T17Data for an arbitrary enumeration of raw rows. -/
theorem t17_smoothRows {U : Family m}
    (ha : ∀ᵐ t : ℝ, 0 < t → ∀ i, ∀ γ ∈ CongruenceSubgroup.Gamma0 q,
      ∀ z : ℍ, U t i (γ • z) = U t i z)
    (hf : ∀ᵐ t : ℝ, 0 < t → ∀ i, ∀ z : ℍ, ∃ f : ℝ × ℝ → ℂ,
      AnalyticAt ℝ f (z.re, z.im) ∧ ∀ᶠ u : ℍ in 𝓝 z, U t i u = f (u.re, u.im)) :
    ∀ᵐ t : ℝ, 0 < t → ∀ i, SmoothRow q (U t i) := by
  filter_upwards [ha, hf] with t ht hft hp i
  apply smoothRow_of_auto (ht hp i)
  intro z
  obtain ⟨f, h, e⟩ := hft hp i z
  exact rowDiff_of_local_analytic z f h e

/-- The orbit reindexing applies before continuation, for either sign and any t. -/
theorem smoothRow_wave (s : Review205.Seeds q) (r : ℝ)
    (hd : ∀ z : ℍ, DifferentiableAt ℝ (↑ₕ (Review205.wave critical s r)) (z : ℂ)) :
    SmoothRow q (Review205.wave critical s r) :=
  ⟨Review205.wave_invariant (rayGamma_mem q) critical s r, hd⟩

/-- Identify a genuine continuation on the whole spatial chart, then take a real
derivative. Analyticity in the spectral parameter applies at each spatial point. -/
theorem smoothRow_of_cosets {s : Review205.Seeds q} {E : Review208.Series}
    (hc : ContinuesCosets s E) (hr : ∀ z : ℍ, AnalyticAt ℂ (E z) (spectral t))
    (hs : ContDiffOn ℝ 1 (↑ₕ (fun z ↦ E z (spectral t))) UpperHalfPlane.upperHalfPlaneSet) :
    SmoothRow q (Review205.wave critical s t) := by
  apply smoothRow_wave
  have eq : Review205.wave critical s t = fun z ↦ E z (spectral t) :=
    funext fun z ↦ hc.at_regular z (hr z)
  rw [eq]
  intro z
  exact (hs.differentiableOn one_ne_zero).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

/-- For the existing arithmetic parametrization the spectral continuation and its
regularity are already proved. Only a spatial germ of the numerator is used here. -/
theorem smoothRow_of_numerator [NeZero q] (i : IndexB q)
    (hg : ∀ z : ℍ, ∃ f : ℝ × ℝ → ℂ, AnalyticAt ℝ f (z.re, z.im) ∧
      ∀ᶠ u : ℍ in 𝓝 z, Regular60.N i u (spectral t) = f (u.re, u.im)) :
    SmoothRow q (Review205.wave critical (Projective59.seed i) t) := by
  apply smoothRow_wave
  have e : Review205.wave critical (Projective59.seed i) t =
      fun z ↦ Regular60.N i z (spectral t) / Packet60.D q (spectral t) :=
    funext (Regular60.wave i t)
  rw [e]
  intro z
  obtain ⟨f, hf, he⟩ := hg z
  have hd := rowDiff_of_local_analytic (w := fun u ↦ Regular60.N i u (spectral t)) z f hf he
  simp only [div_eq_mul_inv]
  exact hd.mul (differentiableAt_const _)

/-- A single a.e. set on the entire real axis gives both signs simultaneously.
No independent automorphy or spectral regularity assumption is used. -/
theorem actual_smoothRows [NeZero q]
    (hg : ∀ᵐ r : ℝ, ∀ i : IndexB q, ∀ z : ℍ, ∃ f : ℝ × ℝ → ℂ,
      AnalyticAt ℝ f (z.re, z.im) ∧
      ∀ᶠ u : ℍ in 𝓝 z, Regular60.N i u (spectral r) = f (u.re, u.im)) :
    ∀ᵐ t : ℝ, 0 < t → ∀ i : Both q, SmoothRow q (ReadLine.actual q t i) := by
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [hg, hn.ae hg] with t hp hm _ i
  obtain ⟨j, hj⟩ := (Projective59.seed_bijective q).2 i.1
  unfold ReadLine.actual
  rw [← hj]
  apply smoothRow_of_numerator
  split
  · exact hm j
  · exact hp j

/-- The nonconstant part, with a zero at index zero. -/
def cuspTMode (t : ℝ) (ρ : ℤ → ℂ) (d : ℤ) (z : ℂ) : ℂ :=
  ρ d * Wzero t z.im d.natAbs * eAdd ((d : ℝ) * z.re)

theorem cuspTMode_diff (t : ℝ) (ρ : ℤ → ℂ) (d : ℤ) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℝ (cuspTMode t ρ d) z := by
  by_cases h : d = 0
  · subst d
    have e : cuspTMode t ρ 0 = fun _ ↦ 0 := by
      funext a
      simp [cuspTMode, Wzero]
    rw [e]
    exact differentiableAt_const _
  have hn : 0 < (d.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr h)
  have hk := (EKLimit.besselK_real_hasDerivAt (t / 2)
    (x := 2 * Real.pi * (d.natAbs : ℝ) * z.im) (by positivity)).differentiableAt
  rw [show 2 * Complex.I * ((t / 2 : ℝ) : ℂ) = Complex.I * t by push_cast; ring] at hk
  have hy : DifferentiableAt ℝ (fun a : ℂ ↦ a.im) z := Complex.imCLM.differentiableAt
  have hx : DifferentiableAt ℝ (fun a : ℂ ↦ a.re) z := Complex.reCLM.differentiableAt
  have hs := (hy.const_mul (d.natAbs : ℝ)).sqrt (mul_pos hn hz).ne'
  have hf := (Complex.differentiableAt_ofReal _).comp z hs
  have hb := hk.comp z (hy.const_mul (2 * Real.pi * (d.natAbs : ℝ)))
  have he := (Complex.differentiableAt_ofReal _).comp z (hx.const_mul (d : ℝ))
  exact (((hf.const_mul 2).mul hb).const_mul (ρ d)).mul
    (he.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp

private theorem cuspTConstant_diff (α β p r : ℂ) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℝ (fun a : ℂ ↦ dc α β p r a.im) z := by
  have hp (c : ℂ) : DifferentiableAt ℝ (fun a : ℂ ↦ (a.im : ℂ) ^ c) z := by
    have hb : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ c) (z.im : ℂ) :=
      (show DifferentiableAt ℂ (fun a : ℂ ↦ a) (z.im : ℂ) from
        differentiableAt_id).cpow_const (Complex.ofReal_mem_slitPlane.mpr hz)
    exact (hb.restrictScalars ℝ).comp z
      ((Complex.differentiableAt_ofReal _).comp z Complex.imCLM.differentiableAt)
  exact ((hp α).const_mul p).add ((hp β).const_mul r)

/-- The Fourier input already gives convergence at the center. Only a neighborhood
bound on the derivatives of the explicit nonconstant modes remains to be supplied. -/
theorem wave_of_fourier_deriv {s : Review205.Seeds q} {ρ : ℤ → ℂ}
    (ha : Fourier t (Review205.wave critical s t) ρ)
    (hb : ∀ z : ℍ, ∃ (a : ℝ) (B : ℤ → ℝ), 0 < a ∧ a < z.im ∧ Summable B ∧
      ∀ d : ℤ, ∀ u : ℂ, a < u.im → ‖fderiv ℝ (cuspTMode t ρ d) u‖ ≤ B d) :
    SmoothRow q (Review205.wave critical s t) := by
  obtain ⟨A, p, r, hs, hw, h0⟩ := ha
  let α := 1 / 2 + (t : ℂ) * Complex.I
  let β := 1 / 2 - (t : ℂ) * Complex.I
  let g := fun u : ℂ ↦ dc α β p r u.im
  let w := Review205.wave critical s t
  have hsum (u : ℂ) (hu : 0 < u.im) :
      HasSum (fun d ↦ cuspTMode t ρ d u) ((↑ₕ w) u - g u) := by
    have h := (hs ⟨u, hu⟩).sub (hasSum_ite_eq (0 : ℤ) (g u))
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hu]
    refine h.congr_fun ?_
    intro d
    by_cases hd : d = 0
    · subst d
      simp [cuspTMode, Wzero, eAdd, h0 _ hu, g, α, β, UpperHalfPlane.im]
    · simp only [hd, ite_false, sub_zero, cuspTMode]
      exact congrArg (· * eAdd ((d : ℝ) * u.re)) (hw _ hu d hd).symm
  apply smoothRow_wave
  intro z
  obtain ⟨a, B, ha, haz, hB, hbound⟩ := hb z
  have ho : IsOpen {u : ℂ | a < u.im} := isOpen_lt continuous_const Complex.continuous_im
  have hc : Convex ℝ {u : ℂ | a < u.im} := convex_halfSpace_gt Complex.imCLM.isLinear _
  have hz : (z : ℂ) ∈ {u : ℂ | a < u.im} := haz
  have hd := hasFDerivAt_tsum_of_isPreconnected (f := cuspTMode t ρ)
    (f' := fun d ↦ fderiv ℝ (cuspTMode t ρ d)) hB ho hc.isPreconnected
    (fun d u hu ↦ (cuspTMode_diff t ρ d (ha.trans hu)).hasFDerivAt) hbound hz
    (hsum _ z.coe_im_pos).summable hz
  refine (hd.differentiableAt.add
    (cuspTConstant_diff α β p r z.coe_im_pos)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hz] with u hu
  change (↑ₕ w) u = (∑' d, cuspTMode t ρ d u) + g u
  rw [(hsum u (ha.trans hu)).tsum_eq, sub_add_cancel]

#print axioms cuspTMode_diff
#print axioms wave_of_fourier_deriv
#print axioms smoothRow_of_auto
#print axioms smoothRow_of_contDiffOn
#print axioms rowDiff_of_local_analytic
#print axioms t17_smoothRows
#print axioms smoothRow_wave
#print axioms smoothRow_of_cosets
#print axioms smoothRow_of_numerator
#print axioms actual_smoothRows
end Independent
end GoldbachBelowTwo.Hydra051
