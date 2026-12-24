import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace H05

variable {p : ℕ} {g : ℍ → ℂ} {a y : ℝ} {m : ℤ} {r : ℤ → ℂ} {t : ℂ}

/-- The upper triangular representative sends z to (z+j)/p. -/
def branch (p : ℕ) (hp : 0 < p) (j : ℕ) (z : ℍ) : ℍ :=
  hpt ((z.re + j) / p) (z.im / p) (div_pos z.im_pos (by exact_mod_cast hp))

/-- Weight zero, without the extra diagonal representative of the full Hecke operator. -/
def U (p : ℕ) (hp : 0 < p) (g : ℍ → ℂ) (z : ℍ) : ℂ :=
  (Real.sqrt p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, g (branch p hp j z)

/-- The Jacobian and the normalization together contribute exactly √p. -/
lemma factor (hp : 0 < p) (c : ℂ) :
    (Real.sqrt p : ℂ)⁻¹ * ((p : ℝ) • c) = (Real.sqrt p : ℂ) * c := by
  have h : 0 < (p : ℝ) := by exact_mod_cast hp
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'
  rw [Complex.real_smul, ← mul_assoc]
  have hs : ((p : ℝ) : ℂ) = (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h.le]
  rw [hs, inv_mul_cancel_left₀ hn]

/-- Integrate the p adjacent pieces of a single function. -/
lemma split (hp : 0 < p) {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range p, F ((x + j) / p)) =
      (p : ℝ) • ∫ u in (0 : ℝ)..1, F u := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  let b (j : ℕ) : ℝ := j / (p : ℝ)
  have single (j : ℕ) : (∫ x in (0 : ℝ)..1, F ((x + j) / p)) =
      (p : ℝ) • ∫ u in b j..b (j+1), F u := by
    rw [intervalIntegral.integral_comp_add_right (fun x ↦ F (x / p)) (j : ℝ),
      intervalIntegral.integral_comp_div F hp', zero_add, add_comm (1 : ℝ)]
    simp only [b, Nat.cast_add, Nat.cast_one]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := b) (n := p) (f := F) (μ := volume) (fun _ _ ↦ hF.intervalIntegrable _ _)
  rw [intervalIntegral.integral_finsetSum
    (f := fun (j : ℕ) (x : ℝ) ↦ F ((x + j) / p))
    (fun j _ ↦ (hF.comp (show Continuous (fun x : ℝ ↦ (x + j) / p) by fun_prop)).intervalIntegrable _ _)]
  simp_rw [single]
  rw [← Finset.smul_sum, hsum, show b 0 = 0 by simp [b],
    show b p = 1 by exact div_self hp']

lemma phase (hp : 0 < p) (m : ℤ) (j : ℕ) (x : ℝ) :
    eAdd (-(((p : ℤ) * m : ℤ) : ℝ) * ((x + j) / p)) = eAdd (-(m : ℝ) * x) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [show -(((p : ℤ) * m : ℤ) : ℝ) * ((x + j) / p) =
    -(m : ℝ) * x + ((-m * j : ℤ) : ℝ) by push_cast; field_simp; ring,
    Kl.eAdd_add, HoloAL.eAdd_intCast, mul_one]

lemma branch_hpt (hp : 0 < p) (j : ℕ) (x : ℝ) (hy : 0 < y) :
    branch p hp j (hpt x y hy) =
      hpt ((x + j) / p) (y / p) (div_pos hy (by exact_mod_cast hp)) := by
  simp [branch, hpt]

/-- No periodicity assumption is needed to integrate these adjacent subintervals.
Even the constant mode is covered. -/
theorem slice_U (hp : 0 < p) (m : ℤ) (hy : 0 < y)
    (hc : Continuous (fun x ↦ g (hpt x (y / p) (div_pos hy (by exact_mod_cast hp))))) :
    R9.slice (U p hp g ∘ UpperHalfPlane.ofComplex) m y =
      (Real.sqrt p : ℂ) * R9.slice (g ∘ UpperHalfPlane.ofComplex) (p * m) (y / p) := by
  have hy' : 0 < y / (p : ℝ) := div_pos hy (by exact_mod_cast hp)
  let F (x : ℝ) := g (hpt x (y / p) hy') * eAdd (-(((p : ℤ) * m : ℤ) : ℝ) * x)
  have hF : Continuous F := hc.mul (by unfold eAdd; fun_prop)
  have eq (x : ℝ) : U p hp g (hpt x y hy) * eAdd (-(m : ℝ) * x) =
      (Real.sqrt p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, F ((x + j) / p) := by
    simp only [U, branch_hpt, mul_assoc, Finset.sum_mul, F, phase hp]
  simp only [R9.slice, fun x ↦ R9.F18.atXY_hpt (U p hp g) x y hy,
    fun x ↦ R9.F18.atXY_hpt g x (y / p) hy', eq]
  rw [intervalIntegral.integral_const_mul, split hp hF, factor hp]

/-- Horizontal continuity follows from the input expansion alone. -/
lemma line_continuous (ha : 0 < a) (ht : 1/4 + t ^ 2 = (a : ℂ))
    (hg : B9.Fourier t r g) (hy : 0 < y) :
    Continuous (fun x ↦ g (hpt x y hy)) := by
  let f (n : ℤ) (x : ℝ) := mode150 a r y n * eAdd ((n : ℝ) * x)
  have hs (x : ℝ) : HasSum (fun n ↦ f n x) (g (hpt x y hy)) := by
    simpa only [f, sub_zero, Review200.PrintedRaw.line, hpt] using
      ((B9.sym_of_fourier ht hg) y hy).hasSum ((B9.sym_of_fourier ht hg).abs ha hy) x
  have he : (fun x ↦ g (hpt x y hy)) = fun x ↦ ∑' n, f n x :=
    funext fun x ↦ (hs x).tsum_eq.symm
  rw [he]
  exact continuous_tsum (f := f) (fun n ↦ by unfold f eAdd; fun_prop)
    (hs 0).summable.norm (fun n x ↦ by simp only [f, norm_mul, Kl.norm_eAdd, le_refl])

lemma radial_scale (hp : 0 < p) (a y : ℝ) (m : ℤ) :
    R9.radial a (p * m) (y / p) = R9.radial a m y := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [R9.radial, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
  congr 1
  field_simp

/-- The normalization holds at all heights, including zeros of the W factor. -/
theorem slice_U_whittaker (hp : 0 < p) (ha : 0 < a) (ht : 1/4 + t ^ 2 = (a : ℂ))
    (hg : B9.Fourier t r g) (hm : m ≠ 0) (hy : 0 < y) :
    R9.slice (U p hp g ∘ UpperHalfPlane.ofComplex) m y =
      ((Real.sqrt p : ℂ) * r (p * m)) * R9.radial a m y := by
  have hy' : 0 < y / (p : ℝ) := div_pos hy (by exact_mod_cast hp)
  have hn : (p : ℤ) * m ≠ 0 := mul_ne_zero (by exact_mod_cast hp.ne') hm
  rw [slice_U hp m hy (line_continuous ha ht hg hy'),
    G09.slice_eq_mul ha ht hg hn hy', radial_scale hp, mul_assoc]

/-- Recover the coefficient directly by the R10 single-height functional. -/
theorem coeff_U (hp : 0 < p) (ha : 0 < a) (ht : 1/4 + t ^ 2 = (a : ℂ))
    (hg : B9.Fourier t r g) (hm : m ≠ 0) :
    G09.coeff (U p hp g) a m = (Real.sqrt p : ℂ) * r (p * m) := by
  rw [G09.coeff, dite_eq_left (And.intro ha hm)]
  obtain ⟨hy, hw⟩ := (R9.F11.nonzero ha hm).choose_spec
  exact (div_eq_iff hw).mpr (slice_U_whittaker hp ha ht hg hm hy)

private lemma power (u : ℝ) (j : ℕ) : eAdd (u * j) = eAdd u ^ j := by
  unfold eAdd
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- Orthogonality on the p translates for every signed frequency off pℤ. -/
lemma cancel (hp : 0 < p) (k : ℤ) (hk : k ∉ Set.range (fun m : ℤ ↦ (p : ℤ) * m))
    (x : ℝ) : (∑ j ∈ Finset.range p, eAdd ((k : ℝ) * ((x + j) / p))) = 0 := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hn : eAdd ((k : ℝ) / p) ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [mul_comm (m : ℂ)] at hm
    have he : (k : ℝ) / p = m := Complex.ofReal_injective (by
      rw [Complex.ofReal_intCast]
      exact mul_left_cancel₀ hpi hm)
    apply hk
    refine ⟨m, ?_⟩
    have et := (div_eq_iff hp').mp he
    rw [mul_comm] at et
    exact_mod_cast et.symm
  have hpow : eAdd ((k : ℝ) / p) ^ p = 1 := by
    rw [← power, div_mul_cancel₀ _ hp', HoloAL.eAdd_intCast]
  have step (j : ℕ) : eAdd ((k : ℝ) * ((x + j) / p)) =
      eAdd ((k : ℝ) / p * x) * eAdd ((k : ℝ) / p) ^ j := by
    rw [← power, ← Kl.eAdd_add]
    congr 1
    ring
  simp_rw [step]
  rw [← Finset.mul_sum, geom_sum_eq hn, hpow, sub_self, zero_div, mul_zero]

/-- Direct signed series proof, independent of coefficient recovery. -/
theorem hasSum_U (hp : 0 < p) (ha : 0 < a) (ht : 1/4 + t ^ 2 = (a : ℂ))
    (hg : B9.Fourier t r g) (z : ℍ) :
    HasSum (B9.term t (fun m ↦ (Real.sqrt p : ℂ) * r (p * m)) z) (U p hp g z) := by
  let v (j : ℕ) (k : ℤ) := mode150 a r (z.im / p) k * eAdd ((k : ℝ) * ((z.re + j) / p))
  have hv (j : ℕ) : HasSum (v j) (g (branch p hp j z)) := by
    simpa [v, branch, hpt] using (B9.sym_of_fourier ht hg).sum ha (branch p hp j z)
  let F (k : ℤ) := ∑ j ∈ Finset.range p, v j k
  have hs : HasSum F (∑ j ∈ Finset.range p, g (branch p hp j z)) :=
    hasSum_sum (f := v) (a := fun j ↦ g (branch p hp j z)) (fun j _ ↦ hv j)
  have hpn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hinj : Function.Injective (fun m : ℤ ↦ (p : ℤ) * m) :=
    fun _ _ h ↦ mul_left_cancel₀ hpn h
  have hz : ∀ k ∉ Set.range (fun m : ℤ ↦ (p : ℤ) * m), F k = 0 := by
    intro k hk
    simp only [F, v, ← Finset.mul_sum, cancel hp k hk, mul_zero]
  refine (((hinj.hasSum_iff hz).mpr hs).mul_left (Real.sqrt p : ℂ)⁻¹).congr_fun ?_
  intro m
  have e (j : ℕ) :
      eAdd ((((p : ℤ) * m : ℤ) : ℝ) * ((z.re + j) / p)) = eAdd ((m : ℝ) * z.re) := by
    simpa only [mul_neg, Int.cast_neg, neg_neg] using phase hp (-m) j z.re
  rw [B9.term_eq ht]
  simp only [Function.comp_apply, F, v, e, Finset.sum_const, Finset.card_range]
  rw [show ∀ c : ℂ, p • c = (p : ℝ) • c from fun c ↦ by
        rw [nsmul_eq_mul, Complex.real_smul, Complex.ofReal_natCast],
      factor hp]
  by_cases hm : m = 0
  · simp [hm, mode150]
  simp only [mode150, ite_eq_right hm, ite_eq_right (mul_ne_zero hpn hm)]
  have hscl := radial_scale hp a z.im m
  unfold R9.radial at hscl
  rw [hscl]
  ring

theorem fourier_U (hp : 0 < p) (ha : 0 < a) (ht : 1/4 + t ^ 2 = (a : ℂ))
    (hg : B9.Fourier t r g) :
    B9.Fourier t (fun m ↦ (Real.sqrt p : ℂ) * r (p * m)) (U p hp g) :=
  B9.fourier_of_signed ht (hasSum_U hp ha ht hg)

/-- Identify the representative with the complex affine formula. -/
theorem branch_coe (hp : 0 < p) (j : ℕ) (z : ℍ) :
    (branch p hp j z : ℂ) = ((z : ℂ) + j) / p := by
  simp only [branch, hpt, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast]
  conv_rhs => rw [← z.re_add_im]
  ring

/-- Cyclically rotate the translates, using only period one on the input line. -/
theorem periodic_U (hp : 0 < p) (hy : 0 < y)
    (hg : Function.Periodic (fun x ↦ g (hpt x (y / p) (div_pos hy (by exact_mod_cast hp)))) 1) :
    Function.Periodic (fun x ↦ U p hp g (hpt x y hy)) 1 := by
  intro x
  have hy' : 0 < y / (p : ℝ) := div_pos hy (by exact_mod_cast hp)
  let f (j : ℕ) := g (hpt ((x + j) / p) (y / p) hy')
  have h0 : f p = f 0 := by
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simpa only [f, Nat.cast_zero, add_zero, add_div, zero_div, div_self hp'] using hg (x / p)
  have h := (Finset.sum_range_succ' f p).symm.trans (Finset.sum_range_succ f p)
  rw [h0] at h
  simp only [U, branch_hpt]
  apply congrArg ((Real.sqrt p : ℂ)⁻¹ * ·)
  refine Eq.trans ?_ (add_right_cancel h)
  apply Finset.sum_congr rfl
  intro j _
  simp only [f, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℝ)]

/-- Both sides read by the R10 functional, including its zero-mode convention. -/
theorem coeff_U_coeff (hp : 0 < p) (ha : 0 < a) (ht : 1/4 + t ^ 2 = (a : ℂ))
    (hg : B9.Fourier t r g) (m : ℤ) :
    G09.coeff (U p hp g) a m = (Real.sqrt p : ℂ) * G09.coeff g a (p * m) := by
  by_cases hm : m = 0
  · simp [hm, G09.coeff]
  have hn : (p : ℤ) * m ≠ 0 := mul_ne_zero (by exact_mod_cast hp.ne') hm
  rw [coeff_U hp ha ht hg hm, G09.eq_coeff ha ht hg hn]

/-- Ready for a spectral row in any normalized chart. -/
theorem coeff_U_rhoW {q : ℕ} [NeZero q] (hp : 0 < p) (A : R7.Level q)
    (σ : SL2R) (hσ : IsScalingMatrix q σ) (i : ℕ) (hm : m ≠ 0) :
    G09.coeff (U p hp (fun z ↦ A.S.F.form i (σ • z))) (A.S.F.ev i) m =
      (Real.sqrt p : ℂ) * A.S.F.rhoW i σ (p * m) :=
  coeff_U hp (A.S.rows.positive i) (A.S.eig i) (A.spatial σ hσ i) hm

end H05
end R11
end GoldbachBelowTwo.Hydra051.Independent
