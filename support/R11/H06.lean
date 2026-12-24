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

namespace H06

variable {p : ℕ} {a y : ℝ} {t : ℂ} {r : ℤ → ℂ} {g : ℍ → ℂ}

/-- Weight-zero pullback, with the normalizing scalar included. -/
def lower (p : ℕ) (hp : 0 < p) (g : ℍ → ℂ) (z : ℍ) : ℂ :=
  g (hpt (p * z.re) (p * z.im) (mul_pos (by exact_mod_cast hp) z.im_pos)) /
    (Real.sqrt p : ℂ)

/-- Extension by zero from the subgroup of multiples of p, on signed indices. -/
def lowerCoeff (p : ℕ) (r : ℤ → ℂ) (m : ℤ) : ℂ :=
  if (p : ℤ) ∣ m then r (m / (p : ℤ)) / (Real.sqrt p : ℂ) else 0

theorem lowerCoeff_mul (hp : 0 < p) (r : ℤ → ℂ) (n : ℤ) :
    lowerCoeff p r ((p : ℤ) * n) = r n / (Real.sqrt p : ℂ) := by
  have h : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [lowerCoeff, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left n h]

/-- Reindex a single absolutely summable horizontal expansion, including its mean. -/
theorem hasSum_lower (hp : 0 < p) {x : ℝ} {v : ℂ}
    (h : HasSum (fun n : ℤ ↦ r n * eAdd ((n : ℝ) * (p * x))) v) :
    HasSum (fun m : ℤ ↦ lowerCoeff p r m * eAdd ((m : ℝ) * x)) (v / (Real.sqrt p : ℂ)) := by
  have hpi : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hi : Function.Injective (fun n : ℤ ↦ (p : ℤ) * n) :=
    fun _ _ hmn ↦ mul_left_cancel₀ hpi hmn
  refine (hi.hasSum_iff ?_).mp ?_
  · intro m hm
    have hd : ¬ (p : ℤ) ∣ m := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
    rw [lowerCoeff, ite_eq_right hd, zero_mul]
  · have e (n : ℤ) : (((p : ℤ) * n : ℤ) : ℝ) * x = (n : ℝ) * (p * x) := by
      rw [Int.cast_mul, Int.cast_natCast]
      ring
    simpa only [Function.comp_def, lowerCoeff_mul hp, e, div_mul_eq_mul_div] using
      h.div_const (Real.sqrt p : ℂ)

/-- Extraction on the unit interval from the original horizontal series alone. -/
theorem integral_lower (hp : 0 < p) {u : ℝ → ℂ}
    (hu : ∀ x : ℝ, HasSum (fun n : ℤ ↦ r n * eAdd ((n : ℝ) * x)) (u x)) (m : ℤ) :
    (∫ x in (0 : ℝ)..1, u (p * x) / (Real.sqrt p : ℂ) * eAdd (-(m : ℝ) * x)) =
      lowerCoeff p r m :=
  extract (a := lowerCoeff p r) (v := fun x ↦ u (p * x) / (Real.sqrt p : ℂ))
    (fun x _ ↦ hasSum_lower hp (x := x) (hu (p * x))) m

theorem radial_mul (p : ℕ) (a : ℝ) (n : ℤ) (y : ℝ) :
    R9.radial a ((p : ℤ) * n) y = R9.radial a n (p * y) := by
  simp only [R9.radial, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
  congr 1
  ring

theorem mode_lower (hp : 0 < p) (a : ℝ) (r : ℤ → ℂ) (y : ℝ) (m : ℤ) :
    lowerCoeff p (mode150 a r (p * y)) m = mode150 a (lowerCoeff p r) y m := by
  by_cases hd : (p : ℤ) ∣ m
  · obtain ⟨n, rfl⟩ := hd
    have hpi : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [lowerCoeff_mul hp]
    by_cases hn : n = 0
    · simp only [hn, mul_zero, mode150, ite_true, zero_div]
    · rw [mode150, ite_eq_right hn, mode150, ite_eq_right (mul_ne_zero hpi hn), lowerCoeff_mul hp]
      change r n * R9.radial a n (p * y) / (Real.sqrt p : ℂ) =
        r n / (Real.sqrt p : ℂ) * R9.radial a ((p : ℤ) * n) y
      rw [radial_mul, div_mul_eq_mul_div]
  · simp only [lowerCoeff, ite_eq_right hd, mode150, zero_mul, ite_self]

theorem lower_hpt (hp : 0 < p) (g : ℍ → ℂ) (x : ℝ) (hy : 0 < y) :
    lower p hp g (hpt x y hy) =
      g (hpt (p * x) (p * y) (mul_pos (by exact_mod_cast hp) hy)) / (Real.sqrt p : ℂ) := by
  simp [lower, hpt]

/-- The original paired expansion supplies the whole horizontal series of the pullback. -/
theorem hasSum_mode_lower (hp : 0 < p) (ha : 0 < a) (ht : 1/4 + t ^ 2 = (a : ℂ))
    (hg : B9.Fourier t r g) (hy : 0 < y) (x : ℝ) :
    HasSum (fun m : ℤ ↦ mode150 a (lowerCoeff p r) y m * eAdd ((m : ℝ) * x))
      (lower p hp g (hpt x y hy)) := by
  have hpy : 0 < (p : ℝ) * y := mul_pos (by exact_mod_cast hp) hy
  have hs := B9.sym_of_fourier ht hg
  have h : HasSum (fun n : ℤ ↦ mode150 a r (p * y) n * eAdd ((n : ℝ) * (p * x)))
      (g (hpt (p * x) (p * y) hpy)) := by
    rw [← show Review200.PrintedRaw.line (p * y) hpy (p * x) = hpt (p * x) (p * y) hpy from rfl]
    simpa only [sub_zero] using (hs _ hpy).hasSum (hs.abs ha hpy) (p * x)
  rw [lower_hpt]
  simpa only [mode_lower hp] using hasSum_lower hp (x := x) h

/-- At every positive height, even at radial zeros. The cusp mean is zero. -/
theorem slice_lower (hp : 0 < p) (ha : 0 < a) (ht : 1/4 + t ^ 2 = (a : ℂ))
    (hg : B9.Fourier t r g) (hy : 0 < y) (m : ℤ) :
    R9.slice (lower p hp g ∘ UpperHalfPlane.ofComplex) m y =
      mode150 a (lowerCoeff p r) y m := by
  simp only [R9.slice, fun x ↦ R9.F18.atXY_hpt (lower p hp g) x y hy]
  exact extract (a := mode150 a (lowerCoeff p r) y)
    (v := fun x ↦ lower p hp g (hpt x y hy)) (fun x _ ↦ hasSum_mode_lower hp ha ht hg hy x) m

/-- Recover the signed spectral coefficient from R10's specified nonvanishing height. -/
theorem coeff_lower (hp : 0 < p) (ha : 0 < a) (ht : 1/4 + t ^ 2 = (a : ℂ))
    (hg : B9.Fourier t r g) {m : ℤ} (hm : m ≠ 0) :
    R10.G09.coeff (lower p hp g) a m =
      if (p : ℤ) ∣ m then r (m / (p : ℤ)) / (Real.sqrt p : ℂ) else 0 := by
  rw [R10.G09.coeff, dite_eq_left (And.intro ha hm)]
  obtain ⟨hy, hw⟩ := (R9.F11.nonzero ha hm).choose_spec
  apply (div_eq_iff hw).mpr
  rw [slice_lower hp ha ht hg hy, mode150, ite_eq_right hm]
  rfl

/-- In any normalized chart the original coefficients are the stored R7 values. -/
theorem coeff_lower_chart {q : ℕ} [NeZero q] (hp : 0 < p)
    (A : R7.Level q) (σ : SL2R) (hσ : IsScalingMatrix q σ) (i : ℕ)
    {m : ℤ} (hm : m ≠ 0) :
    R10.G09.coeff (lower p hp (fun z ↦ A.S.F.form i (σ • z))) (A.S.F.ev i) m =
      if (p : ℤ) ∣ m then A.S.F.rhoW i σ (m / (p : ℤ)) / (Real.sqrt p : ℂ) else 0 :=
  coeff_lower hp (A.S.rows.positive i) (A.S.eig i) (A.spatial σ hσ i) hm

/- Direct integral version, independent of the existence of a Fourier expansion. -/

private theorem phase_periodic {u : ℝ → ℂ} (hu : Function.Periodic u 1) (m : ℤ) :
    Function.Periodic (fun x ↦ u x * eAdd (-(m : ℝ) * x)) 1 := by
  have e : eAdd (-(m : ℝ)) = 1 := by
    simpa only [Int.cast_neg] using HoloAL.eAdd_intCast (-m)
  intro x
  dsimp only
  rw [hu x, mul_add, mul_one, Kl.eAdd_add, e, mul_one]

private theorem average_mul (hp : 0 < p) {u : ℝ → ℂ} (hu : Function.Periodic u 1) :
    (∫ x in (0 : ℝ)..1, u (p * x)) = ∫ x in (0 : ℝ)..1, u x := by
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hper : Function.Periodic u (p : ℝ) := by
    simpa only [nsmul_eq_mul, mul_one] using hu.nsmul p
  rw [intervalIntegral.integral_comp_mul_left u hpr, mul_zero, mul_one]
  by_cases hi : IntervalIntegrable u volume 0 (p : ℝ)
  · have h := hu.intervalIntegral_add_zsmul_eq (p : ℤ) 0 (hper.intervalIntegrable₀ hpr hi)
    simp only [zsmul_eq_mul, Int.cast_natCast, mul_one, zero_add] at h
    rw [h, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel_left₀ hpc]
  · have hi1 : ¬ IntervalIntegrable u volume 0 1 :=
      fun h ↦ hi (hu.intervalIntegrable₀ one_ne_zero h _ _)
    rw [intervalIntegral.integral_undef hi, intervalIntegral.integral_undef hi1, smul_zero]

private theorem phase_ne_one (hp : 0 < p) {m : ℤ} (hd : ¬ (p : ℤ) ∣ m) :
    eAdd (-(m : ℝ) / p) ≠ 1 := by
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  intro he
  rw [eAdd, Complex.exp_eq_one_iff] at he
  obtain ⟨k, hk⟩ := he
  rw [mul_comm (k : ℂ)] at hk
  have e : -(m : ℝ) / p = (k : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    exact mul_left_cancel₀ hpi hk
  apply hd
  refine ⟨-k, ?_⟩
  have h : (m : ℝ) = (p : ℝ) * (-(k : ℝ)) := by
    rw [mul_neg, mul_comm, ← (div_eq_iff hpr).mp e, neg_neg]
  exact_mod_cast h

/-- Translation by 1/p forces the integral to vanish outside pℤ. -/
theorem integral_zero_of_not_dvd (hp : 0 < p) {u : ℝ → ℂ} (hu : Function.Periodic u 1)
    {m : ℤ} (hd : ¬ (p : ℤ) ∣ m) :
    (∫ x in (0 : ℝ)..1, u (p * x) * eAdd (-(m : ℝ) * x)) = 0 := by
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hper : Function.Periodic u (p : ℝ) := by
    simpa only [nsmul_eq_mul, mul_one] using hu.nsmul p
  have hpull : Function.Periodic (fun x : ℝ ↦ u (p * x)) 1 := by
    intro x
    dsimp only
    rw [mul_add, mul_one, hper]
  let v (x : ℝ) := u (p * x) * eAdd (-(m : ℝ) * x)
  have hv : Function.Periodic v 1 := phase_periodic hpull m
  have shift (x : ℝ) : v (x + 1 / p) = v x * eAdd (-(m : ℝ) / p) := by
    unfold v
    rw [mul_add, mul_one_div_cancel hpr, hu, mul_add, Kl.eAdd_add, ← mul_div_assoc,
      mul_one, mul_assoc]
  change (∫ x in (0 : ℝ)..1, v x) = 0
  by_contra hz
  apply phase_ne_one hp hd
  apply mul_left_cancel₀ hz
  rw [mul_one, ← intervalIntegral.integral_mul_const]
  simp_rw [← shift]
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ) (1 / p),
      hv.intervalIntegral_add_eq (1 / p) 0, zero_add]

/-- Direct horizontal Fourier rule. Only periodicity on the original line is needed.
As usual for Lean interval integrals, nonintegrable inputs are assigned integral zero. -/
theorem integral_lower_periodic (hp : 0 < p) {u : ℝ → ℂ} (hu : Function.Periodic u 1)
    (m : ℤ) :
    (∫ x in (0 : ℝ)..1, u (p * x) / (Real.sqrt p : ℂ) * eAdd (-(m : ℝ) * x)) =
      lowerCoeff p (fun n ↦ ∫ x in (0 : ℝ)..1, u x * eAdd (-(n : ℝ) * x)) m := by
  simp_rw [div_mul_eq_mul_div]
  rw [intervalIntegral.integral_div]
  by_cases hd : (p : ℤ) ∣ m
  · obtain ⟨n, rfl⟩ := hd
    rw [lowerCoeff_mul hp]
    have e (x : ℝ) : -(((p : ℤ) * n : ℤ) : ℝ) * x = -(n : ℝ) * (p * x) := by
      rw [Int.cast_mul, Int.cast_natCast]
      ring
    simp_rw [e]
    exact congrArg (fun z : ℂ ↦ z / (Real.sqrt p : ℂ)) (average_mul hp (phase_periodic hu n))
  · rw [lowerCoeff, ite_eq_right hd, integral_zero_of_not_dvd hp hu hd, zero_div]

/-- R9 slice formula for arbitrary weight-zero data periodic at the single height p*y. -/
theorem slice_lower_periodic (hp : 0 < p) (hy : 0 < y)
    (hper : Function.Periodic (fun x ↦ R9.atXY (g ∘ UpperHalfPlane.ofComplex) x (p * y)) 1)
    (m : ℤ) :
    R9.slice (lower p hp g ∘ UpperHalfPlane.ofComplex) m y =
      if (p : ℤ) ∣ m then
        R9.slice (g ∘ UpperHalfPlane.ofComplex) (m / (p : ℤ)) (p * y) / (Real.sqrt p : ℂ)
      else 0 := by
  have hpy : 0 < (p : ℝ) * y := mul_pos (by exact_mod_cast hp) hy
  have e (x : ℝ) : R9.atXY (lower p hp g ∘ UpperHalfPlane.ofComplex) x y =
      R9.atXY (g ∘ UpperHalfPlane.ofComplex) (p * x) (p * y) / (Real.sqrt p : ℂ) := by
    rw [R9.F18.atXY_hpt _ _ _ hy, lower_hpt, R9.F18.atXY_hpt _ _ _ hpy]
  simp only [R9.slice, e]
  exact integral_lower_periodic hp hper m

end H06
end R11
end GoldbachBelowTwo.Hydra051.Independent
