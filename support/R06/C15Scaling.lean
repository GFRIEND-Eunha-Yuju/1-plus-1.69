import C15Cusp
import B9Maass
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

namespace C15

/-! # From the normalized charts of T17 §2.3 to the project cusp condition -/

variable {q : ℕ} {f : ℍ → ℂ}

/-- Every integral chart admits a scaling matrix of the required special form.
The width is the positive generator of the translation congruence. -/
theorem scaling_for_gamma (hq : 0 < q) (γ : SL(2, ℤ)) :
    ∃ (w : ℕ) (hw : 0 < (w : ℤ)), w ∣ q ∧
      IsScalingMatrix q ((γ : SL2R) * Projective59.diag w hw) := by
  let u : Review200.PrintedRaw.Lift :=
    ⟨γ 0 0, γ 0 1, γ 1 0, γ 1 1, by simpa only [Matrix.det_fin_two] using γ.property⟩
  have eu : u.mat = (γ : SL2R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨d, hd, he⟩ := Bridge38.width_dvd q hq u.c
  let w := d.toNat
  have ew : (w : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hw : 0 < (w : ℤ) := ew.symm ▸ hd
  have hdiv : (w : ℤ) ∣ (q : ℤ) := by
    rw [ew]
    exact (he q).mp (dvd_mul_left _ _)
  refine ⟨w, hw, Int.natCast_dvd_natCast.mp hdiv, ?_⟩
  rw [← eu]
  exact (Projective59.scale_diag u w hw (by simpa only [ew] using he)
    (Bridge38.conj_iff q u)).1

/-- Both horizontal position and height must be divided by the same width. -/
theorem diag_unscale (w : ℕ) (hw : 0 < (w : ℤ)) (x y : ℝ) (hy : 0 < y)
    (hy' : 0 < y / (w : ℝ)) :
    Projective59.diag w hw • hpt (x / w) (y / w) hy' = hpt x y hy := by
  let s := Real.sqrt ((w : ℤ) : ℝ)
  let D := Projective59.diag w hw
  have h00 : D 0 0 = s := rfl
  have h01 : D 0 1 = 0 := rfl
  have h10 : D 1 0 = 0 := rfl
  have h11 : D 1 1 = s⁻¹ := rfl
  have hpos : 0 < (w : ℝ) := by exact_mod_cast hw
  have hs : (s : ℂ) ^ 2 = (w : ℂ) := by
    have hr : s ^ 2 = (w : ℝ) := by
      simp only [s, Int.cast_natCast, Real.sq_sqrt hpos.le]
    exact_mod_cast hr
  have hptc (a b : ℝ) (hb : 0 < b) :
      (hpt a b hb : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hpt]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply D]
  have ha (a : ℝ) : algebraMap ℝ ℝ a = a := rfl
  simp only [h00, h01, h10, h11, ha, Complex.ofReal_zero,
    Complex.ofReal_inv, zero_mul, add_zero, zero_add, div_inv_eq_mul]
  rw [mul_right_comm, ← sq, hs, hptc, hptc]
  push_cast
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

/-- A normalized Fourier expansion on every scaling matrix supplies the width,
the periodic series in the integral chart and the full project conclusion. -/
theorem cuspidal_of_scaling
    (hexp : ∀ σ : SL2R, IsScalingMatrix q σ →
      ∀ y : ℝ, ∀ hy : 0 < y, ∃ c : ℤ → ℂ, c 0 = 0 ∧
        ∀ t : ℝ, HasSum (fun m : ℤ ↦ c m * eAdd ((m : ℝ) * t))
          (f (σ • hpt t y hy))) :
    ∀ γ : SL(2, ℤ), ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0 : ℝ)..(q : ℝ), f (γ • hpt x y hy)) = 0 := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp [hq]
  apply cuspidal_of_hasSum
  intro γ
  obtain ⟨w, hw, hd, hσ⟩ := scaling_for_gamma hq γ
  have hp : 0 < (w : ℝ) := by exact_mod_cast hw
  refine ⟨w, by exact_mod_cast hw, hd, fun y hy ↦ ?_⟩
  obtain ⟨c, h0, hs⟩ := hexp _ hσ (y / w) (div_pos hy hp)
  refine ⟨c, h0, fun x ↦ ?_⟩
  have he := hs (x / w)
  rw [mul_smul, diag_unscale w hw x y hy, StripMatrix57.cast_smul] at he
  simpa only [mul_div_assoc] using he

/-- The project's ordinary symmetric sums yield the needed unconditional sums
by height comparison at positive eigenvalue. -/
theorem cuspidal_of_sym150 {a : ℝ} (ha : 0 < a)
    (hexp : ∀ σ : SL2R, IsScalingMatrix q σ →
      ∃ r : ℤ → ℂ, Sym150 a r (fun z ↦ f (σ • z))) :
    ∀ γ : SL(2, ℤ), ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0 : ℝ)..(q : ℝ), f (γ • hpt x y hy)) = 0 := by
  apply cuspidal_of_scaling
  intro σ hσ y hy
  obtain ⟨r, hr⟩ := hexp σ hσ
  refine ⟨mode150 a r y, by simp [mode150], fun t ↦ ?_⟩
  simpa [hpt] using hr.sum ha (hpt t y hy)

/-- T17, p. 150, weight zero, interpreted as ordinary paired convergence. -/
theorem cuspidal_of_T17 {a : ℝ} (ha : 0 < a)
    (hexp : ∀ σ : SL2R, IsScalingMatrix q σ →
      ∃ (t : ℂ) (r : ℤ → ℂ), 1/4 + t ^ 2 = (a : ℂ) ∧
        B9.Fourier t r (fun z ↦ f (σ • z))) :
    ∀ γ : SL(2, ℤ), ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0 : ℝ)..(q : ℝ), f (γ • hpt x y hy)) = 0 := by
  apply cuspidal_of_sym150 ha
  intro σ hσ
  obtain ⟨t, r, ht, hf⟩ := hexp σ hσ
  exact ⟨r, B9.sym_of_fourier ht hf⟩

/-- Direct interface to the project expansion predicate on an arbitrary row. -/
theorem cuspidal_of_expansion {A : Maa} (i : ℕ) (ha : 0 < A.ev i)
    (hexp : ∀ σ : SL2R, IsScalingMatrix q σ → Audit236.Expansion A σ) :
    ∀ γ : SL(2, ℤ), ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0 : ℝ)..(q : ℝ), A.form i (γ • hpt x y hy)) = 0 := by
  exact cuspidal_of_sym150 ha fun σ hσ ↦ ⟨A.rhoW i σ, hexp σ hσ i⟩

#print axioms scaling_for_gamma
#print axioms diag_unscale
#print axioms cuspidal_of_scaling
#print axioms cuspidal_of_sym150
#print axioms cuspidal_of_T17
#print axioms cuspidal_of_expansion
end C15
end R6
end GoldbachBelowTwo.Hydra051.Independent
