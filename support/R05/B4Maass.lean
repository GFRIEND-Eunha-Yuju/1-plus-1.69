import Page151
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
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

namespace B4
open GoldbachBelowTwo.Hydra051
open Z216.Fold.Print.T17 (mode radial lineAt)
private abbrev Rows := Review207.Budget.Fold.Journal.Family
variable {q m : ℕ} {T : ℝ} {B D : Book}

/-- BHM p.704, weight zero, at infinity. sampleDI samples the horizontal Fourier
coefficient at a nonzero radial value. The normalization converts sqrt(y) K to W. -/
def rhoInfinity (a : ℝ) (u : ℍ → ℂ) (m : ℕ) : ℂ :=
  sampleDI a u m / (2 * (Real.sqrt m : ℂ))

/-- Only the rows, not an arbitrary coefficient table, enter the finite moment. -/
def moment (ev : ℕ → ℝ) (form : ℕ → ℍ → ℂ) (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ i ∈ S, (m : ℝ) * ‖rhoInfinity (ev i) (form i) m‖ ^ 2 /
    (Complex.cosh (Real.pi * spec (ev i))).re

/-- BHM (2.15), lower line. The source may use its own Hecke ONB. -/
def Printed215 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 1 ≤ T →
    ∀ m : ℕ, 1 ≤ m → ∃ F : Review207.Budget.Fold.Journal.Family, PeterssonONB q F ∧
      ∀ S : Finset ℕ, (∀ i, i ∈ S ↔ ‖spec (F.ev i)‖ ≤ T) →
      moment F.ev F.form S m ≤
        C * ((q : ℝ) * T * m) ^ ε * T ^ 2 * (m : ℝ) ^ (2 * (7/64) : ℝ)

theorem cosh_weight {a : ℝ} (ha : 0 < a) :
    (Complex.cosh (Real.pi * spec a)).re = (mWeight a)⁻¹ ∧
    ‖Complex.cosh (Real.pi * spec a)‖ = (mWeight a)⁻¹ := by
  have e : Complex.cosh (Real.pi * spec a) = ((mWeight a)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv, Audit236.spectral_weight, inv_inv]
  rw [e, Complex.ofReal_re, Complex.norm_of_nonneg (inv_pos.mpr (weight_pos_of_pos ha)).le]
  exact ⟨rfl, rfl⟩

/-- The sample cannot use the zero fallback, even on exceptional rows. -/
theorem sample_eq (b : AtM B q 1) (i : ℕ) (hm : 0 < m) :
    sampleDI (B.ev i) (B.form i) m = B.rho i 1 m := by
  simpa only [one_smul] using b.sample i (Int.natCast_ne_zero.mpr hm.ne')

theorem rho_eq (b : AtM B q 1) (i : ℕ) (hm : 0 < m) :
    rhoInfinity (B.ev i) (B.form i) m = rm17 B 1 false i m := by
  rw [rhoInfinity, sample_eq b i hm]
  rfl

theorem radial_scale (t : ℂ) (w : ℍ) {m : ℕ} (hm : 0 < m) :
    W0 (Complex.I * t) (4 * Real.pi * m * w.im) =
      (2 * (Real.sqrt m : ℂ)) * Z216.Fold.Print.T17.radial t m w := by
  have nz := Int.natCast_ne_zero.mpr hm.ne'
  have e : 4 * Real.pi * m * w.im / Real.pi = 2^2 * (m:ℝ) * w.im := by
    field_simp
    ring
  rw [W0, Z216.Fold.Print.T17.radial, ite_eq_right nz, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg m), e, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
    show 4 * Real.pi * m * w.im / 2 = 2 * Real.pi * m * w.im by ring]
  push_cast
  ring

/-- At every height. The projection is a conclusion, never an input. -/
theorem read704 (b : AtM B q 1) (i : ℕ) (hm : 0 < m) (w : ℍ) :
    Z216.Fold.Print.T17.mode (lineAt (B.form i) w) m =
      rhoInfinity (B.ev i) (B.form i) m *
        W0 (Complex.I * spec (B.ev i)) (4 * Real.pi * m * w.im) := by
  have h := (b.read i).project w (m : ℤ)
  simp only [one_smul] at h
  have hn : 2 * (Real.sqrt m : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [h, rhoInfinity, sample_eq b i hm, radial_scale _ _ hm, ← mul_assoc, div_mul_cancel₀ _ hn]

theorem unique704 (b : AtM B q 1) (i : ℕ) (hm : 0 < m) (r : ℂ) :
    (∀ w : ℍ, Z216.Fold.Print.T17.mode (lineAt (B.form i) w) m =
      r * W0 (Complex.I * spec (B.ev i)) (4 * Real.pi * m * w.im)) ↔
    r = rhoInfinity (B.ev i) (B.form i) m := by
  refine ⟨fun h ↦ ?_, fun e ↦ e.symm ▸ read704 b i hm⟩
  obtain ⟨w, hw⟩ := b.radial_ne i (Int.natCast_ne_zero.mpr hm.ne')
  have e := (h w).symm.trans (read704 b i hm w)
  rw [radial_scale _ _ hm] at e
  have hn : 2 * (Real.sqrt m : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by positivity))
  exact mul_right_cancel₀ (mul_ne_zero hn hw) e

theorem to_point (b : AtM B q 1) (T : ℝ) (hm : 0 < m) :
    moment B.ev B.form (mc17 b.basis.discrete T) m =
      Audit236.point (mc17 b.basis.discrete T) (mW B) (rm17 B 1 false) m := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (m : ℝ) * ‖rhoInfinity (B.ev i) (B.form i) m‖ ^ 2 /
    (Complex.cosh (Real.pi * spec (B.ev i))).re =
    mWeight (B.ev i) * ‖rm17 B 1 false i m‖ ^ 2 * (m : ℝ)
  rw [rho_eq b i hm, (cosh_weight (b.basis.pos i)).1, div_eq_mul_inv, inv_inv]
  ring

/-- With eigenspace multiplicities, at both closed endpoints. -/
theorem rotate (b : AtM B q 1) (d : AtM D q 1) (T : ℝ) (hm : 0 < m) :
    moment B.ev B.form (mc17 b.basis.discrete T) m =
      moment D.ev D.form (mc17 d.basis.discrete T) m := by
  rw [to_point b T hm, to_point d T hm, b.point d T hm]

#print axioms unique704
#print axioms rotate
end B4
end GoldbachBelowTwo.Hydra051.Independent
