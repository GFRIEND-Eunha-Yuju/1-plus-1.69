import Review12
import I14
import H13
import H18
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J11

open H13
variable {p q : ℕ} {g : SL2R}

/-- The entry condition used by J02.incident_pullback and J02.incident_pushforward. -/
abbrev RationalBranch (g : SL2R) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ ∀ i j, ∃ n : ℤ, r * ent g i j = n

/-- Inversion in SL₂ preserves the specified common multiplier. -/
theorem scaled_inv {r : ℝ} (h : ∀ i j, ∃ n : ℤ, r * ent g i j = n) :
    ∀ i j, ∃ n : ℤ, r * ent g⁻¹ i j = n := by
  have neg (i j : Fin 2) : ∃ n : ℤ, r * -ent g i j = n := by
    obtain ⟨n, hn⟩ := h i j
    exact ⟨-n, by rw [mul_neg, hn, Int.cast_neg]⟩
  obtain ⟨e00, e01, e10, e11⟩ := lsEnt_inv g
  intro i j
  fin_cases i <;> fin_cases j
  · change ∃ n : ℤ, r * ent g⁻¹ 0 0 = n
    rw [e00]
    exact h 1 1
  · change ∃ n : ℤ, r * ent g⁻¹ 0 1 = n
    rw [e01]
    exact neg 0 1
  · change ∃ n : ℤ, r * ent g⁻¹ 1 0 = n
    rw [e10]
    exact neg 1 0
  · change ∃ n : ℤ, r * ent g⁻¹ 1 1 = n
    rw [e11]
    exact h 0 0

theorem rational_inv
    (h : ∃ r : ℝ, r ≠ 0 ∧ ∀ i j, ∃ n : ℤ, r * ent g i j = n) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ i j, ∃ n : ℤ, r * ent g⁻¹ i j = n := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, scaled_inv h⟩

/-- The upper branch clears to the integral matrix [1,b;0,p]. -/
theorem upper_scaled (hp : 0 < p) (b : ℕ) :
    ∀ i j, ∃ n : ℤ, Real.sqrt p * ent (H13.upper p hp b) i j = n := by
  have hs : Real.sqrt p ≠ 0 := by positivity
  intro i j
  refine ⟨(!![1, (b : ℤ); 0, (p : ℤ)]) i j, ?_⟩
  fin_cases i <;> fin_cases j <;> simp [ent, H13.upper] <;> field_simp

/-- The same multiplier clears the Fricke branch, including the lower entry -qb. -/
theorem star_scaled (hp : 0 < p) (q b : ℕ) :
    ∀ i j, ∃ n : ℤ, Real.sqrt p * ent (starBranch q p hp b) i j = n := by
  have hs : Real.sqrt p ≠ 0 := by positivity
  intro i j
  refine ⟨(!![(p : ℤ), 0; -(q : ℤ) * b, 1]) i j, ?_⟩
  change Real.sqrt p * (starBranch q p hp b).val i j = _
  rw [star_val]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

theorem upper_rational (hp : 0 < p) (b : ℕ) : RationalBranch (H13.upper p hp b) :=
  ⟨Real.sqrt p, by positivity, upper_scaled hp b⟩

theorem upper_inv_rational (hp : 0 < p) (b : ℕ) : RationalBranch (H13.upper p hp b)⁻¹ :=
  rational_inv (upper_rational hp b)

theorem star_rational (hp : 0 < p) (q b : ℕ) : RationalBranch (starBranch q p hp b) :=
  ⟨Real.sqrt p, by positivity, star_scaled hp q b⟩

theorem star_inv_rational (hp : 0 < p) (q b : ℕ) : RationalBranch (starBranch q p hp b)⁻¹ :=
  rational_inv (star_rational hp q b)

/-- The extra branch at the good prime, as in J03.U hp none, and its inverse. -/
theorem diagonal_rational (hp : 0 < p) :
    RationalBranch (H13.upper p hp 0)⁻¹ ∧ RationalBranch ((H13.upper p hp 0)⁻¹)⁻¹ :=
  ⟨upper_inv_rational hp 0, rational_inv (upper_inv_rational hp 0)⟩

theorem star_eq_fricke (hq : 0 < q) (hp : 0 < p) (b : ℕ) :
    starBranch q p hp b = (fricke q hq)⁻¹ * H13.upper p hp b * fricke q hq :=
  (fricke_branch hq hp b).symm

theorem star_inv_eq_fricke (hq : 0 < q) (hp : 0 < p) (b : ℕ) :
    (starBranch q p hp b)⁻¹ = (fricke q hq)⁻¹ * (H13.upper p hp b)⁻¹ * fricke q hq := by
  rw [star_eq_fricke hq hp b, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

/-- At zero offset the star branch is exactly the extra good-prime branch. -/
theorem star_zero (hp : 0 < p) (q : ℕ) :
    starBranch q p hp 0 = (H13.upper p hp 0)⁻¹ := by
  apply Subtype.ext
  rw [star_val, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [H13.upper]

theorem fricke_diagonal (hq : 0 < q) (hp : 0 < p) :
    (fricke q hq)⁻¹ * (H13.upper p hp 0)⁻¹ * fricke q hq = H13.upper p hp 0 := by
  rw [← star_inv_eq_fricke hq hp 0, star_zero, inv_inv]

theorem fricke_upper_rational (hq : 0 < q) (hp : 0 < p) (b : ℕ) :
    RationalBranch ((fricke q hq)⁻¹ * H13.upper p hp b * fricke q hq) ∧
    RationalBranch ((fricke q hq)⁻¹ * H13.upper p hp b * fricke q hq)⁻¹ := by
  rw [fricke_branch hq hp b]
  exact ⟨star_rational hp q b, star_inv_rational hp q b⟩

#print axioms scaled_inv
#print axioms rational_inv
#print axioms upper_scaled
#print axioms star_scaled
#print axioms upper_rational
#print axioms upper_inv_rational
#print axioms star_rational
#print axioms star_inv_rational
#print axioms diagonal_rational
#print axioms star_eq_fricke
#print axioms star_inv_eq_fricke
#print axioms star_zero
#print axioms fricke_diagonal
#print axioms fricke_upper_rational

end J11
end R13
end GoldbachBelowTwo.Hydra051.Independent
