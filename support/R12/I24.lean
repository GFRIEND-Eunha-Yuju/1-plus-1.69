import Forum11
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
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace I24

variable {q p : ℕ}

/-- The two scalar factors in the normalized Hecke operator at the upper branch. -/
theorem upper_factor (hp : 0 < p) (k : ℕ) :
    GoodOp.outer (k : ℤ) p * GoodOp.factor (k : ℤ) p =
      (Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ) ^ (-(k : ℤ)) := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp
  unfold GoodOp.outer GoodOp.factor
  rw [Int.cast_natCast, ← Complex.ofReal_mul, zpow_neg, zpow_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [← Real.rpow_add h, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h.le,
    ← Real.rpow_neg h.le, ← Real.rpow_neg h.le, ← Real.rpow_add h]
  congr 1
  ring

/-- A normalized upper slash has constant automorphy factor. -/
theorem slash_upper (hp : 0 < p) (b k : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    slashH (H13.upper p hp b) k f z =
      f (affineMap 1 b p z) * (Real.sqrt p : ℂ) ^ (-(k : ℤ)) := by
  have h : (p : ℝ) / Real.sqrt p = Real.sqrt p :=
    (div_eq_iff (by positivity : Real.sqrt p ≠ 0)).mpr
      (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
  rw [slashH, H13.upper_smul,
    show ent (H13.upper p hp b) 1 0 = 0 from rfl,
    show ent (H13.upper p hp b) 1 1 = (p : ℝ) / Real.sqrt p from rfl,
    h, Complex.ofReal_zero, zero_mul, zero_add]

/-- The bad-prime action in determinant-one upper representatives. -/
theorem hecke_bad (hp : p.Prime) (hd : p ∣ q) (k : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    heckeOp (k : ℤ) q p f z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i : Fin p, slashH (H13.upper p hp.pos i) k f z := by
  have he : heckeOp (k : ℤ) q p f z = GoodOp.outer k p *
      (GoodOp.factor k p * ∑ b ∈ Finset.range p, f (affineMap 1 b p z)) := by
    simp only [heckeOp, H13.bad_divisors hp hd, Finset.sum_singleton, Nat.div_one,
      GoodOp.outer, GoodOp.factor, Finset.mul_sum]
  rw [he, ← mul_assoc, upper_factor hp.pos, Finset.sum_range, mul_assoc]
  simp only [slash_upper, ← Finset.sum_mul]
  rw [mul_comm ((Real.sqrt p : ℂ) ^ (-(k : ℤ)))]

/-- With inverse Fricke on the input, branch conjugation holds at every weight. -/
theorem hecke_fricke_inv_bad (hq : 0 < q) (hp : p.Prime) (hd : p ∣ q)
    (k : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    slashH (fricke q hq) k (heckeOp (k : ℤ) q p (slashH (fricke q hq)⁻¹ k f)) z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i : Fin p, slashH (H13.starBranch q p hp.pos i) k f z := by
  rw [funext (hecke_bad hp hd k (slashH (fricke q hq)⁻¹ k f))]
  calc
    _ = (Real.sqrt p : ℂ)⁻¹ * ∑ i : Fin p,
        slashH (fricke q hq) k
          (slashH (H13.upper p hp.pos i) k (slashH (fricke q hq)⁻¹ k f)) z := by
      simp only [slashH, mul_assoc, Finset.sum_mul]
    _ = _ := by simp only [Action62.compose, H13.fricke_branch]

/-- The central sign between Fricke and its inverse disappears at even weight. -/
theorem slash_fricke_inv (hq : 0 < q) {k : ℕ} (hk : Even k) (f : ℍ → ℂ) :
    slashH (fricke q hq)⁻¹ k f = slashH (fricke q hq) k f := by
  funext z
  simp only [slashH, FrickePoint43.inv_action hq]
  rw [(lsEnt_inv (fricke q hq)).2.2.1, (lsEnt_inv (fricke q hq)).2.2.2]
  simp [ent, fricke, zpow_neg, hk.neg_pow]

/-- The Fricke-conjugated bad-prime action at even weight, using W on both sides. -/
theorem hecke_fricke_bad (hq : 0 < q) (hp : p.Prime) (hd : p ∣ q)
    {k : ℕ} (hk : Even k) (f : ℍ → ℂ) (z : ℍ) :
    slashH (fricke q hq) k (heckeOp (k : ℤ) q p (slashH (fricke q hq) k f)) z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i : Fin p, slashH (H13.starBranch q p hp.pos i) k f z := by
  rw [← slash_fricke_inv hq hk f]
  exact hecke_fricke_inv_bad hq hp hd k f z

/-- Function equality for rewriting the bad-prime action under a linear map. -/
theorem hecke_bad_eq_sum (hp : p.Prime) (hd : p ∣ q) (k : ℕ) (f : ℍ → ℂ) :
    heckeOp (k : ℤ) q p f =
      (Real.sqrt p : ℂ)⁻¹ • ∑ i : Fin p, slashH (H13.upper p hp.pos i) k f := by
  funext z
  simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hecke_bad hp hd k f z

/-- Function equality for the even-weight Fricke conjugate. -/
theorem hecke_fricke_bad_eq_sum (hq : 0 < q) (hp : p.Prime) (hd : p ∣ q)
    {k : ℕ} (hk : Even k) (f : ℍ → ℂ) :
    slashH (fricke q hq) k (heckeOp (k : ℤ) q p (slashH (fricke q hq) k f)) =
      (Real.sqrt p : ℂ)⁻¹ • ∑ i : Fin p, slashH (H13.starBranch q p hp.pos i) k f := by
  funext z
  simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hecke_fricke_bad hq hp hd hk f z

#print axioms upper_factor
#print axioms slash_upper
#print axioms hecke_bad
#print axioms hecke_fricke_inv_bad
#print axioms slash_fricke_inv
#print axioms hecke_fricke_bad
#print axioms hecke_bad_eq_sum
#print axioms hecke_fricke_bad_eq_sum
end I24
end R12
end GoldbachBelowTwo.Hydra051.Independent
