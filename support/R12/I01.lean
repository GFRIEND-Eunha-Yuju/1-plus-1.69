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

namespace I01

variable {q p : ℕ}

/-- The upper triangular terms are precisely the translates used in the Fourier pullback. -/
theorem affine_upper (hp : 0 < p) (b : ℕ) (z : ℍ) :
    affineMap 1 b p z = H05.branch p hp b z := by
  apply UpperHalfPlane.ext
  rw [H05.branch_coe]
  simp [affineMap, hp]

/-- The diagonal term, including the weight-zero normalization. -/
theorem affine_lower (hp : 0 < p) (f : ℍ → ℂ) (z : ℍ) :
    (Real.sqrt p : ℂ)⁻¹ * f (affineMap p 0 1 z) = H06.lower p hp f z := by
  rw [H06.lower, div_eq_inv_mul]
  congr 2
  apply UpperHalfPlane.ext
  simp [affineMap, hp, hpt, mul_assoc, ← mul_add, z.re_add_im]

/-- At a prime dividing the level, only the upper translates survive. -/
theorem heckeOp_of_dvd (hp : p.Prime) (hd : p ∣ q) (f : ℍ → ℂ) (z : ℍ) :
    heckeOp 0 q p f z = H05.U p hp.pos f z := by
  rw [H13.hecke_bad hp hd]
  simp only [H13.upper_smul, affine_upper hp.pos, H05.U]

/-- Away from the level both divisors of the prime survive the coprimality filter. -/
theorem good_divisors (hp : p.Prime) (hd : ¬ p ∣ q) :
    (p.divisors.filter fun a ↦ a.Coprime q) = {1, p} := by
  rw [hp.divisors]
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr hd
  ext a
  rw [Finset.mem_filter]
  refine ⟨And.left, fun ha ↦ ⟨ha, ?_⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact Nat.coprime_one_left _
  · exact hc

/-- Away from the level the extra divisor gives the single diagonal term. -/
theorem heckeOp_of_not_dvd (hp : p.Prime) (hd : ¬ p ∣ q) (f : ℍ → ℂ) (z : ℍ) :
    heckeOp 0 q p f z = H05.U p hp.pos f z + H06.lower p hp.pos f z := by
  have hn : 1 ∉ ({p} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hp.ne_one.symm
  rw [← affine_lower hp.pos]
  simp only [heckeOp, good_divisors hp hd, Finset.sum_insert hn, Finset.sum_singleton,
    Nat.div_one, Nat.div_self hp.pos, Finset.sum_range_one, affine_upper hp.pos, H05.U]
  simp [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg (Nat.cast_nonneg p), mul_add]

/-- The R11 Fourier pullback is the weight-zero Hecke operator at every prime. -/
theorem branch_eq_heckeOp (hp : p.Prime) (f : ℍ → ℂ) (z : ℍ) :
    R11.Pull.branch q p hp.pos f z = heckeOp 0 q p f z := by
  by_cases hd : p ∣ q
  · rw [R11.Pull.branch, ite_eq_left hd, add_zero, heckeOp_of_dvd hp hd]
  · rw [R11.Pull.branch, ite_eq_right hd, heckeOp_of_not_dvd hp hd]

#print axioms heckeOp_of_dvd
#print axioms heckeOp_of_not_dvd
#print axioms branch_eq_heckeOp

end I01
end R12
end GoldbachBelowTwo.Hydra051.Independent
