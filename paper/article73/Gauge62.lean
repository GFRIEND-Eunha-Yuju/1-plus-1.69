import FreeRoot62
import Isometry208
import RightAxis60
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.Gauge62
open PairRead60
section Formal
variable {C : Type} [Fintype C] [DecidableEq C]

/-- Row orthogonality for the formal inner product divided by the volume.
The scalar is not an implicit choice of spectral measure. -/
def Frame (V : ℝ) (U : Matrix C C ℂ) : Prop :=
  U * ((4 * (Real.pi:ℂ) / V) • Uᴴ) = 1

theorem parseval {V : ℝ} {U : Matrix C C ℂ} (onb : Frame V U) (x y : C → ℂ) :
    (4 * (Real.pi:ℂ) / V) * pairing (U *ᵥ x) (U *ᵥ y) = pairing x y := by
  have e : ((4 * (Real.pi:ℂ) / V) • Uᴴ) * U = 1 := mul_eq_one_comm.mp onb
  rw [Matrix.smul_mul] at e
  rw [pairing,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
  change (4 * (Real.pi:ℂ) / V) • (_ : ℂ) = _
  rw [← dotProduct_smul,← Matrix.smul_mulVec,e,Matrix.one_mulVec]
  rfl

/-- PY's signed rho, with the archimedean sign already absorbed. -/
def rho (U : Matrix C C ℂ) (x : C → ℂ) :=
  (Real.sqrt Real.pi : ℂ) • (U *ᵥ x)

omit [DecidableEq C] in
theorem product (U : Matrix C C ℂ) (x y : C → ℂ) :
    pairing (rho U x) (rho U y) = (Real.pi:ℂ) * pairing (U *ᵥ x) (U *ᵥ y) := by
  have e : (Real.sqrt Real.pi:ℂ) * (Real.sqrt Real.pi:ℂ) = (Real.pi:ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt Real.pi_pos.le]
  unfold pairing rho dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul',Complex.star_def,Complex.conj_ofReal]
  linear_combination (conj ((U *ᵥ x) i) * (U *ᵥ y) i) * e

/-- Conditional normalization identity, not a statement of the published formula. The factor 4π/V, Whittaker factor and Mellin factor leave exactly 1/(4π). -/
theorem scalar {V : ℝ} {U : Matrix C C ℂ} (onb : Frame V U) (x y : C → ℂ) (k : ℂ) :
    (4 * (Real.pi:ℂ) / V) * (k / (4 * (Real.pi:ℂ)^2)) * pairing (rho U x) (rho U y) =
    (1/(4*(Real.pi:ℂ))) * (pairing x y * k) := by
  rw [product,← parseval onb x y]
  have ep : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
end Formal

variable {q h n : ℕ} [NeZero q]
abbrev Change (q : ℕ) := Matrix (IndexB q) (IndexB q) ℂ

def lo (q h : ℕ) [NeZero q] (t : ℝ) (i : IndexB q) := slot i 1 h t
def hi (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (t : ℝ) (i : IndexB q) :=
  slot i (sigmaOne q) (Review101.idx b n) t

theorem fold (b : Bool) (hh : 0 < h) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    pairing (lo q h t) (hi q b n t) + pairing (lo q h (-t)) (hi q b n (-t)) =
      FoldPairs.density q b h n t := by
  rw [PairRead60.density q b hh hn ht.ne',folded, Finset.sum_add_distrib]
  rfl

#print axioms parseval
#print axioms scalar
#print axioms fold
end GoldbachBelowTwo.Hydra051.Gauge62
