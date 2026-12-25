import EKCut051
import FoldTrace051
/-! The actual negative K transform, and the two infinity charts. No identification
of the discrete bases or of individual continuous rows is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical ComplexConjugate ContDiff
open MeasureTheory Set Filter Topology GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.FoldPairs
open EKUnique

def test (u : ℝ → ℂ) : Prop := ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ioi 0

def negK (u : ℝ → ℂ) (t : ℂ) : ℂ :=
  8 * Complex.cosh (Real.pi * t) * ∫ x in Ioi (0:ℝ),
    besselK (2 * Complex.I * t) x * u x / (x:ℂ)

theorem negK_real (u : ℝ → ℂ) (t : ℝ) : negK u t = Scalar208.kernel true u t := by
  simp only [negK,← Complex.ofReal_mul,← Complex.ofReal_cosh,Scalar208.kernel,ite_true,
    Scalar208.kp,Scalar208.order2]

theorem negK_exc (u : ℝ → ℂ) (θ : ℝ) :
    negK u (-(θ:ℂ) * Complex.I) = Z216.Fold.Print.exceptional true u θ := by
  have e : 2 * Complex.I * (-(θ:ℂ) * Complex.I) = 2 * θ := by
    rw [show 2 * Complex.I * (-(θ:ℂ) * Complex.I) = -2 * θ * Complex.I^2 by ring,
        Complex.I_sq]; ring
  rw [negK,e, ← mul_assoc (Real.pi:ℂ),mul_neg,← Complex.ofReal_mul,neg_mul,Complex.cosh_neg,
    Complex.cosh_mul_I, ← Complex.ofReal_cos]
  rfl

theorem negK_meas {u : ℝ → ℂ} (hu : test u) : Measurable (fun t : ℝ => negK u t) := by
  simp_rw [negK_real]
  exact Scalar208.kernel_meas hu.1.continuous.measurable true

def infinityCol (z h j : ℕ) (t : ℝ) : ℂ :=
  ∑' i : Both z, conj (col z 1 h t i) * col z 1 (Review101.idx true (j+1)) t i

/-- Two infinity-to-infinity trace formulae with the same geometric side.
The atomic enumeration is a disjoint union with zeros in the other table.
Continuous columns are normalized by sqrt(n/cosh), so only 1/(4π) is external. -/
def traceAt (v a : ℕ → ℂ) (A : ℝ → ℂ) (u : ℝ → ℂ) : ℂ :=
  (∫ i, negK u (v i) * a i ∂Measure.count) +
    (1/(4*Real.pi):ℂ) * ∫ t : ℝ in Ioi 0, negK u t * A t

def absAt (v a : ℕ → ℂ) (A : ℝ → ℂ) (u : ℝ → ℂ) : Prop :=
  Integrable (fun i => negK u (v i) * a i) Measure.count ∧
  IntegrableOn (fun t : ℝ => negK u t * A t) (Ioi 0)

def comparison (A B : ℝ → ℂ) : Prop :=
  ∃ v a d : ℕ → ℂ, (∀ i, strip (v i)) ∧
    Integrable (fun i => major (v i) * ‖a i - d i‖) Measure.count ∧
    AEStronglyMeasurable (fun t => A t - B t) (volume.restrict (Ioi 0)) ∧
    IntegrableOn (fun t : ℝ => major t * ‖A t - B t‖) (Ioi 0) ∧
    ∀ u, test u → absAt v a A u ∧ absAt v d B u ∧ traceAt v a A u = traceAt v d B u

/-- Subtract only absolutely convergent traces at a compact test, then pass
*jointly* to the limit. The density is not evaluated at t = 0. -/
theorem comparison.eq {A B : ℝ → ℂ} (ap : approx test negK) (c : comparison A B) :
    ∀ᵐ t : ℝ, 0 < t → A t = B t := by
  obtain ⟨v,a,d,hv,hd,hm,hi,he⟩ := c
  let p : ℂ := 1/(4*Real.pi)
  have hp : p ≠ 0 := by unfold p; exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have hc : IntegrableOn (fun t : ℝ => major t * ‖p * (A t - B t)‖) (Ioi 0) := by
    simp_rw [norm_mul, mul_left_comm (major _) ‖p‖]
    exact hi.const_mul _
  have h : ∀ᵐ t : ℝ, 0 < t → p * (A t - B t) = 0 := by
    refine of_compact ap (fun _ hu => negK_meas hu) hv (d:=fun i => a i - d i) hd
      (g:=fun t => p * (A t - B t)) (hm.const_mul p) hc ?_
    intro u hu
    obtain ⟨⟨ha,hA⟩,⟨hd',hB⟩,ht⟩ := he u hu
    simp_rw [mul_left_comm (negK u _) p]
    rw [integral_const_mul]
    simp_rw [mul_sub (negK u _)]
    rw [integral_sub ha hd',integral_sub hA hB]
    change (∫ i, negK u (v i) * a i ∂Measure.count) + p * (∫ t : ℝ in Ioi 0, negK u t * A t) =
      (∫ i, negK u (v i) * d i ∂Measure.count) + p * (∫ t : ℝ in Ioi 0, negK u t * B t) at ht
    rw [mul_sub,sub_add_sub_comm,sub_eq_zero]
    exact ht
  filter_upwards [h] with t ht hpos using sub_eq_zero.mp ((mul_eq_zero.mp (ht hpos)).resolve_left hp)

theorem opposite_of_compact {z h m : ℕ} {L : ℝ → Fin m → ℂ} {N : ℕ → ℝ → Fin m → ℂ}
    (ap : approx test negK)
    (paper : ∀ j, comparison (product L (N j)) (infinityCol z h j)) : opposite z h L N :=
  fun j => (paper j).eq ap
end GoldbachBelowTwo.Hydra051.FoldPairs
