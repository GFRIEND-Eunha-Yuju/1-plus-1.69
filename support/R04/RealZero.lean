import RealRows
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
open Projective59 ZeroRow60 RealStrip
open Group60 (Param residues info send repr row equiv)
variable {q : ℕ} {k : ℝ}

namespace RealZero

/-- Integrability at height one comes from the Laplace integrand even at m = 0. -/
lemma unit_integrable (s : HalfPlane) : Integrable (RealRows.kernel 0 1 s.val) := by
  have hs : 1/2 < s.val.re := by linarith [s.property]
  have h : Integrable (Radial60.line 0 1 s.val) := by
    rw [show Radial60.line 0 1 s.val = _ from
      funext (Radial60.laplace 0 (by decide : 0 < (1:ℕ)) hs)]
    exact (Radial60.joint_int 0 (by decide : 0 < (1:ℕ)) hs).integral_prod_left.const_mul _
  rw [show RealRows.kernel 0 1 s.val = Radial60.line 0 1 s.val by
    funext x
    simp only [RealRows.kernel, Radial60.line, Nat.cast_one]]
  exact h

lemma kernel_scale (hk : 0 < k) (s : ℂ) :
    RealRows.kernel 0 k s =
      fun x => ((k:ℂ)^s)⁻¹ * RealRows.kernel 0 1 s (x / k) := by
  funext x
  have e : k / (x^2 + k^2) = (1 / ((x/k)^2 + 1^2)) / k := by
    field_simp
  simp only [RealRows.kernel, Nat.cast_zero, Int.cast_zero, neg_zero, zero_mul]
  rw [e, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) hk.le]
  ring

lemma kernel_integral (hk : 0 < k) (s : HalfPlane) :
    Integrable (RealRows.kernel 0 k s.val) ∧
      (∫ x, RealRows.kernel 0 k s.val x) =
        (∫ x, RealRows.kernel 0 1 s.val x) * (k:ℂ)^(1 - s.val) := by
  rw [kernel_scale hk]
  refine ⟨((unit_integrable s).comp_div hk.ne').const_mul _, ?_⟩
  have h : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  simp_rw [show ∀ x : ℝ, x / k = k⁻¹ * x from fun x => by ring]
  rw [integral_const_mul, Measure.integral_comp_mul_left, inv_inv, abs_of_pos hk,
    Complex.real_smul, Complex.cpow_sub _ _ h, Complex.cpow_one]
  ring

/-- The actual zero-frequency contribution of one parabolic coset. -/
def term (i : IndexB q) (s : HalfPlane) (hk : 0 < k) (c : Cosets (chart_ok i).1) : ℂ :=
  ∫ x in (0:ℝ)..1, real_waveTerm (chart_ok i).1 hk 0 s c x

lemma exchange (i : IndexB q) (s : HalfPlane) (hk : 0 < k) :
    HasSum (term i s hk) (∫ x in (0:ℝ)..1,
      Review205.heightSeries (seed i).val (upperLine k hk x) s) := by
  have he := real_exchange (chart_ok i).1 hk 0 s
  simp only [one_smul, Nat.cast_zero, Int.cast_zero, neg_zero, zero_mul,
    show eAdd 0 = 1 by simp [eAdd], mul_one] at he
  exact he

lemma flat_term (i : IndexB q) (s : HalfPlane) (hk : 0 < k)
    (c : ↥((nonzero i)ᶜ)) :
    term i s hk c.val = term i s zero_lt_one c.val * (k:ℂ)^s.val := by
  have hc : ¬ ∀ γ : GammaAt q, Quotient.mk _ γ = c.val →
      ent ((frame i).mat⁻¹ * γ.1) 1 0 ≠ 0 := c.property
  push Not at hc
  obtain ⟨γ, he, h⟩ := hc
  have hz := triangle (chart_ok i).2 h
  rw [mul_assoc, mul_inv_cancel_left] at hz
  rw [← he]
  simp only [term, real_waveTerm, one_smul, cosetTerm, Quotient.lift_mk,
    RealRows.horizontal_im, hz, zero_mul, zero_add, zero_pow (by decide : 2 ≠ 0),
    add_zero, Nat.cast_zero, Int.cast_zero, neg_zero, show eAdd 0 = 1 by simp [eAdd],
    mul_one, intervalIntegral.integral_const, sub_zero]
  rw [show ∀ d : ℝ, k / d^2 = 1 / d^2 * k from fun d => by ring,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hk.le]

/-- Each residue class contributes the complete real-line integral, with
    the signed integer indexing all translates exactly once. -/
lemma tiles (i : IndexB q) (s : HalfPlane) (hk : 0 < k)
    (C : ℕ) (D : ↥(residues i C)) :
    (∑' j : ℤ, term i s hk ((equiv i ⟨C,D,j⟩).val)) =
      Group60.geomScale i s.val * (∫ x, RealRows.kernel 0 1 s.val x) *
        (Group60.expPart i 0 C D.val / (C:ℂ)^(2*s.val)) * (k:ℂ)^(1-s.val) := by
  let c := fun j : ℤ ↦ (send i ⟨C,D,j⟩).val
  have ht := Tile60.hasSum_tiles (kernel_integral hk s).1 ((D.val:ℝ)/((C*i.1.val:ℕ):ℝ))
  rw [(kernel_integral hk s).2] at ht
  have he := (RealRows.row_tiles i c (info i D).1 (D := D.val)
    (fun j ↦ ⟨Group60.repr i ⟨C,D,j⟩, rfl, row i C D j⟩) hk 0 s ht).tsum_eq
  refine he.trans ?_
  unfold Group60.geomScale Group60.expPart
  ring

/-- The coefficient of k^s is the sum at height one over the flat rows. -/
def A (i : IndexB q) (s : HalfPlane) : ℂ :=
  ∑' c : ↥((nonzero i)ᶜ), term i s zero_lt_one c.val

/-- The second coefficient is a height-independent integral times the
    arithmetic series of admissible residues at frequency zero. -/
def B (i : IndexB q) (s : HalfPlane) : ℂ :=
  Group60.geomScale i s.val * (∫ x, RealRows.kernel 0 1 s.val x) *
    ∑' C, OrbitRead59.contribution i 0 s.val C

lemma residues_sum (i : IndexB q) (s : HalfPlane) (C : ℕ) :
    (∑' D : ↥(residues i C), Group60.expPart i 0 C D.val / (C:ℂ)^(2*s.val)) =
      OrbitRead59.contribution i 0 s.val C := by
  rw [tsum_fintype]
  refine (Finset.sum_finset_coe (fun d => Group60.expPart i 0 C d / (C:ℂ)^(2*s.val))
    (residues i C)).trans ?_
  by_cases hc : 0 < C
  · rw [← Finset.sum_div, residues, Finset.sum_filter]
    simp only [OrbitRead59.contribution, ite_eq_left hc, Group60.expPart]
  · rw [show C = 0 by omega]
    simp [residues, OrbitRead59.contribution]

lemma unfolded (i : IndexB q) (s : HalfPlane) (hk : 0 < k) :
    (∑' c : ↥(nonzero i), term i s hk c.val) = B i s * (k:ℂ)^(1-s.val) := by
  have h := (equiv i).hasSum_iff.mpr (((exchange i s hk).summable.subtype (fun c => c ∈ nonzero i)).hasSum)
  refine h.tsum_eq.symm.trans ?_
  rw [h.summable.tsum_sigma, B, ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr (fun C => ?_)
  rw [(h.summable.sigma_factor C).tsum_prod, ← residues_sum, ← tsum_mul_left, ← tsum_mul_right]
  exact tsum_congr (tiles i s hk C)

/-- The constant Fourier projection of the original convergent series at
    every positive real height. Neither coefficient depends on the height. -/
theorem projection (i : IndexB q) (s : HalfPlane) (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, Review205.heightSeries (seed i).val (upperLine k hk x) s) =
      A i s * (k:ℂ)^s.val + B i s * (k:ℂ)^(1-s.val) := by
  have h := exchange i s hk
  rw [← h.tsum_eq, ← (h.summable.subtype (fun c => c ∈ nonzero i)).tsum_add_tsum_compl (s := nonzero i)
    (h.summable.subtype (fun c => c ∈ (nonzero i)ᶜ)), unfolded, add_comm, A, ← tsum_mul_right]
  exact congrArg (· + B i s * (k:ℂ)^(1-s.val)) (tsum_congr (flat_term i s hk))

theorem projection_E [NeZero q] (i : IndexB q) {s : ℂ} (hs : 1 < s.re) (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, Regular60.E i (upperLine k hk x) s) =
      A i ⟨s,hs⟩ * (k:ℂ)^s + B i ⟨s,hs⟩ * (k:ℂ)^(1-s) := by
  refine Eq.trans ?_ (projection i ⟨s,hs⟩ hk)
  have he (z : ℍ) : Regular60.E i z s = Review205.heightSeries (seed i).val z ⟨s,hs⟩ :=
    (Regular60.numerator i).choose_spec.2.2 z ⟨s,hs⟩
  simp_rw [he]

#print axioms kernel_integral
#print axioms flat_term
#print axioms unfolded
#print axioms projection
#print axioms projection_E
end RealZero
end GoldbachBelowTwo.Hydra051.Independent
