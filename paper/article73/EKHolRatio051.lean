import EKHolJoint051
/-! Recover the majorant from one nonvanishing test. No estimate of the growth
of the two holomorphic spectral tables is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4400000
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Audit236 Z216.Fold.Print.T17 Z216.Fold.Print
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

theorem ratio_summable (a w : Weights false → ℂ) {c C : ℝ} (hc : 0 < c)
    (hw : ∀ k : Weights false, c * (1/4:ℝ)^(k.val-1) / ((k.val-1).factorial:ℝ) ≤ ‖w k‖)
    (ha : ∀ k, ‖a k * w k‖ ≤ C) (A : ℝ) :
    Summable (fun k => ‖a k‖ * ((1/8:ℝ)^(k.val-1) * (A / ((k.val-1).factorial:ℝ)))) := by
  have hi : Function.Injective (fun k : Weights false => k.val-1) := by
    intro k r e
    have hk := k.property.2.1
    have hr := r.property.2.1
    apply Subtype.ext
    change k.val - 1 = r.val - 1 at e
    omega
  have maj : Summable (fun k : Weights false => C * (‖A‖/c) * (1/2:ℝ)^(k.val-1)) :=
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp_injective
      hi).mul_left _
  refine Summable.of_norm_bounded maj fun k => ?_
  let m := k.val-1
  have ha' := ha k
  rw [norm_mul] at ha'
  have le : ‖a k‖ * (c * (1/4:ℝ)^m / (m.factorial:ℝ)) ≤ C :=
    (mul_le_mul_of_nonneg_left (hw k) (norm_nonneg (a k))).trans ha'
  rw [norm_mul, norm_norm, norm_mul, Real.norm_of_nonneg (by positivity), norm_div,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ = (‖a k‖ * (c * (1/4:ℝ)^m / (m.factorial:ℝ))) * (‖A‖/c) * (1/2:ℝ)^m := by
      change ‖a k‖ * ((1/8:ℝ)^m * (‖A‖ / (m.factorial:ℝ))) = _
      rw [show (1/8:ℝ) = 1/4 * (1/2) by norm_num, mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (by positivity))
      (by positivity)

variable {T F : Maa} {H K : HolData} {z h l : ℕ} {m : ℕ}
    {L R : ℝ → Fin m → ℂ} {N : ℕ → ℝ → Fin m → ℂ}

/-- The ordered partial sums suffice. No appeal to convergence of a rearrangement. -/
theorem jointII_tends (hz : 0 < z) (hh : 0 < h) (hl : 0 < l)
    (cmp : Windows T F h (fun j => product L (N j)) (infinityCol z h))
    (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) (base : (table F K).BasisAt z)
    (dt : (table T H).Discrete)
    (rows : ∀ᵐ t : ℝ, 0 < t → ContIIAt z t (R t) (col z 1 l t) (fun j => N j t)
      (fun j => col z 1 (Review101.idx true (j+1)) t))
    (f : ℝ → ℂ) (ht : Tendsto (jointII T H dt (product L R) h l f) atTop (𝓝 (geomII z h l f)))
    (hf : Tendsto (jointII F K base.discrete (sameII z h l) h l f) atTop (𝓝 (geomII z h l f))) :
    Tendsto (fun j => ∑ k ∈ below false j,
      (massII H h l k - massII K h l k) * holo f k.val) atTop (𝓝 0) := by
  have hc := cmp.contII_infinity hz rows
  have lim := ht.sub hf
  rw [sub_self] at lim
  apply lim.congr'
  filter_upwards with j
  simp only [jointII, discII_cap hz cmp hh hl et ef ct base dt,
    contII_cap hc, sub_mul, Finset.sum_sub_distrib]
  ring

#print axioms ratio_summable
#print axioms jointII_tends
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
