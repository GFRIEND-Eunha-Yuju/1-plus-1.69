import ZeroRow60
import Radial60
/-! Group the (absolutely convergent) positive Fourier projection by the
    signed, reduced residue data of the integral frame. The integer variable
    records every translate; there is no extra factor of two. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section
open scoped Classical UpperHalfPlane Matrix
open MeasureTheory Review208 Review189 Review200.PrintedRaw Finset
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
namespace GoldbachBelowTwo.Hydra051.Group60
open Projective59 OrbitRead59 Axis53 ZeroRow60
variable {q : ℕ} (i : IndexB q)

def residues (C : ℕ) : Finset ℕ := (range (C*i.1.val)).filter (admits i C)
abbrev Param := (C : ℕ) × (↥(residues i C) × ℤ)

def geomScale (s : ℂ) := (((((height i.1:ℝ)*(i.1.val:ℝ)^2)⁻¹ : ℝ):ℂ))^s

def expPart (m C D : ℕ) := eAdd (-(m:ℝ)*D/(↑(C*i.1.val):ℝ))

def radial (m k : ℕ) (s : ℂ) :=
  (Real.pi:ℂ)^s / Complex.Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * W m k s

def weight (m k : ℕ) (s : ℂ) (C D : ℕ) :=
  geomScale i s * radial m k s * (expPart i m C D / (C:ℂ)^(2*s))

lemma info {C : ℕ} (D : ↥(residues i C)) : 0 < C ∧ D.val < C*i.1.val ∧ admits i C D.val := by
  obtain ⟨h,a⟩ := mem_filter.mp D.property
  have l := mem_range.mp h
  exact ⟨Nat.pos_of_mul_pos_right (Nat.zero_le D.val |>.trans_lt l),l,a⟩

lemma sum_res (m k : ℕ) (s : ℂ) (C : ℕ) :
    (∑' D : ↥(residues i C), weight i m k s C D.val) =
        geomScale i s * radial m k s * contribution i m s C := by
  rw [tsum_fintype]
  refine (Finset.sum_finset_coe (weight i m k s C) (residues i C)).trans ?_
  by_cases hc : 0 < C
  · unfold weight
    rw [← Finset.mul_sum, ← Finset.sum_div, residues, Finset.sum_filter]
    simp only [contribution, if_pos hc, expPart]
  · rw [show C = 0 by omega]
    simp [residues, contribution]

lemma all_res (m k : ℕ) (s : ℂ) :
    (∑' C, ∑' D : ↥(residues i C), weight i m k s C D.val) = coefficient i m s * W m k s := by
  simp_rw [sum_res,tsum_mul_left]
  unfold geomScale radial coefficient
  ring

/-- Regroup a genuine summable family. No absolute convergence assumption on
    the arithmetic RHS and no cancellation of Gamma, Bessel or L factors. -/
theorem group (m k : ℕ) (s : ℂ) {f : Param i → ℂ} {v : ℂ} (h : HasSum f v)
    (tiles : ∀ C (D : ↥(residues i C)), (∑' j : ℤ, f ⟨C,D,j⟩) = weight i m k s C D.val) :
    v = coefficient i m s * W m k s := by
  rw [← h.tsum_eq,h.summable.tsum_sigma,← all_res]
  refine tsum_congr (fun C => ?_)
  rw [(h.summable.sigma_factor C).tsum_prod]
  exact tsum_congr (tiles C)

/-- Uniqueness of the ordinary remainder and signed translation integer. -/
theorem unique {a b M : ℕ} {j l : ℤ} (ha : a < M) (hb : b < M)
    (he : (a:ℝ)+(M:ℝ)*j = (b:ℝ)+(M:ℝ)*l) : a=b ∧ j=l := by
  have e : (a:ℤ)+(M:ℤ)*j = (b:ℤ)+(M:ℤ)*l := by exact_mod_cast he
  have t := congrArg (· % (M:ℤ)) e
  simp only [Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (show (a:ℤ)<M by exact_mod_cast ha),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (show (b:ℤ)<M by exact_mod_cast hb)] at t
  have ab : a = b := by exact_mod_cast t
  subst b
  exact ⟨rfl, mul_left_cancel₀ (by exact_mod_cast (Nat.zero_le a |>.trans_lt ha).ne' : (M:ℤ) ≠ 0) (add_left_cancel e)⟩

#print axioms group
#print axioms unique
end GoldbachBelowTwo.Hydra051.Group60
