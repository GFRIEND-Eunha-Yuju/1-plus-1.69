import RealRows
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
namespace GoldbachBelowTwo.Hydra051.RealMode
open Projective59 OrbitRead59 Axis53 ZeroRow60 RealStrip
open Group60 (Param residues geomScale expPart info send repr row equiv)
variable {q : ℕ} (i : IndexB q)

def radial (m : ℕ) (w : ℂ) (s : ℂ) :=
  (Real.pi:ℂ)^s / Complex.Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * w

def weight (m : ℕ) (w : ℂ) (s : ℂ) (C D : ℕ) :=
  geomScale i s * radial m w s * (expPart i m C D / (C:ℂ)^(2*s))

lemma sum_res (m : ℕ) (w : ℂ) (s : ℂ) (C : ℕ) :
    (∑' D : ↥(residues i C), weight i m w s C D.val) =
        geomScale i s * radial m w s * contribution i m s C := by
  rw [tsum_fintype]
  refine (Finset.sum_finset_coe (weight i m w s C) (residues i C)).trans ?_
  by_cases hc : 0 < C
  · unfold weight
    rw [← Finset.mul_sum, ← Finset.sum_div, residues, Finset.sum_filter]
    simp only [contribution, if_pos hc, expPart]
  · rw [show C = 0 by omega]
    simp [residues, contribution]

lemma all_res (m : ℕ) (w : ℂ) (s : ℂ) :
    (∑' C, ∑' D : ↥(residues i C), weight i m w s C D.val) = coefficient i m s * w := by
  simp_rw [sum_res,tsum_mul_left]
  unfold geomScale radial coefficient
  ring

/-- Regroup a genuine summable family. No absolute convergence assumption on
    the arithmetic RHS and no cancellation of Gamma, Bessel or L factors. -/
theorem group (m : ℕ) (w : ℂ) (s : ℂ) {f : Param i → ℂ} {v : ℂ} (h : HasSum f v)
    (tiles : ∀ C (D : ↥(residues i C)), (∑' j : ℤ, f ⟨C,D,j⟩) = weight i m w s C D.val) :
    v = coefficient i m s * w := by
  rw [← h.tsum_eq,h.summable.tsum_sigma,← all_res]
  refine tsum_congr (fun C => ?_)
  rw [(h.summable.sigma_factor C).tsum_prod]
  exact tsum_congr (tiles C)


theorem projection (m : ℕ) (hm : 0 < m) {k : ℝ} (hk : 0 < k) (s : HalfPlane) {w : ℂ}
    (hW : MeasureTheory.Integrable (RealRows.kernel m k s.val) ∧
      (∫ x, RealRows.kernel m k s.val x) = radial m w s.val) :
    (∫ x in (0:ℝ)..1, Review205.heightSeries (seed i).val ((1:SL2R) • upperLine k hk x) s *
      eAdd (-((m:ℤ):ℝ)*x)) = coefficient i m s.1 * w := by
  have h := (equiv i).hasSum_iff.mpr (real_nonzero_sum i hm hk s)
  refine group i m w s.1 h ?_
  intro C D
  let c := fun j : ℤ ↦ (send i ⟨C,D,j⟩).val
  have ht := Tile60.hasSum_tiles hW.1 ((D.val:ℝ)/((C*i.1.val:ℕ):ℝ))
  rw [hW.2] at ht
  exact (RealRows.row_tiles i c (info i D).1 (D := D.val)
    (fun j ↦ ⟨repr i ⟨C,D,j⟩, rfl, row i C D j⟩) hk m s ht).tsum_eq

#print axioms projection
end GoldbachBelowTwo.Hydra051.RealMode
