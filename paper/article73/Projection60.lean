import ClassMap60
import RawPick60
import RowWave60
import Tile60
import Quotient60
/-! Exact positive Fourier modes of the actual height sum, in the half-plane
of absolute convergence. The oriented raw rows parametrize actual cosets once. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw
namespace GoldbachBelowTwo.Hydra051.Group60
open Axis53 Projective59 OrbitRead59 ZeroRow60
variable {q : ℕ} (i : IndexB q)

theorem surjective : Function.Surjective (send i) := by
  intro c
  obtain ⟨γ,C,D,j,he,_,hD,_,hc,hd⟩ := RawPick60.pick i c
  exact cover i he hD hc hd

def equiv : Param i ≃ ↥(nonzero i) := Equiv.ofBijective (send i) ⟨injective i, surjective i⟩

theorem projection (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : 0 < k) (s : HalfPlane) :
    (∫ x in (0:ℝ)..1, Review205.heightSeries (seed i).val ((1:SL2R) • horizontal k x) s *
      eAdd (-((m:ℤ):ℝ)*x)) = coefficient i m s.1 * W m k s.1 := by
  have h := (equiv i).hasSum_iff.mpr (nonzero_sum i hm hk s)
  refine group i m k s.1 h ?_
  intro C D
  let c := fun j : ℤ ↦ (send i ⟨C,D,j⟩).val
  exact (RowWave60.row_tiles i c (info i D).1 (D := D.val)
    (fun j ↦ ⟨repr i ⟨C,D,j⟩, rfl, row i C D j⟩) hk m s
    (Tile60.line_hasSum_W hm hk (s := s.1) (by linarith [s.2])
      ((D.val:ℝ)/((C*i.1.val:ℕ):ℝ)))).tsum_eq

#print axioms surjective
#print axioms projection
end GoldbachBelowTwo.Hydra051.Group60
