import BMSource39
import BMDirect39
import BMRemove39
/-! The off-centre scalar inequality is imposed on the actual coefficients of
continued coset sums. No independent critical-line realization, canonical
coefficient bound, matching of tables, or condition at t=0 is required. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 100000
noncomputable section
open scoped UpperHalfPlane Classical
open MeasureTheory GoldbachBelowTwo.V7Port.Spectral Review208 Review200.PrintedRaw
open GoldbachBelowTwo.Audit209.Budget (SmallDiagonals)
namespace GoldbachBelowTwo.Hydra051.Bridge39

variable (BM : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
    ∀ q : ℕ, 0 < q → ∀ n : ℕ, 0 < n →
    ∃ (ι : Type) (_ : Fintype ι) (J : ι ≃ Review205.Seeds q) (u : ι → ℝ → ℂ),
      Column J 1 n u ∧ ∀ᵐ t : ℝ, t ≠ 0 →
        (∑ i, (n:ℝ) / Real.cosh (Real.pi*t) * ‖u i t‖^2) ≤
          C * ((q:ℝ)*(n:ℝ)^2*(1+|t|))^e * Nat.gcd n (Scalar208.root q) / Scalar208.root q)
include BM

theorem bm_at : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
    ∀ q : ℕ, 0 < q → ∀ n : ℕ, 0 < n → BMAt C e q n := by
  intro e he
  obtain ⟨C,hC,H⟩ := BM e he
  refine ⟨C,hC,fun q hq n hn => ?_⟩
  obtain ⟨ι,inst,J,u,hcol,hb⟩ := H q hq n hn
  exact ⟨ι,inst,J,u,hcol,(bm_iff_ae_nonzero_pos hq).mpr hb⟩

theorem off_cont : ∀ q : ℕ, 0 < q → ∀ S : Review205.Seeds q, ∀ p : ℍ,
    ∃ g, ExtendsHalf (Review205.heightSeries S.val p) g := by
  obtain ⟨_,_,H⟩ := bm_at BM 1 one_pos
  exact cont_of_bm H

theorem off_diag : SmallDiagonals := diag_of_bm (bm_at BM)

#print axioms bm_at
#print axioms off_cont
#print axioms off_diag
end GoldbachBelowTwo.Hydra051.Bridge39
