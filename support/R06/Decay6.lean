import Height6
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
namespace R6

variable {x : ℝ} {r : ℤ → ℂ} {F : ℍ → ℂ}

/-- Vertical decay, uniform in the horizontal variable. Only symmetric
pointwise convergence of the two-sided expansion is required. -/
theorem cusp_estimate (hx : 0 < x) (h : Sym150 x r F) :
    ∃ B Y : ℝ, ∀ w : ℍ, Y ≤ w.im → ‖F w‖ ≤ B / Real.sqrt w.im := by
  obtain ⟨l,D,Y,hl,hD,_hY,hw⟩ := high_spec hx
  refine ⟨D * ∑' m : ℤ, ‖mode150 x r l m‖,Y,?_⟩
  intro w hy
  have hi : 0 < w.im := w.im_pos
  have hb := (h.abs hx hl).norm.mul_left (D / Real.sqrt w.im)
  have eq (m : ℤ) : ‖mode150 x r w.im m * eAdd ((m:ℝ)*w.re)‖ ≤
      D / Real.sqrt w.im * ‖mode150 x r l m‖ := by
    rw [norm_mul,e_unit,mul_one]
    by_cases hm : m = 0
    · simp [mode150,hm]
    simp only [mode150,ite_eq_right hm,norm_mul]
    exact (mul_le_mul_of_nonneg_left (hw w.im hy m.natAbs (Int.natAbs_pos.mpr hm))
      (norm_nonneg (r m))).trans_eq (by ring)
  rw [← (h.sum hx w).tsum_eq]
  refine (norm_tsum_le_tsum_norm (h.sum hx w).summable.norm).trans
    (((h.sum hx w).summable.norm.tsum_le_tsum eq hb).trans_eq ?_)
  rw [tsum_mul_left]
  ring

theorem cusp_decay (hx : 0 < x) (h : Sym150 x r F) :
    Tendsto F UpperHalfPlane.atImInfty (𝓝 0) := by
  obtain ⟨B,Y,hy⟩ := cusp_estimate hx h
  have hi : Tendsto UpperHalfPlane.im UpperHalfPlane.atImInfty atTop :=
    tendsto_comap
  have lim : Tendsto (fun z : ℍ => B / Real.sqrt z.im) UpperHalfPlane.atImInfty (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hi)
  apply squeeze_zero_norm' _ lim
  filter_upwards [hi.eventually (eventually_ge_atTop Y)] with z hz using hy z hz

theorem fourier_decay {t : ℂ} (hx : 0 < x) (ht : 1/4 + t^2 = (x:ℂ)) (h : B9.Fourier t r F) :
    Tendsto F UpperHalfPlane.atImInfty (𝓝 0) :=
  cusp_decay hx (B9.sym_of_fourier ht h)

#print axioms fourier_decay
end R6
end GoldbachBelowTwo.Hydra051.Independent
