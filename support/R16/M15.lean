import Disjoint15
import Article15
import Journal14
import Printed13
import I14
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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace M15

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open R11.Sampling H10 Moves R10.Kuz

/-- Closure and the unit rule suffice for white tests with at most one nonzero sample. -/
theorem single {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (P : (ℝ → ℂ) → Prop)
    (add : ∀ {f g}, FoldPairs.test f → FoldPairs.test g → P f → P g → P (f + g))
    (scale : ∀ (a : ℂ) {f}, FoldPairs.test f → P f → P (a • f))
    (bump : ∃ (c : ι) (g : ℝ → ℂ), FoldPairs.test g ∧ White g ∧
      ∀ d, g (x d) = if d = c then 1 else 0)
    (unit : ∀ c f, FoldPairs.test f → White f →
      (∀ d, f (x d) = if d = c then 1 else 0) → P f)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) (r : White f)
    (one : {d | f (x d) ≠ 0}.Subsingleton) : P f := by
  by_cases z : ∀ d, f (x d) = 0
  · obtain ⟨c, g, tg, rg, eg⟩ := bump
    have t := B14.test_add hf tg
    have wr : White (f + g) := by
      intro y
      simp only [Pi.add_apply, Complex.add_re, Complex.add_im, (r y).2, (rg y).2,
        add_zero, and_true]
      exact add_nonneg (r y).1 (rg y).1
    have e : ∀ d, (f + g) (x d) = if d = c then 1 else 0 := by
      intro d
      rw [Pi.add_apply, z d, zero_add, eg d]
    have v := add t (const_test (-1) tg) (unit c _ t wr e)
      (scale (-1) tg (unit c g tg rg eg))
    simpa using v
  push Not at z
  obtain ⟨c, hc⟩ := z
  let a := f (x c)
  have ha : a ≠ 0 := hc
  have re : a = ((f (x c)).re : ℂ) := Complex.ext rfl (r (x c)).2
  have wr : White (a⁻¹ • f) := by
    intro y
    rw [re]
    simpa [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_inv, (r y).2] using
      mul_nonneg (inv_nonneg.mpr (r (x c)).1) (r y).1
  have e : ∀ d, (a⁻¹ • f) (x d) = if d = c then 1 else 0 := by
    intro d
    change a⁻¹ * f (x d) = _
    by_cases k : d = c
    · subst d
      exact (inv_mul_cancel₀ ha).trans (by simp)
    · have nd : f (x d) = 0 := by
        by_contra t
        exact k (one t hc)
      simp [nd, k]
  have t := const_test a⁻¹ hf
  simpa only [smul_smul, mul_inv_cancel₀ ha, one_smul] using scale a t (unit c _ t wr e)

#print axioms single

end M15
end R16
end GoldbachBelowTwo.Hydra051.Independent
