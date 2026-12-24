import Wave9
import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest


namespace F10

open scoped NNReal

/-- Initial value and first derivative determine a solution on the entire positive ray. -/
theorem uniq {p v w : ℝ → ℂ} (hp : ContinuousOn p (Ioi 0))
    (hv : ODE p v) (hw : ODE p w) {y : ℝ} (hy : 0 < y)
    (h₀ : v y = w y) (h₁ : deriv v y = deriv w y) : EqOn v w (Ioi 0) := by
  intro x hx
  -- Both times lie strictly inside a compact interval avoiding the singular endpoint.
  obtain ⟨a, ha, hmin⟩ := exists_between (lt_min (show 0 < x from hx) hy)
  obtain ⟨b, hmax⟩ := exists_gt (max x y)
  have hx' : x ∈ Ioo a b :=
    ⟨hmin.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hmax⟩
  have hy' : y ∈ Ioo a b :=
    ⟨hmin.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hmax⟩
  have hsub : Icc a b ⊆ Ioi 0 := fun _ ht ↦ ha.trans_le ht.1
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hp.mono hsub).nnNorm
  let field : ℝ → ℂ × ℂ → ℂ × ℂ := fun t z ↦ (z.2, p t * z.1)
  let state : (ℝ → ℂ) → ℝ → ℂ × ℂ := fun u t ↦ (u t, deriv u t)
  have hLip : ∀ t ∈ Ioo a b, LipschitzOnWith (max 1 M) (field t) univ := by
    intro t ht
    have htM : ‖p t‖₊ ≤ M := hM ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    have hm : LipschitzWith M (fun z : ℂ ↦ p t * z) :=
      (lipschitzWith_smul (β := ℂ) (p t)).weaken htM
    have hpr : LipschitzWith 1 (Prod.fst : ℂ × ℂ → ℂ) := LipschitzWith.prod_fst
    apply LipschitzWith.lipschitzOnWith
    simpa only [mul_one, Function.comp_def, field] using
      LipschitzWith.prod_snd.prodMk (hm.comp hpr)
  have hsol (u : ℝ → ℂ) (hu : ODE p u) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (state u) (field t (state u t)) t ∧ state u t ∈ (univ : Set (ℂ × ℂ)) := by
    obtain ⟨h, h'⟩ := hu t (ha.trans ht.1)
    exact ⟨h.prodMk h', mem_univ _⟩
  have hinit : state v y = state w y := Prod.ext h₀ h₁
  have heq := ODE_solution_unique_of_mem_Ioo (s := fun _ ↦ univ) (v := field)
    hLip hy' (hsol v hv) (hsol w hw) hinit
  exact congrArg Prod.fst (heq hx')

end F10

#check @F10.uniq
#print axioms F10.uniq

end R9
end GoldbachBelowTwo.Hydra051.Independent
