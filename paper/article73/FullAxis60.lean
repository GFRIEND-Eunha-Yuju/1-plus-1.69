import MixedBlock60
import Height60
import PrintedRoot051
import RaysRoot051
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Review208
namespace FullAxis60
variable {q h n : ℕ} {b : Bool} {f G : ℝ → ℂ}

/-- Fold just the full mixed scalar. We do not assume row-by-row convergence,
    nor any integrability of the unweighted spectral density. -/
theorem foldTotal
    (hi : Integrable (fun t => G t * Scalar208.kernel b f t))
    (he : ∀ᵐ t : ℝ, 0 < t → G t + G (-t) = FoldPairs.density q b h n t) :
    IntegrableOn (fun t => FoldPairs.density q b h n t * Scalar208.kernel b f t)
      (Set.Ioi (0:ℝ)) ∧
    (1/(4*Real.pi):ℂ) * (∫ t, G t * Scalar208.kernel b f t) =
      FoldPairs.halfValue (FoldPairs.density q b h n) b f := by
  let H := fun t => G t * Scalar208.kernel b f t
  have hH : Integrable H := hi
  have eq : (fun t => H t + H (-t)) =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun t => FoldPairs.density q b h n t * Scalar208.kernel b f t) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [he] with t ht hpos
    simp only [H,Scalar208.kernel_even,← add_mul,ht hpos]
  constructor
  · exact (hH.add hH.comp_neg).integrableOn.congr eq
  · unfold FoldPairs.halfValue
    exact congrArg (fun x : ℂ => (1/(4*Real.pi):ℂ) * x)
      ((FoldPairs.foldOne hH).trans (integral_congr_ae eq))

/-- A single integer truncation for the three terms of the trace. In particular
    the Maaß caps are spectral caps, not an initial segment of an enumeration. -/
theorem sameWindow {F : Maa} {K : HolData} (base : (table F K).BasisAt q)
    (hm : Summable (mBook (table F K) q b h n f (realLine false f 0)))
    (hh : b = false → Summable (fun k : Weights b =>
      ∑ i, hBook (table F K) q h n f k.val i))
    (hi : Integrable (fun t => G t * Scalar208.kernel b f t))
    (he : ∀ᵐ t : ℝ, 0 < t → G t + G (-t) = FoldPairs.density q b h n t)
    (trace : ((∑' i, mBook (table F K) q b h n f (realLine false f 0) i) +
      (if b then 0 else ∑' k : Weights b, ∑ i, hBook (table F K) q h n f k.val i)) +
      (1/(4*Real.pi):ℂ) * (∫ t, G t * Scalar208.kernel b f t) = geom q b h n f) :
    Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) q b h n f (realLine false f 0) i) +
      (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) q h n f k.val i)) +
      (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
        FoldPairs.density q b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom q b h n f)) := by
  obtain ⟨hit,hval⟩ := foldTotal hi he
  have tM := hm.hasSum.comp (mc17_nat_top base.discrete)
  have tH : Tendsto (fun j : ℕ => if b then (0:ℂ) else
      ∑ k ∈ below b j, ∑ i, hBook (table F K) q h n f k.val i) atTop
      (𝓝 (if b then (0:ℂ) else ∑' k : Weights b, ∑ i, hBook (table F K) q h n f k.val i)) := by
    cases b
    · exact (hh rfl).hasSum.comp (below_top false)
    · exact tendsto_const_nhds
  rw [← trace,hval]
  exact (tM.add tH).add (FoldPairs.window_limit hit)

#print axioms sameWindow
end FullAxis60
end GoldbachBelowTwo.Hydra051
