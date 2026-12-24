import CuspPatch24
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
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
namespace R25
open R24
open R23
open R22
open R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Lemma15

/-- The cusp Parseval identity gives convergence of the finite column energies. -/
theorem cusp_approx {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) (X : ℍ → ℂ)
    (hx : MemLp X 2 (areaAt q))
    (hs : HasSum (fun i => ↑(‖∫ z, X z * conj (C.form i z) ∂areaAt q‖ ^ 2) : ℕ → ℂ)
      (∫ z, X z * conj (X z) ∂areaAt q)) :
    Tendsto (fun M : ℕ => ∑ i ∈ Finset.range M, ‖Columns23.d C X i‖ ^ 2)
      atTop (𝓝 (Parse23.mass q X)) := by
  -- The column pairing places the basis vector in the other slot.
  have hp (i : ℕ) : ‖∫ z, X z * conj (C.form i z) ∂areaAt q‖ = ‖Columns23.d C X i‖ := by
    rw [← Complex.norm_conj, ← integral_conj]
    simp only [map_mul, Complex.conj_conj, Columns23.d, Reading23.pairing, mul_comm]
  have hm : (∫ z, X z * conj (X z) ∂areaAt q) = (Parse23.mass q X : ℂ) := by
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofRealCLM.integral_comp_comm hx.norm.integrable_sq
  rw [hm] at hs
  simpa only [Function.comp_def, Complex.re_sum, Complex.ofReal_re, hp] using
    (Complex.continuous_re.tendsto _).comp hs.tendsto_sum_nat

/-- Apply the basis's Parseval property to a smooth bounded cuspidal input. -/
theorem cusp_limit {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) (X : ℍ → ℂ)
    (hd : ContDiffOn ℝ ∞ (X ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hinv : Invar q X)
    (hb : ∃ B, ∀ z : ℍ, ‖X z‖ ≤ B)
    (hx : MemLp X 2 (areaAt q))
    (hc : ∀ σ : SL2R, IsScalingMatrix q σ → ∀ (y : ℝ) (hy : 0 < y),
      (∫ x : ℝ in 0..1, X (σ • hpt x y hy)) = 0) :
    Tendsto (fun M : ℕ => ∑ i ∈ Finset.range M, ‖Columns23.d C X i‖ ^ 2)
      atTop (𝓝 (Parse23.mass q X)) :=
  cusp_approx C X hx (C.parseval X hd hinv hb hx hc)

#print axioms cusp_approx
#print axioms cusp_limit

end Lemma15
end R25
end GoldbachBelowTwo.Hydra051.Independent
