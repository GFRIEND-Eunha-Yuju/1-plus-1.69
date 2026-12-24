import GreenFrontR26
import FrontR25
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
namespace R27
open R26
open R25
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

namespace Lemma07

theorem cylindrical_norm {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (f : α → ℝ → ℂ) (hf : Measurable (Function.uncurry f))
    (g : α → ℝ) (hg : Integrable g μ)
    (h : ∀ᵐ a ∂μ, MemLp (f a) 2 R26.CollarR26.dx ∧
      (∫ x, ‖f a x‖^2 ∂R26.CollarR26.dx) ≤ g a) :
    MemLp (Function.uncurry f) 2 (μ.prod R26.CollarR26.dx) ∧
      (∫ p, ‖f p.1 p.2‖^2 ∂μ.prod R26.CollarR26.dx) ≤ ∫ a, g a ∂μ := by
  let _ : IsFiniteMeasure R26.CollarR26.dx := R26.CollarR26.finite_x
  let q : α × ℝ → ℝ := fun p => ‖f p.1 p.2‖ ^ 2
  have hq : AEStronglyMeasurable q (μ.prod R26.CollarR26.dx) :=
    (hf.norm.pow_const (2 : ℕ)).aestronglyMeasurable
  have hpos (p : α × ℝ) : 0 ≤ q p := sq_nonneg _
  have hle : ∀ᵐ a ∂μ, (∫ x, q (a, x) ∂R26.CollarR26.dx) ≤ g a :=
    h.mono fun _ ha => ha.2
  have houter : Integrable (fun a => ∫ x, q (a, x) ∂R26.CollarR26.dx) μ :=
    hg.mono_nonneg hq.integral_prod_right'
      (Eventually.of_forall fun a => integral_nonneg fun x => hpos (a, x)) hle
  have hprod : Integrable q (μ.prod R26.CollarR26.dx) := by
    refine (integrable_prod_iff hq).2 ⟨?_, ?_⟩
    · exact h.mono fun _ ha => ha.1.norm.integrable_sq
    · have hn (p : α × ℝ) : ‖q p‖ = q p := Real.norm_of_nonneg (hpos p)
      simp only [hn]
      exact houter
  refine ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 hprod, ?_⟩
  change (∫ p, q p ∂μ.prod R26.CollarR26.dx) ≤ _
  rw [integral_prod q hprod]
  exact integral_mono_ae houter hg hle

#print axioms cylindrical_norm

end Lemma07
end R27
end GoldbachBelowTwo.Hydra051.Independent
