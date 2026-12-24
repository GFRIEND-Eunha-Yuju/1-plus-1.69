import FourierR26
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
namespace R26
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
namespace FubiniR26
open FourierR26
variable {μ : Measure ℝ} [SFinite μ] {f g : ℝ → ℂ}

omit [SFinite μ] in
theorem basic (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun p : ℝ × ℝ => f p.1 * conj (g p.2)) (μ.prod μ) :=
  hf.mul_prod (show Integrable (fun t => conj (g t)) μ from
    (Complex.conjLIE.integrable_comp_iff (φ := g) (μ := μ)).2 hg)

theorem tri (N : ℕ) (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (Function.uncurry (fun (p : ℝ × ℝ) (x : ℝ) =>
      (f p.1 * conj (g p.2)) * FourierR26.osc x (p.1-p.2)))
      ((μ.prod μ).prod (volume.restrict (Icc (-(N:ℝ)) N))) := by
  have h := (basic hf hg).comp_fst (volume.restrict (Icc (-(N:ℝ)) N))
  have hc : Continuous (fun y : (ℝ × ℝ) × ℝ => FourierR26.osc y.2 (y.1.1-y.1.2)) := by
    unfold FourierR26.osc
    fun_prop
  refine h.mono (h.1.mul hc.aestronglyMeasurable) ?_
  filter_upwards with y
  simp only [Function.uncurry,norm_mul,FourierR26.osc_norm,mul_one,le_refl]

theorem pair_main (N : ℕ) (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun p : ℝ × ℝ => f p.1 * conj (g p.2) * FourierR26.dirichletK N p) (μ.prod μ) ∧
    (∫ p : ℝ × ℝ, f p.1 * conj (g p.2) * FourierR26.dirichletK N p ∂μ.prod μ) =
      (2*(Real.pi:ℂ)) * ∫ x in Icc (-(N:ℝ)) N, FourierR26.spectrum μ f x * conj (FourierR26.spectrum μ g x) := by
  have ht := tri N hf hg
  have eq : (fun p : ℝ × ℝ => f p.1 * conj (g p.2) * FourierR26.dirichletK N p) =
      (fun p : ℝ × ℝ => (2*(Real.pi:ℂ)) * ∫ x in Icc (-(N:ℝ)) N,
        (f p.1 * conj (g p.2)) * FourierR26.osc x (p.1-p.2)) := by
    funext p
    rw [integral_const_mul,FourierR26.dirichletK,mul_left_comm]
  rw [eq]
  refine ⟨ht.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap ht]
  simp_rw [FourierR26.cross]
#print axioms basic
#print axioms tri
#print axioms pair_main
end FubiniR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
