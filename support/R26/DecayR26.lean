import FourierR26
import Z26U02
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
namespace DecayR26
open FourierR26
variable {S : Set ℝ} {K : ℝ × ℝ → ℂ}

theorem oscillate {μ : Measure (ℝ × ℝ)} (h : Integrable K μ) (N : ℕ) (a c : ℝ) :
    Integrable (fun p => FourierR26.theta N a c p * K p) μ := by
  refine h.mono ((theta_cont N a c).aestronglyMeasurable.mul h.1) ?_
  filter_upwards with p
  simp only [norm_mul,FourierR26.unit,one_mul,le_refl]

theorem first (hs : MeasurableSet S) (a : ℝ) (ha : a ≠ 0) (F : ℝ → ℂ) :
    Tendsto (fun N : ℕ => ∫ t in S, FourierR26.osc ((N:ℝ)*a) t * F t) atTop (𝓝 0) := by
  apply (Lemma02.phase_decay (S.indicator F) a ha).congr'
  refine Eventually.of_forall fun N => ?_
  dsimp only
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ S
  · simp only [indicator_of_mem h,FourierR26.osc,mul_assoc]
  · simp only [indicator_of_notMem h,mul_zero]

theorem slice (hs : MeasurableSet S) (a c : ℝ) (ha : a ≠ 0) (s : ℝ) :
    Tendsto (fun N : ℕ => ∫ t in S, FourierR26.theta N a c (t,s) * K (t,s)) atTop (𝓝 0) := by
  have h := first hs a ha (fun t => K (t,s))
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [FourierR26.theta]
  simp_rw [show ∀ t, FourierR26.osc ((N:ℝ)*a) t * FourierR26.osc ((N:ℝ)*c) s * K (t,s) =
    FourierR26.osc ((N:ℝ)*c) s * (FourierR26.osc ((N:ℝ)*a) t * K (t,s)) by intro t;ring]
  rw [integral_const_mul,norm_mul,FourierR26.osc_norm,one_mul]

theorem decay (hs : MeasurableSet S) (a c : ℝ) (ha : a ≠ 0)
    (h : Integrable K ((volume.restrict S).prod (volume.restrict S))) :
    Tendsto (fun N : ℕ => ∫ p, FourierR26.theta N a c p * K p ∂(volume.restrict S).prod (volume.restrict S))
      atTop (𝓝 0) := by
  simp_rw [fun N => integral_prod_symm _ (oscillate h N a c)]
  have hd := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict S)
    (F := fun N s => ∫ t in S, FourierR26.theta N a c (t,s) * K (t,s))
    (f := fun _ => (0:ℂ)) (fun s => ∫ t in S, ‖K (t,s)‖)
    (fun N => (oscillate h N a c).integral_prod_right.1) h.norm.integral_prod_right
    (fun N => Eventually.of_forall fun s => by
      apply (norm_integral_le_integral_norm _).trans
      simp only [norm_mul,FourierR26.unit,one_mul,le_refl])
    (Eventually.of_forall fun s => slice hs a c ha s)
  simpa only [integral_zero] using hd
#print axioms oscillate
#print axioms first
#print axioms slice
#print axioms decay
end DecayR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
