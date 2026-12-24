import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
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
namespace R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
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
namespace Lemma02
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open Metric in
/-- Compact bounds on the nonzero locus of the weight suffice for an entire pairing. -/
theorem entire {q : ℕ} [NeZero q] (f : ℍ → ℂ → ℂ) (hf : Continuous (Function.uncurry f))
    (hd : ∀ z, Differentiable ℂ (f z)) (G : ℍ → ℂ) (hg : Integrable G (areaAt q))
    (hb : ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ, ∀ z, G z ≠ 0 → ∀ s ∈ K, ‖f z s‖ ≤ C) :
    Differentiable ℂ (fun s ↦ ∫ z, f z s * conj (G z) ∂areaAt q) := by
  intro s
  obtain ⟨C, hC⟩ := hb _ (isCompact_closedBall s 2)
  have hweight (z : ℍ) (a : ℂ) (ha : G z ≠ 0 → ‖a‖ ≤ C) :
      ‖a * conj (G z)‖ ≤ C * ‖G z‖ := by
    rw [norm_mul, Complex.norm_conj]
    by_cases hz : G z = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right (ha hz) (norm_nonneg _)
  have hG : AEStronglyMeasurable (fun z ↦ conj (G z)) (areaAt q) :=
    Complex.continuous_conj.comp_aestronglyMeasurable hg.1
  have hm (t : ℂ) : AEStronglyMeasurable (fun z ↦ f z t * conj (G z)) (areaAt q) := by
    have hc : Continuous (fun z ↦ f z t) := hf.comp (Continuous.prodMk_left t)
    exact hc.aestronglyMeasurable.mul hG
  have hdm : AEStronglyMeasurable (fun z ↦ deriv (f z) s) (areaAt q) :=
    ((measurable_deriv_with_param hf).comp
      (Continuous.prodMk_left s).measurable).aestronglyMeasurable
  have hi : Integrable (fun z ↦ C * ‖G z‖) (areaAt q) := hg.norm.const_mul C
  have hfs : Integrable (fun z ↦ f z s * conj (G z)) (areaAt q) :=
    hi.mono' (hm s) (Eventually.of_forall fun z ↦
      hweight z _ fun hz ↦ hC z hz s (mem_closedBall_self (by norm_num)))
  have hbound : ∀ᵐ z ∂areaAt q, ∀ t ∈ ball s 1,
      ‖deriv (f z) t * conj (G z)‖ ≤ C * ‖G z‖ := by
    refine Eventually.of_forall fun z t ht ↦ hweight z _ fun hz ↦ ?_
    have hsphere : ∀ w ∈ sphere t 1, ‖f z w‖ ≤ C := by
      intro w hw
      apply hC z hz w
      rw [mem_ball] at ht
      rw [mem_sphere] at hw
      rw [mem_closedBall]
      linarith [dist_triangle w t s]
    simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (c := t) one_pos (hd z).diffContOnCl hsphere
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := areaAt q) (F := fun t z ↦ f z t * conj (G z))
    (F' := fun t z ↦ deriv (f z) t * conj (G z)) (bound := fun z ↦ C * ‖G z‖)
    (ball_mem_nhds s one_pos) (Eventually.of_forall hm) hfs (hdm.mul hG) hbound hi
    (Eventually.of_forall fun z t _ ↦ (hd z t).hasDerivAt.mul_const (conj (G z)))).2.differentiableAt

#print axioms entire

end Lemma02
end R41
end GoldbachBelowTwo.Hydra051.Independent
