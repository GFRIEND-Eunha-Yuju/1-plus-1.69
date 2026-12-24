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
namespace R35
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

theorem mono {f g : ℝ → ℝ} {T : ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (d : ∀ x, T ≤ x → ∃ r, HasDerivAt g r x ∧ 0 ≤ r) : MonotoneOn g (Ici T) := by
  -- Only the derivative of g is needed for this step.
  clear h
  have hg : DifferentiableOn ℝ g (Ici T) := by
    intro x hx
    obtain ⟨_, hr, _⟩ := d x hx
    exact hr.differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici T) hg.continuousOn (hg.mono interior_subset)
  intro x hx
  obtain ⟨r, hr, hr0⟩ := d x (interior_subset hx)
  rw [hr.deriv]
  exact hr0

theorem right {f g : ℝ → ℝ} {T u v : ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hg : MonotoneOn g (Ici T)) (htu : T ≤ u) (huv : u ≤ v) (hu : 0 ≤ g u) : f u ≤ f v := by
  have hf : MonotoneOn f (Icc u v) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc u v)
      (fun x _ ↦ (h x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (h x).hasDerivWithinAt) ?_
    intro x hx
    have hx' : x ∈ Icc u v := interior_subset hx
    exact hu.trans (hg htu (htu.trans hx'.1) hx'.1)
  exact hf (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv

theorem left {f g : ℝ → ℝ} {T u v : ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hg : MonotoneOn g (Ici T)) (htu : T ≤ u) (huv : u ≤ v) (hv : g v ≤ 0) : f v ≤ f u := by
  have hf : AntitoneOn f (Icc u v) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc u v)
      (fun x _ ↦ (h x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (h x).hasDerivWithinAt) ?_
    intro x hx
    have hx' : x ∈ Icc u v := interior_subset hx
    exact (hg (htu.trans hx'.1) (htu.trans huv) hx'.2).trans hv
  exact hf (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv

#print axioms mono
#print axioms right
#print axioms left

end Lemma02
end R35
end GoldbachBelowTwo.Hydra051.Independent
