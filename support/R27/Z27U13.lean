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

namespace Lemma13

theorem smooth (q : ℕ) [NeZero q] (C : Spatial.CuspBasis q) (i : ℕ) :
    R25.CuspR25.Smooth q (C.form i) := by
  simpa using R25.CuspR25.conjugate (R25.CuspR25.basis_conj C i)

theorem mean (q : ℕ) [NeZero q] (C : Spatial.CuspBasis q) (i : ℕ)
    (σ : SL2R) (hs : IsScalingMatrix q σ) (y : ℝ) (hy : 0 < y) :
    (∫ x, C.form i (σ • hpt x y hy) ∂R26.CollarR26.dx) = 0 := by
  have h := (smooth q C i).mean σ hs y hy
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  exact h

theorem row (q : ℕ) [NeZero q] (C : Spatial.CuspBasis q) (i : ℕ)
    (σ : SL2R) (hs : IsScalingMatrix q σ) (y : ℝ) (hy : 0 < y) :
    MemLp (fun x ↦ C.form i (σ • hpt x y hy)) 2 R26.CollarR26.dx := by
  -- The bound holds for every matrix, independently of the scaling condition.
  clear hs
  let : IsFiniteMeasure R26.CollarR26.dx := R26.CollarR26.finite_x
  have h := smooth q C i
  obtain ⟨B, hB⟩ := h.bdd
  have hc : Continuous (C.form i) := C14.continuous_of_smooth h.smooth
  have hl : Continuous (fun x : ℝ ↦ hpt x y hy) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    simp only [Function.comp_def, hpt]
    fun_prop
  have hr : Continuous (fun x : ℝ ↦ C.form i (σ • hpt x y hy)) :=
    hc.comp (hl.const_smul σ)
  exact MemLp.of_bound hr.aestronglyMeasurable B (ae_of_all _ fun x ↦ hB _)

#print axioms smooth
#print axioms mean
#print axioms row

end Lemma13
end R27
end GoldbachBelowTwo.Hydra051.Independent
