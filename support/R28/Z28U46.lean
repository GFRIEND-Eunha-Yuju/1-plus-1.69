import DeriveR28
import C3Green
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
namespace R28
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
namespace Lemma46
open PlaneR28
open R18.ClassicalTrace

/-- Move the two real directional derivatives off a compact test function
and express the resulting Euclidean integral using hyperbolic area. -/
theorem weak_planar (X Y χ : ℂ → ℂ) (hx : ContDiffOn ℝ ∞ X D18.U)
    (hy : ContDiffOn ℝ ∞ Y D18.U) (ht : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ D18.U) :
    (∫ z : ℂ, (X z * PlaneR28.dir 1 χ z + Y z * PlaneR28.dir Complex.I χ z)) =
      -(∫ w : ℍ, (w.im : ℂ)^2 *
        ((PlaneR28.dir 1 X w + PlaneR28.dir Complex.I Y w) * χ w)) := by
  obtain ⟨hlx, hrx, ex⟩ := R6.C3.first_ibp (F := X)
    (fun z hz ↦ (hx.contDiffAt (D18.openU.mem_nhds (hs hz))).of_le (by simp)) ht hc 1
  obtain ⟨hly, hry, ey⟩ := R6.C3.first_ibp (F := Y)
    (fun z hz ↦ (hy.contDiffAt (D18.openU.mem_nhds (hs hz))).of_le (by simp)) ht hc Complex.I
  have hi : Integrable (fun z : ℂ ↦ (fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I) * χ z) := by
    simp only [add_mul]
    exact hrx.add hry
  obtain ⟨_, area⟩ := R6.C3.area_cancel hi (fun z hz ↦ by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs z) hz), mul_zero])
  unfold PlaneR28.dir
  rw [area, integral_add hlx hly, ex, ey]
  simp only [add_mul, integral_add hrx hry, neg_add]

#print axioms weak_planar

end Lemma46
end R28
end GoldbachBelowTwo.Hydra051.Independent
