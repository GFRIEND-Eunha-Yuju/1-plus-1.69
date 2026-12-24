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
namespace R38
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
namespace Lemma20
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A real pairing bounded below by the mass of Y controls the squared distance.
It attains the mass of X exactly when the two functions agree almost everywhere. -/
theorem distance_zero {q : ℕ} [NeZero q] (X Y : ℍ → ℂ)
    (hx : MemLp X 2 (areaAt q)) (hy : MemLp Y 2 (areaAt q)) {s : ℝ}
    (e : (∫ z, Y z * conj (X z) ∂areaAt q) = (s : ℂ))
    (u : Parse23.mass q Y ≤ s) (l : s ≤ Parse23.mass q X) :
    (∫ z, ‖Y z - X z‖^2 ∂areaAt q) ≤ Parse23.mass q X - s ∧
      (s = Parse23.mass q X ↔ Y =ᵐ[areaAt q] X) := by
  have hd : (∫ z, ‖Y z - X z‖^2 ∂areaAt q) ≤ Parse23.mass q X - s := by
    rw [R25.Lemma01.diff_energy hx hy, e, Complex.ofReal_re]
    unfold Parse23.mass at u ⊢
    linarith only [u]
  refine ⟨hd, ?_, ?_⟩
  · intro hs
    have hz : (∫ z, ‖Y z - X z‖^2 ∂areaAt q) = 0 :=
      le_antisymm (hd.trans (sub_nonpos.mpr hs.ge)) (integral_nonneg fun z ↦ sq_nonneg _)
    have hi : Integrable (fun z ↦ ‖Y z - X z‖^2) (areaAt q) := (hy.sub hx).norm.integrable_sq
    have ha := (integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg _) hi).mp hz
    filter_upwards [ha] with z h
    change ‖Y z - X z‖^2 = 0 at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  · intro ha
    have hm : Parse23.mass q X = Parse23.mass q Y := by
      unfold Parse23.mass
      refine integral_congr_ae ?_
      filter_upwards [ha] with z h
      simp only [h]
    exact le_antisymm l (hm.le.trans u)

#print axioms distance_zero

end Lemma20
end R38
end GoldbachBelowTwo.Hydra051.Independent
