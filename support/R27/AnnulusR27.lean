import TruncateR27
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
namespace AnnulusR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 ChartR27 TruncateR27 CutoffR27
attribute [local instance] Atlas.sf AtlasR27.sf
variable (a : Atlas q ι)
def band (M N : ℕ) : Set (Base ι) := {r | (M:ℝ) < r.2 ∧ r.2 ≤ N}
theorem band_ms (M N : ℕ) : MeasurableSet (band (ι:=ι) M N) :=
  (upper_ms M).inter (measurableSet_le measurable_snd measurable_const)
def slice (M N : ℕ) := a.ν.restrict (band M N)
theorem sf_slice (M N : ℕ) : SFinite (slice a M N) := by unfold slice; infer_instance
theorem shell_map (M N : ℕ) :
    (areaAt q).restrict (AtlasR27.D a N \ AtlasR27.D a M) =
      Measure.map a.z ((slice a M N).prod CollarR26.dx) := by
  have e : AtlasR27.D a N \ AtlasR27.D a M = a.r ⁻¹' band M N := by
    ext w
    simp [AtlasR27.D, band, and_comm]
  have h : (a.r ⁻¹' band M N) ⊆ {w | 0 < (a.r w).2} := fun z hz =>
    lt_of_le_of_lt (Nat.cast_nonneg M : (0:ℝ) ≤ M) hz.1
  rw [e,← Measure.restrict_restrict_of_subset h,a.map]
  exact Lemma01.pull_tail a.ν CollarR26.dx a.z a.mz a.r a.mr a.inverse (band_ms M N)

theorem ae_model (M N : ℕ) (F : ℍ → ℂ) :
    ∀ᵐ r ∂slice a M N, ∀ᵐ x ∂CollarR26.dx, cut a M F (a.z (r,x)) = TruncateR27.rem a F r x := by
  have sub : band (ι:=ι) M N ⊆ upper M := fun _ hr => hr.1
  exact (TruncateR27.model a M F).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))

theorem integrate (M N : ℕ) {F : ℍ → ℂ}
    (hF : IntegrableOn F (AtlasR27.D a N \ AtlasR27.D a M) (areaAt q)) :
    (∫ z in AtlasR27.D a N \ AtlasR27.D a M, F z ∂areaAt q) =
    ∫ r, (∫ x, F (a.z (r,x)) ∂CollarR26.dx) ∂slice a M N := by
  let := sf_slice a M N
  unfold IntegrableOn at hF
  rw [shell_map] at hF ⊢
  have hi := (integrable_map_measure hF.aestronglyMeasurable a.mz.aemeasurable).mp hF
  rw [integral_map a.mz.aemeasurable hF.aestronglyMeasurable]
  exact integral_prod _ hi
#print axioms band_ms
#print axioms shell_map
#print axioms ae_model
#print axioms integrate
end AnnulusR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
