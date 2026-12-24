import AtlasR27
import Z27U01
import Z27U02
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
namespace ChartR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27
attribute [local instance] Atlas.sf AtlasR27.sf
variable (a : Atlas q ι)
theorem chart_map (N : ℕ) :
    (areaAt q).restrict (AtlasR27.D a N)ᶜ = Measure.map a.z ((μ a N).prod CollarR26.dx) := by
  have h : (AtlasR27.D a N)ᶜ ⊆ {w | 0 < (a.r w).2} := fun z hz =>
    lt_of_le_of_lt (Nat.cast_nonneg N : (0:ℝ) ≤ N) (lt_of_not_ge (show ¬ (a.r z).2 ≤ N from hz))
  rw [← Measure.restrict_restrict_of_subset h,a.map,tail]
  exact Lemma01.pull_tail a.ν CollarR26.dx a.z a.mz a.r a.mr a.inverse (upper_ms N)

def collar (N : ℕ) : Collar ι (areaAt q) (AtlasR27.D a N) where
  meas := core_ms a N
  y := μ a N
  sf := AtlasR27.sf a N
  chart := a.z
  good := a.mz.aemeasurable
  outside := chart_map a N

theorem cover : AECover (areaAt q) atTop (AtlasR27.D a) :=
  Lemma02.cutoff_cover _ (fun w => (a.r w).2) a.mr.snd
theorem mono : Monotone (AtlasR27.D a) := Lemma02.cutoff_monotone (fun w => (a.r w).2)

theorem coords (N : ℕ) :
    ∀ᵐ r ∂μ a N, (N:ℝ) < r.2 ∧ ∀ᵐ x ∂CollarR26.dx, a.r (a.z (r,x)) = r := by
  filter_upwards [ae_restrict_mem (upper_ms N),
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod a.inverse)] with r hr he
  exact ⟨hr,he⟩

#print axioms chart_map
#print axioms collar
#print axioms cover
#print axioms mono
#print axioms coords
end ChartR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
