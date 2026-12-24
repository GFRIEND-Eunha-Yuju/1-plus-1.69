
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
namespace AtlasR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
abbrev Base (ι : Type) [Fintype ι] := Fin (Fintype.card ι) × ℝ
/-- A single exterior chart using log y/(2π) in the second coordinate. -/
structure Atlas (q : ℕ) (ι : Type) [Fintype ι] where
  r : ℍ → Base ι
  mr : Measurable r
  z : Base ι × ℝ → ℍ
  mz : Measurable z
  ν : Measure (Base ι)
  sf : SFinite ν
  inverse : ∀ᵐ p ∂ν.prod dx, r (z p) = p.1
  map : (areaAt q).restrict {w | 0 < (r w).2} = Measure.map z (ν.prod dx)
  compact : ∀ n : ℕ, ∃ K : Set ℍ, IsCompact K ∧
    ∀ᵐ w ∂areaAt q, (r w).2 ≤ (n:ℝ) → w ∈ K

attribute [local instance] Atlas.sf
variable (a : Atlas q ι)
def upper (N : ℕ) : Set (Base ι) := {r | (N:ℝ) < r.2}
def D (N : ℕ) : Set ℍ := {w | (a.r w).2 ≤ (N:ℝ)}
def μ (N : ℕ) := a.ν.restrict (upper (ι:=ι) N)

theorem upper_ms (N : ℕ) : MeasurableSet (upper (ι:=ι) N) :=
  measurableSet_lt measurable_const measurable_snd

theorem core_ms (N : ℕ) : MeasurableSet (D a N) :=
  measurableSet_le a.mr.snd measurable_const

theorem tail (N : ℕ) : (D a N)ᶜ = a.r ⁻¹' upper N := by
  ext z
  simp [D,upper]

theorem sf (N : ℕ) : SFinite (μ a N) := by unfold μ; infer_instance
#print axioms upper_ms
#print axioms core_ms
#print axioms tail
#print axioms sf
end AtlasR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
