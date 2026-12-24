import FrontR26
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
namespace CollarR26
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
def dx : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
structure Collar (ι : Type) [Fintype ι] (μ : Measure ℍ) (D : Set ℍ) where
  meas : MeasurableSet D
  y : Measure (Fin (Fintype.card ι) × ℝ)
  sf : SFinite y
  chart : (Fin (Fintype.card ι) × ℝ) × ℝ → ℍ
  good : AEMeasurable chart (y.prod dx)
  outside : μ.restrict Dᶜ = Measure.map chart (y.prod dx)

variable {μ : Measure ℍ} {D : Set ℍ}
attribute [local instance] Collar.sf
theorem finite_x : IsFiniteMeasure dx := by unfold dx; infer_instance
attribute [local instance] finite_x
def zero_mean (a : Collar ι μ D) (V : ℍ → ℂ) :=
  ∀ᵐ r ∂a.y, (∫ x, V (a.chart (r,x)) ∂dx) = 0
def constant_tail (a : Collar ι μ D) (F : ℍ → ℂ) :=
  ∀ᵐ r ∂a.y, ∃ w : ℂ, ∀ᵐ x ∂dx, F (a.chart (r,x)) = w

theorem orth (a : Collar ι μ D) {F V : ℍ → ℂ}
    (hf : MemLp F 2 μ) (hv : MemLp V 2 μ)
    (hi : ∀ᵐ z ∂μ, z ∈ D → F z = 0) (hc : constant_tail a F) (hz : zero_mean a V) :
    (∫ z, F z * conj (V z) ∂μ) = 0 := by
  let W (z : ℍ) := F z * conj (V z)
  have hw : Integrable W μ := hf.integrable_mul hv.star
  have hD : (∫ z in D, W z ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem a.meas, ae_restrict_of_ae hi] with z h h'
    simp [W,h' h]
  have ho : Integrable W (Measure.map a.chart (a.y.prod dx)) := by
    rw [← a.outside]
    exact hw.restrict
  have ht := (integrable_map_measure ho.aestronglyMeasurable a.good).mp ho
  change (∫ z, W z ∂μ) = 0
  rw [← integral_add_compl a.meas hw,hD,zero_add,a.outside,integral_map a.good ho.aestronglyMeasurable]
  change (∫ p, (W ∘ a.chart) p ∂a.y.prod dx) = 0
  rw [integral_prod _ ht]
  apply integral_eq_zero_of_ae
  filter_upwards [hc,hz] with r hr he
  obtain ⟨w,hw'⟩ := hr
  have eq : (∫ x, w * conj (V (a.chart (r,x))) ∂dx) = 0 := by
    rw [integral_const_mul,integral_conj,he,map_zero,mul_zero]
  refine Eq.trans (integral_congr_ae ?_) eq
  filter_upwards [hw'] with x h
  simp [W,h]
#print axioms finite_x
#print axioms orth
end CollarR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
