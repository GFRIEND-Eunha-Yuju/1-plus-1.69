import TruncateR27
import Z27U14
import Z27U06
import Z27U05
import Z27U07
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
namespace SectionR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 CutoffR27 ChartR27 TruncateR27
attribute [local instance] Atlas.sf AtlasR27.sf
variable (a : Atlas q ι)
def Horizontal (F : ℍ → ℂ) :=
  (∀ᵐ r ∂a.ν, MemLp (strip a F r) 2 CollarR26.dx) ∧
  ∃ g : Base ι → ℝ, Integrable g a.ν ∧ ∀ᵐ r ∂a.ν,
    (∫ x, ‖TruncateR27.rem a F r x‖^2 ∂CollarR26.dx) ≤ g r

theorem mem_core (F : ℍ → ℂ) (h : Continuous F) (N : ℕ) :
    MemLp (cut a N F) 2 ((areaAt q).restrict (AtlasR27.D a N)) := by
  obtain ⟨K,hK,hk⟩ := a.compact N
  have hu := Lemma14.finite_core q (D := AtlasR27.D a N) hK hk F h.measurable h.continuousOn
  apply hu.ae_eq
  filter_upwards [ae_restrict_mem (core_ms a N)] with w hw
  exact (inner_eq a N F hw).symm

theorem rem_meas (F : ℍ → ℂ) (h : Measurable F) :
    Measurable (Function.uncurry (TruncateR27.rem a F)) := by
  have hm : Measurable (avg a F) :=
    (h.comp a.mz).stronglyMeasurable.integral_prod_right'.measurable
  exact (h.comp a.mz).sub (hm.comp measurable_fst)

theorem mem_out (F : ℍ → ℂ) (h : Continuous F) (hu : Horizontal a F) (N : ℕ) :
    MemLp (cut a N F) 2 ((areaAt q).restrict (AtlasR27.D a N)ᶜ) := by
  obtain ⟨hi,g,hg,hg'⟩ := hu
  have hv : MemLp (Function.uncurry (TruncateR27.rem a F)) 2 ((μ a N).prod CollarR26.dx) := by
    refine (Lemma07.cylindrical_norm (μ a N) _ (rem_meas a F h.measurable)
      g hg.restrict ?_).1
    filter_upwards [ae_restrict_of_ae hi, ae_restrict_of_ae hg'] with r hr he
    exact ⟨hr.sub (memLp_const (avg a F r)),he⟩
  have he : ∀ᵐ p ∂(μ a N).prod CollarR26.dx, cut a N F (a.z p) = TruncateR27.rem a F p.1 p.2 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2 (model a N F)
    exact measurableSet_eq_fun ((CutoffR27.meas a N h.measurable).comp a.mz)
      (rem_meas a F h.measurable)
  rw [chart_map]
  exact (Lemma06.transfer _ _ a.mz _ (CutoffR27.meas a N h.measurable) _ he hv).1

theorem mem (F : ℍ → ℂ) (h : Continuous F) (hu : Horizontal a F) (N : ℕ) :
    MemLp (cut a N F) 2 (areaAt q) :=
  (Lemma05.l2_union _ (core_ms a N) (mem_core a F h N) (mem_out a F h hu N)).1
#print axioms mem_core
#print axioms rem_meas
#print axioms mem_out
#print axioms mem
end SectionR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
