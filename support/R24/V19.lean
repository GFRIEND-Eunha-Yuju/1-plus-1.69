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
namespace R24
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

namespace Unit19

variable {q : ℕ} [NeZero q]

/-- A single measurable exceptional set suffices for every spatial point. -/
theorem joint_of_sections (f : ℍ → ℝ → ℂ) (ν : Measure ℍ)
    (hm : ∀ z, Measurable (f z))
    (hc : ∀ᵐ t : ℝ, Continuous fun z => f z t) :
    AEStronglyMeasurable (fun p : ℝ × ℍ => f p.2 p.1) ((volume : Measure ℝ).prod ν) := by
  obtain ⟨s, hsub, hs, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let g : ℍ → ℝ → ℂ := fun z t => if t ∈ s then 0 else f z t
  have hgc (t : ℝ) : Continuous fun z => g z t := by
    by_cases ht : t ∈ s
    · simp only [g, ite_eq_left ht]
      exact continuous_const
    · have h : Continuous fun z => f z t := by
        by_contra hn
        exact ht (hsub hn)
      simpa only [g, ite_eq_right ht] using h
  have hgm (z : ℍ) : Measurable (g z) :=
    Measurable.ite hs measurable_const (hm z)
  have hg : Measurable (fun p : ℝ × ℍ => g p.2 p.1) :=
    (measurable_uncurry_of_continuous_of_measurable (u := g) hgc hgm).comp measurable_swap
  have hgood : ∀ᵐ t : ℝ, t ∉ s := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  refine hg.stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood] with p hp
  exact ite_eq_right hp

/-- Joint measurability of the Eisenstein series along the spectral line. -/
theorem joint (A : R18.ClassicalTrace.Frame q true) (j : A.J.ι) :
    AEStronglyMeasurable (fun p : ℝ × ℍ => A.J.E j p.2 (spectral p.1))
      ((volume : Measure ℝ).prod (areaAt q)) := by
  refine joint_of_sections (fun z t => A.J.E j z (spectral t)) (areaAt q) ?_
    ((R23.Part06.eis_reg A j).mono fun _ ht => ht.1)
  intro z
  have hE : Meromorphic (A.J.E j z) := fun s => (A.J.cont j z).1 s (mem_univ s)
  have hs : Continuous spectral := by
    unfold spectral
    fun_prop
  exact hE.measurable.comp hs.measurable

#print axioms joint_of_sections
#print axioms joint

end Unit19
end R24
end GoldbachBelowTwo.Hydra051.Independent
