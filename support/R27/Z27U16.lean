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
namespace Lemma16

/-- Joint measurability with the two explicit section hypotheses. -/
theorem joint_meas (q : ℕ) [NeZero q] (J : Incident q) (j : J.ι)
    (h : ∀ t : ℝ, Measurable (fun z : ℍ => J.E j z (spectral t)))
    (ht : ∀ z : ℍ, Continuous (fun t : ℝ => J.E j z (spectral t))) :
    Measurable (fun p : ℝ × ℍ => J.E j p.2 (spectral p.1)) :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : ℝ) (z : ℍ) => J.E j z (spectral t)) ht h

private theorem spatial_ae (q : ℕ) [NeZero q] (J : Incident q) (j : J.ι) :
    ∀ᵐ t : ℝ, Continuous (fun z : ℍ => J.E j z (spectral t)) := by
  filter_upwards [J.coeff j] with t ht
  have hc := (R8.E13.contDiffOn_of_fourier ht.2.1).continuousOn.comp_continuous
    UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using hc

/-- Spectral continuity alone suffices. The good spatial sections are dense in ℝ. -/
theorem joint_meas_of_ht (q : ℕ) [NeZero q] (J : Incident q) (j : J.ι)
    (ht : ∀ z : ℍ, Continuous (fun t : ℝ => J.E j z (spectral t))) :
    Measurable (fun p : ℝ × ℍ => J.E j p.2 (spectral p.1)) := by
  refine joint_meas q J j ?_ ht
  intro t
  have hd := Measure.dense_of_ae (spatial_ae q J j)
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp (hd t)
  refine measurable_of_tendsto_metrizable
    (f := fun n (z : ℍ) => J.E j z (spectral (u n))) ?_ ?_
  · intro n
    have hc : Continuous (fun z : ℍ => J.E j z (spectral (u n))) := hu n
    exact hc.measurable
  · exact tendsto_pi_nhds.mpr fun z => ((ht z).tendsto t).comp hut

/-- Without additional assumptions a jointly measurable version agrees with every
spatial value outside a single null set of spectral parameters. -/
theorem joint_meas_version (q : ℕ) [NeZero q] (J : Incident q) (j : J.ι) :
    ∃ g : ℝ × ℍ → ℂ, Measurable g ∧
      ∀ᵐ t : ℝ, ∀ z : ℍ, g (t, z) = J.E j z (spectral t) := by
  obtain ⟨s, hsub, hs, hnull⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (spatial_ae q J j))
  let g : ℍ → ℝ → ℂ := fun z t => if t ∈ s then 0 else J.E j z (spectral t)
  have hgc (t : ℝ) : Continuous (fun z => g z t) := by
    by_cases ht : t ∈ s
    · simp only [g, ite_eq_left ht]
      exact continuous_const
    · have hc : Continuous (fun z : ℍ => J.E j z (spectral t)) := by
        by_contra hn
        exact ht (hsub hn)
      simpa only [g, ite_eq_right ht] using hc
  have hgm (z : ℍ) : Measurable (g z) := by
    have hE : Meromorphic (J.E j z) := fun w => (J.cont j z).1 w (mem_univ w)
    have hc : Continuous spectral := by unfold spectral; fun_prop
    exact Measurable.ite hs measurable_const (hE.measurable.comp hc.measurable)
  refine ⟨fun p => g p.2 p.1,
    (measurable_uncurry_of_continuous_of_measurable (u := g) hgc hgm).comp measurable_swap, ?_⟩
  have hgood : ∀ᵐ t : ℝ, t ∉ s := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hgood] with t ht
  exact fun z => ite_eq_right ht

#print axioms joint_meas
#print axioms joint_meas_of_ht
#print axioms joint_meas_version

end Lemma16
end R27
end GoldbachBelowTwo.Hydra051.Independent
