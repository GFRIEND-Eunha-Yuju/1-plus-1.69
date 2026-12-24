import PublishedR40
import PublishedR39
import PublishedR38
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
namespace R41
open R40
open R39
open R38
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
namespace Lemma07
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The fixed Eisenstein pairing is defined almost everywhere and is locally square integrable. -/
theorem dual {q : ℕ} [NeZero q] (A : Frame q true) (hj : A.J = FixedR33.incident q)
    {G : ℍ → ℂ} (hm : Measurable G) (hg : MemLp G 2 (areaAt q))
    (hk : Small24.CompactMod q G) (j : A.J.ι) :
    (∀ᵐ t : ℝ, Integrable (fun z => A.J.E j z (spectral t) * conj (G z)) (areaAt q)) ∧
    ∀ {S}, SpectrumR25.segment S →
      MemLp (fun t => Columns23.e A.J G t j) 2 (volume.restrict S) := by
  have hE : ∀ i : A.J.ι, Continuous (fun p : ℍ × ℝ => A.J.E i p.1 (spectral p.2)) := by
    rw [hj]
    exact (FixedR33.properties q).2
  have hr : Spectral24.Regular A.J := fun i =>
    ⟨fun t z => A.J.E i z (spectral t), (hE i).comp (continuous_snd.prodMk continuous_fst),
      Eventually.of_forall fun _ _ => rfl⟩
  have hprod : Measurable (fun p : ℝ × ℍ => A.J.E j p.2 (spectral p.1) * conj (G p.2)) :=
    ((hE j).measurable.comp measurable_swap).mul
      (Complex.continuous_conj.measurable.comp (hm.comp measurable_snd))
  have he : Measurable (fun t => Columns23.e A.J G t j) :=
    (hprod.stronglyMeasurable.integral_prod_right' (ν := areaAt q)).measurable
  let : IsFiniteMeasure (areaAt q) := R6.area_finite (NeZero.pos q)
  have hG : Integrable G (areaAt q) := hg.integrable (by norm_num)
  have hband (N : ℕ) : ∃ B : ℝ, ∀ᵐ t ∂Packet24.band N,
      Integrable (fun z => A.J.E j z (spectral t) * conj (G z)) (areaAt q) ∧
      ‖Columns23.e A.J G t j‖ ≤ B := by
    obtain ⟨C, _, hC⟩ := Spectral24.bounded_of_reg A hk hr j N
    refine ⟨∫ z, C * ‖G z‖ ∂areaAt q, ?_⟩
    filter_upwards [hC] with t ht
    have hdom : ∀ᵐ z ∂areaAt q, ‖A.J.E j z (spectral t) * conj (G z)‖ ≤ C * ‖G z‖ := by
      refine Eventually.of_forall fun z => ?_
      by_cases hz : G z = 0
      · simp [hz]
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (ht z hz) (norm_nonneg _)
    have hsec : Measurable (fun z => A.J.E j z (spectral t) * conj (G z)) :=
      hprod.comp (measurable_const.prodMk measurable_id)
    exact ⟨(hG.norm.const_mul C).mono' hsec.aestronglyMeasurable hdom,
      norm_integral_le_of_norm_le (hG.norm.const_mul C) hdom⟩
  constructor
  · have hall : ∀ᵐ t : ℝ, ∀ N : ℕ, t ∈ Icc (-(N : ℝ)) N →
        Integrable (fun z => A.J.E j z (spectral t) * conj (G z)) (areaAt q) := by
      refine ae_all_iff.mpr fun N => (ae_restrict_iff' measurableSet_Icc).mp ?_
      exact (hband N).choose_spec.mono fun _ h => h.1
    filter_upwards [hall] with t ht
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    exact ht N (abs_le.mp hN.le)
  · intro S hs
    obtain ⟨N, hN⟩ := hs.2
    have hle : volume.restrict S ≤ Packet24.band N := Measure.restrict_mono hN le_rfl
    let : IsFiniteMeasure (Packet24.band N) := by unfold Packet24.band; infer_instance
    let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_of_le _ hle
    obtain ⟨B, hB⟩ := hband N
    exact MemLp.of_bound he.aestronglyMeasurable B (ae_mono hle (hB.mono fun _ h => h.2))

#print axioms dual

end Lemma07
end R41
end GoldbachBelowTwo.Hydra051.Independent
