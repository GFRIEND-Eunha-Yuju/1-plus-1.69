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
namespace Lemma01
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem joint {q : ℕ} [NeZero q] (A : Frame q true) (hj : A.J = FixedR33.incident q)
    {G : ℍ → ℂ} (hm : Measurable G) (hg : MemLp G 2 (areaAt q))
    (hk : Small24.CompactMod q G)
    (b : ℝ → A.J.ι → ℂ) {S : Set ℝ} (hs : SpectrumR25.segment S)
    (hb : SpectrumR25.Sq S b) : PairR25.joint A G b S := by
  obtain ⟨N, hN⟩ := hs.2
  have hle : volume.restrict S ≤ Packet24.band N := Measure.restrict_mono hN le_rfl
  have : IsFiniteMeasure (Packet24.band N) := by unfold Packet24.band; infer_instance
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_of_le _ hle
  have he : ∀ j : A.J.ι, Continuous (fun p : ℝ × ℍ ↦ A.J.E j p.2 (spectral p.1)) := by
    rw [hj]
    intro j
    exact ((FixedR33.properties q).2 j).comp (continuous_snd.prodMk continuous_fst)
  have hr : Spectral24.Regular A.J :=
    fun j ↦ ⟨fun t z ↦ A.J.E j z (spectral t), he j, Eventually.of_forall fun _ _ ↦ rfl⟩
  let : IsFiniteMeasure (areaAt q) := R6.area_finite (NeZero.pos q)
  have hG : Integrable G (areaAt q) := hg.integrable (by norm_num)
  simp only [PairR25.joint, SpectrumR25.mode, Finset.sum_mul, mul_assoc]
  refine integrable_finsetSum Finset.univ
    (f := fun j (p : ℝ × ℍ) ↦ b p.1 j * (A.J.E j p.2 (spectral p.1) * conj (G p.2)))
    (fun j _ ↦ ?_)
  obtain ⟨C, _, hC⟩ := Spectral24.bounded_of_reg A hk hr j N
  have hi := (hb j).integrable (by norm_num)
  have hm' : AEStronglyMeasurable
      (fun p : ℝ × ℍ ↦ A.J.E j p.2 (spectral p.1) * conj (G p.2))
      ((volume.restrict S).prod (areaAt q)) :=
    ((he j).measurable.mul
      (Complex.continuous_conj.measurable.comp (hm.comp measurable_snd))).aestronglyMeasurable
  have hd := hi.norm.mul_prod (hG.norm.const_mul C)
  refine hd.mono' (hi.1.comp_fst.mul hm') ?_
  have hp : ∀ᵐ p ∂(volume.restrict S).prod (areaAt q), ∀ z, G z ≠ 0 →
      ‖A.J.E j z (spectral p.1)‖ ≤ C :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mono hle hC)
  filter_upwards [hp] with p ht
  by_cases hz : G p.2 = 0
  · simp [hz]
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (ht _ hz) (norm_nonneg _)) (norm_nonneg _)

#print axioms joint

end Lemma01
end R41
end GoldbachBelowTwo.Hydra051.Independent
