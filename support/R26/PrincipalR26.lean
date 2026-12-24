import ScatterR26
import FubiniR26
import Z26U01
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
namespace PrincipalR26
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}

open ScatterR26
variable {f g : ℝ → ℂ}

theorem finite (hs : SpectrumR25.segment S) : IsFiniteMeasure (volume.restrict S) := by
  obtain ⟨N,h⟩ := hs.2
  exact ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact lt_of_le_of_lt (measure_mono h) measure_Icc_lt_top⟩

theorem band_transform (hs : SpectrumR25.segment S) (hf : MemLp f 2 (volume.restrict S)) :
    Tendsto (fun N : ℕ => ∫ x in Icc (-(N:ℝ)) N, ‖FourierR26.spectrum (volume.restrict S) f x‖^2)
      atTop (𝓝 (∫ t in S, ‖f t‖^2)) := by
  let := finite hs
  have h := Lemma01.p_limit (S.indicator f) ((integrable_indicator_iff hs.1).mpr (hf.integrable (by norm_num)))
      ((memLp_indicator_iff_restrict hs.1.nullMeasurableSet).mpr hf)
  have eq (x : ℝ) : (∫ t, FourierR26.osc x t * S.indicator f t) = FourierR26.spectrum (volume.restrict S) f x := by
    unfold FourierR26.spectrum
    rw [← integral_indicator hs.1]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ S <;> simp [ht]
  have en : (∫ t, ‖S.indicator f t‖^2) = ∫ t in S, ‖f t‖^2 := by
    rw [← integral_indicator hs.1]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ S <;> simp [ht]
  rw [en] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (fun z : ℂ => ‖z‖^2) (eq x)

theorem main (hs : SpectrumR25.segment S) (hf : MemLp f 2 (volume.restrict S)) :
    Tendsto (fun N : ℕ => ∫ p : ℝ × ℝ, f p.1 * conj (f p.2) * FourierR26.dirichletK N p
      ∂(volume.restrict S).prod (volume.restrict S)) atTop
      (𝓝 ((2 * (Real.pi:ℂ)) * ↑(∫ t in S, ‖f t‖^2))) := by
  let := finite hs
  have hi := hf.integrable (by norm_num)
  have h := (Complex.continuous_ofReal.tendsto _).comp (band_transform hs hf)
  refine (h.const_mul (2*(Real.pi:ℂ))).congr' (Eventually.of_forall fun N => ?_)
  dsimp only [Function.comp_apply]
  rw [(FubiniR26.pair_main N hi hi).2,← integral_complex_ofReal]
  simp only [Complex.mul_conj',Complex.ofReal_pow]

#print axioms finite
#print axioms band_transform
#print axioms main
end PrincipalR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
