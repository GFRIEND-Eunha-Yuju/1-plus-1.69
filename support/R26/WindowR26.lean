import AgreeR26
import Z26U10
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
namespace WindowR26
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26 HeightR26
theorem band (hs : SpectrumR25.segment S) (n : ℕ) : Band (Lemma10.J S n) :=
  ⟨SpectrumR25.sub_segment hs (Lemma10.measurable S hs.1 n) (Lemma10.J_subset S n),
   ⟨(n+1 : ℝ)⁻¹, by positivity, inter_subset_right⟩⟩
theorem diff (hs : SpectrumR25.segment S) (n m : ℕ) : Band (Lemma10.J S n \ Lemma10.J S m) := by
  obtain ⟨r,hr,hu⟩ := (band hs n).sep
  exact ⟨SpectrumR25.sub_segment (band hs n).seg
    ((band hs n).seg.1.diff (band hs m).seg.1) sdiff_subset, r,hr,sdiff_subset.trans hu⟩
theorem lim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hs : SpectrumR25.segment S) (hp : S ⊆ SpectrumR25.side true) (f : ℝ → E) (hf : IntegrableOn f S) :
    Tendsto (fun N => ∫ t in Lemma10.J S N, f t) atTop (𝓝 (∫ t in S, f t)) := by
  refine ((Lemma10.cover S hs.1 hp).integral_tendsto_of_countably_generated (f := f) hf).congr' ?_
  exact Eventually.of_forall fun N => by
    simp only [Measure.restrict_restrict_of_subset (Lemma10.J_subset S N)]

variable (c : Cut A) (b : ℝ → A.J.ι → ℂ)
include c
theorem diff_eq (hs : SpectrumR25.segment S) (hb : SpectrumR25.Sq S b) (m n : ℕ) (hmn : m ≤ n) :
    ∀ᵐ z ∂areaAt q, SpectrumR25.wave A.J b (Lemma10.J S n) z - SpectrumR25.wave A.J b (Lemma10.J S m) z =
      SpectrumR25.wave A.J b (Lemma10.J S n \ Lemma10.J S m) z := by
  filter_upwards [AgreeR26.summable c b hs hb] with z hz
  unfold SpectrumR25.wave
  rw [setIntegral_sdiff (Lemma10.measurable S hs.1 m) (hz.mono_set (Lemma10.J_subset S n))
    (Lemma10.mono S hmn), mul_sub]

theorem ae_lim (hs : SpectrumR25.segment S) (hp : S ⊆ SpectrumR25.side true) (hb : SpectrumR25.Sq S b) :
    ∀ᵐ z ∂areaAt q, Tendsto (fun N => SpectrumR25.wave A.J b (Lemma10.J S N) z) atTop
      (𝓝 (SpectrumR25.wave A.J b S z)) := by
  filter_upwards [AgreeR26.summable c b hs hb] with z hz
  exact (lim hs hp _ hz).const_mul _

#print axioms band
#print axioms diff
#print axioms lim
#print axioms diff_eq
#print axioms ae_lim
end WindowR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
