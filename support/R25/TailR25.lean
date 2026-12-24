import GramR25
import Z25U13
import CuspPatch24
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
namespace R25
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
namespace TailR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}

theorem tail_identity (ho : SpectrumR25.Orthogonal A o) (a : ℕ → ℂ) (M : ℕ) (b : ℝ → A.J.ι → ℂ)
    (hs : SpectrumR25.segment S) (hs' : S ⊆ SpectrumR25.side o) (hb : SpectrumR25.Sq S b) (ht : MeasurableSet T) :
    (∫ z, ‖SpectrumR25.series A a M b (S ∩ T) z - SpectrumR25.series A a M b S z‖^2 ∂areaAt q) =
      SpectrumR25.factor * ∫ t in S ∩ Tᶜ, SpectrumR25.energy b t := by
  have h := (ho.packet b (S ∩ Tᶜ) (sub_segment hs (hs.1.inter ht.compl) inter_subset_left)
    (inter_subset_left.trans hs') (sq_sub hb inter_subset_left)).2.2.1
  rw [← h]
  apply integral_congr_ae
  filter_upwards [(ho.packet b S hs hs' hb).1] with z hz
  have eq := BisectR25.split_integral _ hz ht
  have heq : SpectrumR25.series A a M b (S ∩ T) z - SpectrumR25.series A a M b S z = -SpectrumR25.wave A.J b (S ∩ Tᶜ) z := by
    unfold SpectrumR25.series SpectrumR25.wave
    rw [← eq]
    ring
  simp only [heq,norm_neg]

theorem tail_converges (ho : SpectrumR25.Orthogonal A o) (a : ℕ → ℂ) (M : ℕ) (b : ℝ → A.J.ι → ℂ)
    (hs : SpectrumR25.segment S) (hs' : S ⊆ SpectrumR25.side o) (hb : ∀ j, MemLp (fun t => b t j) 2 volume)
    (V : ℕ → Set ℝ) (ht : AECover volume atTop V) :
    Tendsto (fun N => ∫ z, ‖SpectrumR25.series A a M b (S ∩ V N) z - SpectrumR25.series A a M b S z‖^2 ∂areaAt q)
      atTop (𝓝 0) := by
  simp_rw [fun N => tail_identity ho a M b hs hs' (fun j => (hb j).restrict S) (ht.measurableSet N)]
  simpa only [SpectrumR25.energy,mul_zero] using (Lemma13.tail_vanish b hb S V ht).const_mul SpectrumR25.factor
#print axioms tail_identity
#print axioms tail_converges
end TailR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
