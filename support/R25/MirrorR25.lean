import BisectR25
import Z25U19
import Z25U20
import Z25U21
import Z25U23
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
namespace MirrorR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}

variable {ι : Type} [Fintype ι]
def rev (S : Set ℝ) := (fun t : ℝ => -t) ⁻¹' S
def flip (b : ℝ → ι → ℂ) (t : ℝ) (j : ι) := conj (b (-t) j)

theorem mirror (J : Incident q) :
    ∀ᵐ t : ℝ, ∀ j z, J.E j z (spectral (-t)) = conj (J.E j z (spectral t)) := by
  rw [ae_all_iff]
  intro j
  have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [J.coeff j,hm.ae (J.coeff j)] with t hp hn
  intro z
  have h : Meromorphic (J.E j z) := fun s => (J.cont j z).1 s (mem_univ _)
  exact Lemma21.reflect _ h (Lemma20.mer_conj _ h) (Lemma23.half J j z) t (hp.1 z) (hn.1 z)

theorem mode_rev (J : Incident q) (b : ℝ → J.ι → ℂ) (z : ℍ) :
    ∀ᵐ t : ℝ, SpectrumR25.mode J (flip b) t z = conj (SpectrumR25.mode J b (-t) z) := by
  filter_upwards [mirror J] with t ht
  simp only [SpectrumR25.mode,flip,map_sum,map_mul,ht,starRingEnd_self_apply]

theorem wave_rev (J : Incident q) (b : ℝ → J.ι → ℂ) (S : Set ℝ) (z : ℍ) :
    SpectrumR25.wave J (flip b) (rev S) z = conj (SpectrumR25.wave J b S z) := by
  have he := integral_congr_ae (ae_restrict_of_ae (s := rev S) (mode_rev J b z))
  unfold SpectrumR25.wave
  rw [he, rev, Lemma19.flip (fun t => SpectrumR25.mode J b t z) S, map_mul, Complex.conj_ofReal]

theorem energy_rev (b : ℝ → ι → ℂ) (S : Set ℝ) :
    (∫ t in rev S, SpectrumR25.energy (flip b) t) = ∫ t in S, SpectrumR25.energy b t := by
  simpa only [rev,SpectrumR25.energy,flip,Complex.norm_conj] using Lemma19.flip_real (SpectrumR25.energy b) S

theorem integrable_rev (J : Incident q) (b : ℝ → J.ι → ℂ) (S : Set ℝ) (z : ℍ) :
    IntegrableOn (fun t => SpectrumR25.mode J (flip b) t z) (rev S) ↔
      IntegrableOn (fun t => SpectrumR25.mode J b t z) S := by
  exact (integrable_congr (ae_restrict_of_ae (mode_rev J b z))).trans
    (Lemma19.flip_integrable (fun t => SpectrumR25.mode J b t z) S)

#print axioms mirror
#print axioms mode_rev
#print axioms wave_rev
#print axioms energy_rev
#print axioms integrable_rev
end MirrorR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
