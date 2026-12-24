import ScatterR26
import Z26U04
import Z26U12
import Z26U19
import Z26U20
import Z26U21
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
namespace LocalBoundR26
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}

open ScatterR26
def sqμ (S : Set ℝ) := (volume.restrict S).prod (volume.restrict S)
def tensor (f g : ℝ → ℂ) (K : ℝ × ℝ → ℂ) (p : ℝ × ℝ) := f p.1 * conj (g p.2) * K p

theorem three (P : Scattering ι) (j k : ι) (hs : Band S)
    (f g : ℝ → ℂ) (hf : IntegrableOn f S) (hg : IntegrableOn g S) :
    Integrable (tensor f g (kerD P j k)) (sqμ S) ∧
    Integrable (tensor f g (kerP P j k)) (sqμ S) ∧
    Integrable (tensor f g (kerM P j k)) (sqμ S) := by
  obtain ⟨r,hr,h⟩ := hs.sep
  obtain ⟨R,hu⟩ := hs.seg.2
  obtain ⟨B,L,hB,hL,H⟩ := Lemma20.compact_bound P.phi r R hr P.reg
  have ss : S ⊆ Icc r (R:ℝ) := fun t ht => ⟨h ht,(hu ht).2⟩
  obtain ⟨d,a,b⟩ := Lemma21.scattering_meas P.phi P.meas j k
  have hmem := Lemma04.mem_prod S hs.seg.1
  refine ⟨Lemma12.prod_bound _ _ f g _ hf hg d.aestronglyMeasurable
      (M := (Fintype.card ι:ℝ)*B*L) ?_,
    Lemma12.prod_bound _ _ f g _ hf hg a.aestronglyMeasurable (M := B/r) ?_,
    Lemma12.prod_bound _ _ f g _ hf hg b.aestronglyMeasurable (M := B/r) ?_⟩
  · filter_upwards [hmem] with p hp
    exact Lemma19.lip_bound P.phi B L hB hL j k p.1 p.2
      (P.unitary j k p.1 (hr.trans_le (h hp.1))) (fun l => (H j l).1 _ (ss hp.1))
      (fun l => (H k l).2 _ (ss hp.1) _ (ss hp.2))
  · filter_upwards [hmem] with p hp
    exact Lemma21.plus_bound hr (h hp.1) (h hp.2) (conj (P.phi k j p.2))
      (by rw [Complex.norm_conj]; exact (H k j).1 _ (ss hp.2))
  · filter_upwards [hmem] with p hp
    exact Lemma21.plus_bound hr (h hp.1) (h hp.2) (-P.phi j k p.1)
      (by rw [norm_neg];exact (H j k).1 _ (ss hp.1))
#print axioms three
end LocalBoundR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
