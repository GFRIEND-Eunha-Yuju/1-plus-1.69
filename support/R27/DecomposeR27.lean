import AnnulusR27
import SectionR27
import Z27U22
import Z27U21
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
namespace DecomposeR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 ChartR27 CutoffR27 TruncateR27 SectionR27 AnnulusR27
variable (a : Atlas q ι)
def Row (F : ℍ → ℂ) := ∀ᵐ r ∂a.ν, MemLp (TruncateR27.strip a F r) 2 CollarR26.dx

def gram (N : ℕ) (F G : ℍ → ℂ) :=
  ∫ z in AtlasR27.D a N, F z * conj (G z) ∂areaAt q

def main (M N : ℕ) (F G : ℍ → ℂ) :=
  ∫ r, avg a F r * conj (avg a G r) ∂AnnulusR27.slice a M N

theorem base_mem (F : ℍ → ℂ) (h : Continuous F) (N : ℕ) :
    MemLp F 2 ((areaAt q).restrict (AtlasR27.D a N)) := by
  obtain ⟨K,hK,hk⟩ := a.compact N
  exact Lemma14.finite_core q hK hk F h.measurable h.continuousOn

theorem split (M N : ℕ) (hm : M ≤ N) {F G : ℍ → ℂ} (hf : Continuous F) (hg : Continuous G)
    (hu : Row a F) (hv : Row a G)
    (hmf : MemLp (cut a M F) 2 (areaAt q)) (hmg : MemLp (cut a M G) 2 (areaAt q)) :
    gram a N F G = gram a N (cut a M F) (cut a M G) + main a M N F G := by
  have hi : IntegrableOn (fun z => F z * conj (G z)) (AtlasR27.D a N) (areaAt q) :=
    (base_mem a F hf N).integrable_mul (base_mem a G hg N).star
  have hj : IntegrableOn (fun z => cut a M F z * conj (cut a M G z)) (AtlasR27.D a N) (areaAt q) :=
    (hmf.integrable_mul hmg.star).restrict
  have he : ∀ᵐ z ∂(areaAt q).restrict (AtlasR27.D a M),
      F z * conj (G z) = cut a M F z * conj (cut a M G z) := by
    filter_upwards [ae_restrict_mem (core_ms a M)] with z hz
    rw [inner_eq a M F hz,inner_eq a M G hz]
  refine (Lemma22.split_core _ (core_ms a M) (core_ms a N) (ChartR27.mono a hm) _ _
    hi hj he).trans (congrArg (_ + ·) ?_)
  refine (AnnulusR27.integrate a M N ((hi.sub hj).mono_set sdiff_subset)).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hu,ae_restrict_of_ae hv,
    ae_model a M N F, ae_model a M N G] with r hr hs heF heG
  have h0 := Lemma21.horizontal_pair _ _ hr hs
  have h1 : Integrable (fun x => TruncateR27.strip a F r x * conj (TruncateR27.strip a G r x)) CollarR26.dx :=
    hr.integrable_mul hs.star
  have h2 : Integrable (fun x => TruncateR27.rem a F r x * conj (TruncateR27.rem a G r x)) CollarR26.dx :=
    (hr.sub (memLp_const (avg a F r))).integrable_mul (hs.sub (memLp_const (avg a G r))).star
  refine Eq.trans (b := ∫ x, TruncateR27.strip a F r x * conj (TruncateR27.strip a G r x) -
    TruncateR27.rem a F r x * conj (TruncateR27.rem a G r x) ∂CollarR26.dx) (integral_congr_ae ?_) ?_
  · filter_upwards [heF,heG] with x hx hy
    simp only [Pi.sub_apply,hx,hy,TruncateR27.strip]
  · rw [integral_sub h1 h2]
    unfold TruncateR27.rem avg
    unfold TruncateR27.strip at h0 ⊢
    rw [h0, sub_sub_cancel]

#print axioms base_mem
#print axioms split
end DecomposeR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
