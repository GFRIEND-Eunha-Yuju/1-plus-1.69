import AllModesR28
import EisR28
import Z28U31
import Z28U32
import Z28U39
import Z28U40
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
namespace R28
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
namespace SpatialR28
open SeriesR28 R18.ClassicalTrace
theorem wave {α β : ℂ} (a : ℝ) (p s : ℂ) (ha : α * (α - 1) = -(a : ℂ))
    (hb : β * (β - 1) = -(a : ℂ)) :
    SmoothEigen a (fun z => FoldPairs.dc α β p s z.im) := by
  have sm := Lemma30.dc_smooth α β p s
  refine ⟨sm, (D18.eigen_xy sm _).mpr ?_⟩
  intro x y hy
  rw [Lemma31.dc_eq α β p s a ha hb x y hy]
  simp [D18.xy]
theorem fourier {t : ℝ} {w : ℍ → ℂ} {r : ℤ → ℂ} (ht : 0 ≤ t)
    (hf : Fourier t w r) : SmoothEigen (1/4+t^2) (w ∘ UpperHalfPlane.ofComplex) := by
  obtain ⟨p,s,F,hF,he⟩ := Lemma39.split_fourier ht hf
  obtain ⟨ha,hb⟩ := Lemma39.scalar_roots t
  have hg := Lemma40.add_eigen (AllModesR28.eigen ht hF) (wave _ p s ha hb)
  refine Lemma40.congr_eigen hg ?_
  intro z hz
  rw [he z hz, Pi.add_apply,UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact congrArg (fun v => v + _) (Lemma32.profile_eq ht hF ⟨z,hz⟩).symm

theorem incident {q : ℕ} [NeZero q] (J : Incident q) (j : J.ι) :
    ∀ᵐ t : ℝ, 0 < t → SmoothEigen (1/4+t^2)
      (RealizationR27.E J j t ∘ UpperHalfPlane.ofComplex) := by
  filter_upwards [J.coeff j] with t h ht
  exact fourier ht.le h.2.1

theorem eigen {q : ℕ} [NeZero q] (A : Frame q true) : EisR28.Eigen A :=
  incident A.J
#print axioms wave
#print axioms fourier
#print axioms incident
#print axioms eigen
end SpatialR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
