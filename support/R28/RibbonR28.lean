import Z28U48
import Z28U49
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
namespace RibbonR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true}
open EdgeR27
def line (J : Incident q) (f : ℍ → ℂ) (l : J.ι) (x u : ℝ) := f (EdgeR27.point J l x u)
def shell (J : Incident q) (f g : ℍ → ℂ) (u : ℝ) :=
  ∑ l, ∫ x, (Real.exp (-u):ℂ) * (line J f l x u * conj (deriv (line J g l x) u) -
    deriv (line J f l x) u * conj (line J g l x u)) ∂CollarR26.dx
def blade (F G : FieldR28.FieldFn) (u : ℝ) :=
  (∫ x, F u x * conj (deriv (fun t => G t x) u) ∂CollarR26.dx) -
    (∫ x, deriv (fun t => F t x) u * conj (G u x) ∂CollarR26.dx)
variable (J : Incident q) {f g : ℍ → ℂ} {a b : ℝ}
theorem diff (hf : SmoothEigen a (f ∘ UpperHalfPlane.ofComplex)) (l : J.ι) (x u : ℝ) :
    DifferentiableAt ℝ (line J f l x) u := by
  have h := (TransferR28.chart J f l hf).1
  have hj := (PartialR28.du h u x).differentiableAt
  have hd := (Lemma48.norm_scalar_deriv u).differentiableAt
  have he : line J f l x = (fun r => WaveR28.lift J f l r x / (Real.exp (-r/2):ℂ)) := by
    funext r
    exact (mul_div_cancel_left₀ (line J f l x r)
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-r/2)).ne')).symm
  rw [he]
  exact hj.div hd (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

theorem identity (hf : SmoothEigen a (f ∘ UpperHalfPlane.ofComplex)) (hg : SmoothEigen b (g ∘ UpperHalfPlane.ofComplex)) (u : ℝ) :
    shell J f g u = ∑ l, blade (WaveR28.lift J f l) (WaveR28.lift J g l) u := by
  refine Finset.sum_congr rfl ?_
  intro l _
  have h := (TransferR28.chart J f l hf).1
  have k := (TransferR28.chart J g l hg).1
  refine Eq.trans ?_ (Lemma49.hor_one h k u).symm
  exact integral_congr_ae (Eventually.of_forall fun x =>
    (Lemma48.norm_current _ _ u (diff J hf l x u) (diff J hg l x u)).symm)

theorem cont (hf : SmoothEigen a (f ∘ UpperHalfPlane.ofComplex)) (hg : SmoothEigen b (g ∘ UpperHalfPlane.ofComplex)) :
    Continuous (shell J f g) := by
  rw [funext (identity J hf hg)]
  exact continuous_finsetSum _ fun l _ =>
    Lemma49.hor_cont (TransferR28.chart J f l hf).1 (TransferR28.chart J g l hg).1

theorem at_level (hf : SmoothEigen a (f ∘ UpperHalfPlane.ofComplex)) (hg : SmoothEigen b (g ∘ UpperHalfPlane.ofComplex)) (N : ℕ) :
    shell J f g (level N) = EdgeR27.wr J f g N := identity J hf hg (level N)
#print axioms cont
#print axioms at_level
end RibbonR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
