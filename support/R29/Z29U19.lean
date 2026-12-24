import GeoR29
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
namespace R29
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
namespace Lemma19

open R18.ClassicalTrace
variable {q : ℕ} [NeZero q]

/-- At fixed height the shell integrand has period one in the cusp coordinate. -/
theorem shell_periodic (J : Incident q) (f g : ℍ → ℂ) (l : J.ι) (u : ℝ)
    (hf : R23.Space23.invariant q f) (hg : R23.Space23.invariant q g) :
    Function.Periodic (fun x ↦ (Real.exp (-u) : ℂ) *
      (RibbonR28.line J f l x u * conj (deriv (RibbonR28.line J g l x) u) -
        deriv (RibbonR28.line J f l x) u * conj (RibbonR28.line J g l x u))) 1 := by
  intro x
  have shift (F : ℍ → ℂ) (hF : R23.Space23.invariant q F) :
      RibbonR28.line J F l (x + 1) = RibbonR28.line J F l x := by
    funext t
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-t / 2)).ne')
    exact R28.Lemma23.scaled_periodic J hF l t x
  dsimp only
  rw [shift f hf, shift g hg]

/-- At fixed height the shell integrand is continuous in the cusp coordinate. -/
theorem shell_continuous (J : Incident q) (f g : ℍ → ℂ) (l : J.ι) (u : ℝ) {a b : ℝ}
    (hf : R9.SmoothEigen a (WeakR28.up f)) (hg : R9.SmoothEigen b (WeakR28.up g)) :
    Continuous (fun x ↦ (Real.exp (-u) : ℂ) *
      (RibbonR28.line J f l x u * conj (deriv (RibbonR28.line J g l x) u) -
        deriv (RibbonR28.line J f l x) u * conj (RibbonR28.line J g l x u))) := by
  have slice {F : FieldR28.FieldFn} (h : FieldR28.Smooth F) : Continuous (F u) :=
    FieldR28.slice (ContDiff.continuous h) u
  have vertical {F : FieldR28.FieldFn} (h : FieldR28.Smooth F) :
      Continuous (fun x ↦ deriv (fun t ↦ F t x) u) := by
    have e : (fun x ↦ deriv (fun t ↦ F t x) u) = FieldR28.U F u :=
      funext fun x ↦ (PartialR28.du h u x).deriv
    rw [e]
    exact slice (PartialR28.smoothD h (1, 0))
  have h := (TransferR28.chart J f l hf).1
  have k := (TransferR28.chart J g l hg).1
  have hc := ((slice h).mul (Complex.continuous_conj.comp (vertical k))).sub
    ((vertical h).mul (Complex.continuous_conj.comp (slice k)))
  convert hc using 1
  funext x
  exact (R28.Lemma48.norm_current _ _ u (RibbonR28.diff J hf l x u)
    (RibbonR28.diff J hg l x u)).symm

#print axioms shell_periodic
#print axioms shell_continuous

end Lemma19
end R29
end GoldbachBelowTwo.Hydra051.Independent
