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
namespace Lemma05

open R26.CollarR26 (dx)

/-- Expand the pairing on the unit interval, retaining both mean terms. -/
theorem decompose (f g : ℝ → ℂ) (a b : ℂ) (hf : Continuous f) (hg : Continuous g) :
    (∫ x, (a + f x) * conj (b + g x) ∂dx) =
      a * conj b + a * conj (∫ x, g x ∂dx) + (∫ x, f x ∂dx) * conj b +
        ∫ x, f x * conj (g x) ∂dx := by
  have mass : dx.real univ = 1 := by
    simp [R26.CollarR26.dx, Measure.real, Real.volume_Ioc]
  have int {u : ℝ → ℂ} (hu : Continuous u) : Integrable u dx :=
    hu.integrableOn_Ioc (μ := volume) (a := 0) (b := 1)
  have hc : Continuous (fun x ↦ conj (g x)) := Complex.continuous_conj.comp hg
  have hab : Integrable (fun _ : ℝ ↦ a * conj b) dx := int continuous_const
  have hag := (int hc).const_mul a
  have hfb := (int hf).mul_const (conj b)
  have hfg : Integrable (fun x ↦ f x * conj (g x)) dx := int (hf.mul hc)
  have ha : Integrable (fun x ↦ a * conj b + a * conj (g x)) dx := hab.add hag
  have hF : Integrable (fun x ↦ f x * conj b + f x * conj (g x)) dx := hfb.add hfg
  simp_rw [map_add, add_mul, mul_add]
  rw [integral_add ha hF, integral_add hab hag, integral_add hfb hfg,
    integral_const, mass, one_smul, integral_const_mul, integral_conj, integral_mul_const,
    ← add_assoc]

#print axioms decompose

/-- If both means vanish, the constant and fluctuating parts pair separately. -/
theorem decompose_zero_mean (f g : ℝ → ℂ) (a b : ℂ) (hf : Continuous f) (hg : Continuous g)
    (hf0 : (∫ x, f x ∂dx) = 0) (hg0 : (∫ x, g x ∂dx) = 0) :
    (∫ x, (a + f x) * conj (b + g x) ∂dx) =
      a * conj b + ∫ x, f x * conj (g x) ∂dx := by
  rw [decompose f g a b hf hg, hf0, hg0, map_zero, mul_zero, zero_mul, add_zero, add_zero]

#print axioms decompose_zero_mean

end Lemma05
end R28
end GoldbachBelowTwo.Hydra051.Independent
