import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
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
namespace R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
open R29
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
namespace Lemma20
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Subtract the horizontal coefficients on the common set of integrable slices. -/
theorem residual_slices (q : ℕ) [NeZero q] (n : ℕ) (f g : ℍ → ℂ)
    (hf : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      IntegrableOn (fun x ↦ f (Period21.chart q true • Strip22.point x y)) (Ico (0 : ℝ) 1))
    (hg : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      IntegrableOn (fun x ↦ g (Period21.chart q true • Strip22.point x y)) (Ico (0 : ℝ) 1)) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      Reading23.hor q true n (fun z ↦ f z - g z) y =
        Reading23.hor q true n f y - Reading23.hor q true n g y := by
  let phase : ℝ → ℂ := fun x ↦ eAdd (-(Kuz.signed true n : ℝ) * x)
  have hc : Continuous phase := by
    unfold phase eAdd
    fun_prop
  have hm : AEStronglyMeasurable phase (volume.restrict (Ico (0 : ℝ) 1)) :=
    hc.aestronglyMeasurable
  have hb : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ‖phase x‖ ≤ 1 :=
    Eventually.of_forall fun x ↦ by simp [phase, eAdd, Complex.norm_exp]
  filter_upwards [hf, hg] with y hyf hyg
  simp only [Reading23.hor, sub_mul]
  exact integral_sub (Integrable.mul_bdd hyf hm hb) (Integrable.mul_bdd hyg hm hb)

/-- The residual coefficient vanishes a.e. exactly when the two coefficients agree a.e. -/
theorem residual_slices_zero_iff (q : ℕ) [NeZero q] (n : ℕ) (f g : ℍ → ℂ)
    (hf : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      IntegrableOn (fun x ↦ f (Period21.chart q true • Strip22.point x y)) (Ico (0 : ℝ) 1))
    (hg : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      IntegrableOn (fun x ↦ g (Period21.chart q true • Strip22.point x y)) (Ico (0 : ℝ) 1)) :
    (∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), Reading23.hor q true n (fun z ↦ f z - g z) y = 0) ↔
      ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
        Reading23.hor q true n f y = Reading23.hor q true n g y := by
  apply eventually_congr
  filter_upwards [residual_slices q n f g hf hg] with y hy
  rw [hy, sub_eq_zero]

#print axioms residual_slices
#print axioms residual_slices_zero_iff

end Lemma20
end R39
end GoldbachBelowTwo.Hydra051.Independent
