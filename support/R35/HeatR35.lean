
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
namespace R35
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
namespace HeatR35
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open SeedMeasure60 PairGcd60 ThetaBase60
set_option maxHeartbeats 500000

abbrev Region := ↥(Ici (0:ℝ)) × ↥(Icc (0:ℝ) 1)
def W (x : Region) : ℝ := (Real.exp x.1.val)^4
theorem large (x : Region) : 1 ≤ W x :=
  one_le_pow₀ (Real.one_le_exp_iff.mpr x.1.property)

def z (J : Incident q) (l : J.ι) (x : Region) : ℍ := EdgeR27.point J l x.2.val x.1.val
def base (J : Incident q) (l : J.ι) (x : ℝ) : ℍ := EdgeR27.point J l x 0

theorem cont (J : Incident q) (l : J.ι) : Continuous (base J l) := by
  have hz : Continuous (fun x : ℝ => hpt x (Real.exp 0) (Real.exp_pos _)) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (x : ℂ) + (Real.exp 0 : ℂ) * Complex.I)
    exact Complex.continuous_ofReal.add continuous_const
  exact hz.const_smul (J.σ l)

theorem major (s : ℂ) (r : Res q) (Z : Region → ℍ) {B : ℝ}
    (h : ∀ x, ‖(ThetaBase60.pair r (Z x)).Λ₀ s‖ ≤ B * W x) :
    ∃ A : ℝ, ∀ x, ‖HeatR33.U r (Z x) s‖ ≤ A * W x := by
  let K := ‖s * (s-1)‖ * B + ‖(s-1) * (const0 r:ℂ)‖ + ‖s * (1 * (res q:ℂ))‖
  refine ⟨K * ‖(Real.pi:ℂ)^s‖ / ‖Complex.Gamma s‖, fun x => ?_⟩
  let P := ThetaBase60.pair r (Z x)
  have h1 : ‖ThetaMellin60.cleared P s‖ ≤ K * W x := by
    unfold ThetaMellin60.cleared
    refine (norm_add_le _ _).trans ?_
    unfold K
    rw [add_mul,add_mul]
    refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)
    · exact le_mul_of_one_le_right (norm_nonneg _) (large x)
    · exact le_mul_of_one_le_right (norm_nonneg _) (large x)
  change ‖ThetaMellin60.cleared P s * (Real.pi : ℂ)^s / Complex.Gamma s‖ ≤ _
  rw [norm_div,norm_mul,div_mul_eq_mul_div, mul_right_comm K]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)
#print axioms cont
#print axioms major
end HeatR35
end R35
end GoldbachBelowTwo.Hydra051.Independent
