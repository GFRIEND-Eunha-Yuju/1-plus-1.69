import Core22
import T05
import T10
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
namespace R22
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
namespace Tess22
open Review208 Domain22 Cast22 Core22 ModularGroup
variable {q : ℕ} [NeZero q] {σ : SL2R}

theorem all_points (hσ : IsScalingMatrix q σ) (z : ℍ) :
    ∃ i : Cosets hσ × ℤ, (piece hσ i).symm z ∈ region q fd := by
  obtain ⟨g,hg,t⟩ := Domain22.cover q (σ • z)
  let v : GammaAt q := ⟨liftZ g, to_real hg⟩
  let i := Quotient.mk (parabolicRel hσ) v
  obtain ⟨k,hk⟩ := Piece05.parabolic_reindex hσ v i rfl
  refine ⟨(i,k),?_⟩
  have e : piece hσ (i,k) (g⁻¹ • (σ • z)) = z := by
    rw [Core22.eval]
    change (T ^ k) • Cosets21.point i (g⁻¹ • (σ • z)) = z
    rw [← hk, mul_smul]
    change σ⁻¹ • (g • (g⁻¹ • (σ • z))) = z
    simp
  rw [← (piece hσ (i,k)).eq_symm_apply.mpr e]
  exact t

def acting (hσ : IsScalingMatrix q σ) (i : Cosets hσ × ℤ) : SL2R :=
  σ * liftZ (T ^ i.2) * σ⁻¹ * i.1.out.val

theorem acts (hσ : IsScalingMatrix q σ) (i : Cosets hσ × ℤ) :
    InGamma0 q (acting hσ i) :=
  inGamma0_mul (Piece10.normalizes q hσ i.2) i.1.out.property

theorem act (hσ : IsScalingMatrix q σ) (i : Cosets hσ × ℤ) (z : ℍ) :
    acting hσ i • z = σ • piece hσ i z := by
  simp only [acting,mul_smul,lift_action,Core22.eval,Cosets21.point]

theorem inj (hσ : IsScalingMatrix q σ) (i j : Cosets hσ × ℤ)
    (e : ∀ w, piece hσ i w = piece hσ j w) : i = j := by
  have eq : i.1 = j.1 := by
    refine (Quotient.out_eq i.1).symm.trans ((Piece05.parabolic_reindex_iff hσ i.1.out j.1).mpr ?_)
    refine ⟨-i.2+j.2,fun z => ?_⟩
    have t := e z
    simp only [Core22.eval] at t
    change Cosets21.point i.1 z = _
    rw [zpow_add,zpow_neg,mul_smul,← t,inv_smul_smul]
  apply Prod.ext eq
  have b := e (⟨Complex.I,by simp⟩ : ℍ)
  simp only [Core22.eval,eq] at b
  have d := congrArg UpperHalfPlane.re b
  rw [re_T_zpow_smul,re_T_zpow_smul] at d
  exact_mod_cast add_left_cancel d

theorem unique (hσ : IsScalingMatrix q σ) (z : ℍ) (i j : Cosets hσ × ℤ)
    (hi : (piece hσ i).symm z ∈ region q fdo)
    (hj : (piece hσ j).symm z ∈ region q fdo) : i = j := by
  let g := (acting hσ j)⁻¹ * acting hσ i
  have hg : InGamma0 q g := inGamma0_mul (inGamma0_inv (acts hσ j)) (acts hσ i)
  have h (w : ℍ) : g • w = (piece hσ j).symm (piece hσ i w) := by
    apply (MulAction.injective (acting hσ j))
    dsimp only
    rw [show acting hσ j • (g • w) = acting hσ i • w by
          dsimp only [g];rw [mul_smul,smul_inv_smul],act,act,MeasurableEquiv.apply_symm_apply]
  have ht : g • (piece hσ i).symm z ∈ region q fd := by
    rw [h,MeasurableEquiv.apply_symm_apply]
    exact small q hj
  refine inj hσ i j fun w => ?_
  have t := trivial_action hg hi ht w
  rw [h] at t
  exact ((piece hσ j).symm_apply_eq.mp t)

theorem tiling (hσ : IsScalingMatrix q σ) :
    Measure.sum (fun i : Cosets hσ × ℤ => Measure.map (piece hσ i) (areaAt q)) = volume := by
  let h : Countable (Cosets hσ) := Series21.countable_cosets hσ
  rw [area]
  exact Piece03.sum_map_restrict_of_tiling volume (Domain22.measurable q) (small q)
    (boundary q) _ (preserves hσ) (all_points hσ) (unique hσ)

#print axioms all_points
#print axioms unique
#print axioms tiling
end Tess22
end R22
end GoldbachBelowTwo.Hydra051.Independent
