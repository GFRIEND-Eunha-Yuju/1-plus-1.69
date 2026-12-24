import J08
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
namespace R21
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
namespace Cosets21
open Review208
variable {q : ℕ} {σ : SL2R}

/-- Relative matrix at the base point represented by y. -/
def move {σ : SL2R} {hσ : IsScalingMatrix q σ}
    (x y : Cosets hσ) : SL2R := σ⁻¹ * x.out.val * y.out.val⁻¹ * σ

def point {σ : SL2R} {hσ : IsScalingMatrix q σ} (x : Cosets hσ) (z : ℍ) :=
  ((σ⁻¹ * x.out.val) • z : ℍ)

theorem compare {hσ : IsScalingMatrix q σ} (x y : Cosets hσ) (z : ℍ) :
    (move x y) • point y z = point x z := by
  unfold point move
  rw [← mul_smul]
  congr 1
  group

theorem lowerEq {g h : SL2R} (hc : ent g 1 0 = ent h 1 0) (hd : ent g 1 1 = ent h 1 1) :
    ent (g * h⁻¹) 1 0 = 0 := by
  change g.val 1 0 = h.val 1 0 at hc
  change g.val 1 1 = h.val 1 1 at hd
  change (g * h⁻¹).val 1 0 = 0
  simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,Matrix.mul_apply,
    Fin.sum_univ_two,Matrix.adjugate_fin_two,hc,hd]
  ring

theorem inj {hσ : IsScalingMatrix q σ} (v x y : Cosets hσ)
    (hc : ent (move x v) 1 0 = ent (move y v) 1 0)
    (hd : ent (move x v) 1 1 = ent (move y v) 1 1) :
    x = y := by
  apply (R13.J08.coset_eq_iff_out hσ x y).mpr
  have e := lowerEq hc hd
  rw [show move x v * (move y v)⁻¹ = σ⁻¹ * x.out.val * y.out.val⁻¹ * σ by unfold move;group] at e
  exact e

def rows (σ : SL2R) (q : ℕ) := ∀ g, InGamma0 q g →
    ∃ c d : ℤ, ent (σ⁻¹ * g * σ) 1 0 = (c:ℝ) ∧ ent (σ⁻¹ * g * σ) 1 1 = (d:ℝ)

theorem chart_rows [NeZero q] (w : Bool) : rows (TwoCusps.chart q w) q := by
  intro g hg
  obtain ⟨M,hM,_⟩ := hg
  change ∀ a b, g.val a b = (M a b : ℝ) at hM
  cases w
  · exact ⟨M 1 0,M 1 1,by simp [TwoCusps.chart,ent,hM],by simp [TwoCusps.chart,ent,hM]⟩
  · refine ⟨-(M 0 1)*q, M 0 0, ?_, ?_⟩
    all_goals
      change ((TwoCusps.chart q true)⁻¹ * g * TwoCusps.chart q true).val _ _ = _
      rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv]
      have hpos : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
      have hn := (Real.sqrt_pos.mpr hpos).ne'
      simp [TwoCusps.chart,fricke,Matrix.adjugate_fin_two,Matrix.mul_apply,
        Fin.sum_univ_two,Matrix.vecMul,dotProduct,hM]
    · nlinarith [congrArg (fun t : ℝ => t * (M 0 1:ℝ)) (Real.sq_sqrt hpos.le)]
    · field_simp
#print axioms compare
#print axioms inj
#print axioms chart_rows
end Cosets21
end R21
end GoldbachBelowTwo.Hydra051.Independent
