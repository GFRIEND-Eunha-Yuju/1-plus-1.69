import PublishedR40
import PublishedR39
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
namespace R41
open R40
open R39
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
namespace Lemma16
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The first column of a scaling matrix gives a rational projective point.
    For a finite cusp use the bottom row of the conjugated unit translation. -/
lemma rational_column {q : ℕ} (τ : SL2R) (ht : IsScalingMatrix q τ) :
    ∃ a c : ℤ, (a ≠ 0 ∨ c ≠ 0) ∧
      ent τ 0 0 * (c : ℝ) = ent τ 1 0 * (a : ℝ) := by
  by_cases hc : ent τ 1 0 = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hc]⟩
  let T := Review205.shift (1 : ℝ)
  have t00 : ent T 0 0 = 1 := rfl
  have t01 : ent T 0 1 = 1 := rfl
  have t10 : ent T 1 0 = 0 := rfl
  have t11 : ent T 1 1 = 1 := rfl
  obtain ⟨M, hM, _⟩ := ((ht T).mpr
    ⟨(1 : ℤ), t10, by rw [Int.cast_one]; exact t01, Or.inl ⟨t00, t11⟩⟩).2
  have hn : M 1 0 ≠ 0 := by
    intro hz
    have h := hM 1 0
    simp only [lsEnt_mul, (lsEnt_inv τ).1, (lsEnt_inv τ).2.2.1,
      t00, t01, t10, t11, hz, Int.cast_zero] at h
    apply hc
    apply mul_self_eq_zero.mp
    linear_combination -h
  refine ⟨1 - M 1 1, M 1 0, Or.inr hn, ?_⟩
  have h := congrArg (fun g : SL2R => ent g 1 0)
    (show τ * T * τ⁻¹ * τ = τ * T by group)
  change ent (τ * T * τ⁻¹ * τ) 1 0 = ent (τ * T) 1 0 at h
  rw [lsEnt_mul, hM, hM, lsEnt_mul, t00, t10] at h
  push_cast
  linear_combination h

theorem all_cusps {q : ℕ} [NeZero q] (J : Incident q) (τ : SL2R)
    (ht : IsScalingMatrix q τ) : ∃ j : J.ι, SameCusp q (J.σ j) τ := by
  obtain ⟨a, c, hn, ht'⟩ := rational_column τ ht
  obtain ⟨j, γ, hγ, hj⟩ := J.hc a c hn
  refine ⟨j, γ⁻¹, inGamma0_inv hγ, ?_⟩
  rw [← mul_inv_rev, lsEnt_mul, (lsEnt_inv (γ * J.σ j)).2.2.1,
    (lsEnt_inv (γ * J.σ j)).2.2.2]
  rcases hn with ha | hc
  · apply mul_right_cancel₀ (show (a : ℝ) ≠ 0 by exact_mod_cast ha)
    linear_combination ent τ 0 0 * hj - ent (γ * J.σ j) 0 0 * ht'
  · apply mul_right_cancel₀ (show (c : ℝ) ≠ 0 by exact_mod_cast hc)
    linear_combination ent τ 1 0 * hj - ent (γ * J.σ j) 1 0 * ht'

#print axioms rational_column
#print axioms all_cusps

end Lemma16
end R41
end GoldbachBelowTwo.Hydra051.Independent
