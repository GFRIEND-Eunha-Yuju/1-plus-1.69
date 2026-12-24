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
namespace R30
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
namespace Lemma05

/-- A measurable one-periodic inverse for the grid, with exact recovery on open cells. -/
theorem grid (n : ℕ) (hn : 0 < n) (c : ℝ) :
    ∃ k : ℝ → Fin n, ∃ t : ℝ → ℝ, Measurable k ∧ Measurable t ∧
      Function.Periodic k 1 ∧ Function.Periodic t 1 ∧
      (∀ x, ∃ m : ℤ, R29.FanR29.coord n c (k x) (t x) = x + m) ∧
      ∀ j : Fin n, ∀ x : ℝ, x ∈ Set.Ioo (-(1/2 : ℝ)) (1/2) →
        k (R29.FanR29.coord n c j x) = j ∧ t (R29.FanR29.coord n c j x) = x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let a := c - (1 / 2 : ℝ) / n
  let b : ℝ → ℝ := fun x ↦ n * Int.fract (x - a)
  have hb0 (x : ℝ) : 0 ≤ b x := mul_nonneg hnR.le (Int.fract_nonneg _)
  have hbn (x : ℝ) : b x < n := mul_lt_of_lt_one_right hnR (Int.fract_lt_one _)
  let k : ℝ → Fin n := fun x ↦ ⟨⌊b x⌋₊, (Nat.floor_lt (hb0 x)).mpr (hbn x)⟩
  let t : ℝ → ℝ := fun x ↦ b x - (k x).val - 1 / 2
  have hb : Measurable b := measurable_const.mul (measurable_id.sub_const a).fract
  have hk : Measurable k := by
    apply measurable_to_countable'
    intro j
    have he : k ⁻¹' {j} = (fun x ↦ ⌊b x⌋₊) ⁻¹' {j.val} := by
      ext x
      exact Fin.ext_iff
    rw [he]
    exact hb.nat_floor (measurableSet_singleton _)
  have hval : Measurable (fun x ↦ ((k x).val : ℝ)) :=
    (measurable_of_countable (fun j : Fin n ↦ (j.val : ℝ))).comp hk
  have hbp : Function.Periodic b 1 := by
    intro x
    unfold b
    rw [show x + 1 - a = x - a + 1 by ring, Int.fract_add_one]
  have hkp : Function.Periodic k 1 := by
    intro x
    apply Fin.ext
    exact congrArg Nat.floor (hbp x)
  refine ⟨k, t, hk, (hb.sub hval).sub_const _, hkp, ?_, ?_, ?_⟩
  · intro x
    unfold t
    rw [hbp x, hkp x]
  · intro x
    refine ⟨-⌊x - a⌋, ?_⟩
    rw [Int.cast_neg]
    unfold R29.FanR29.coord t b Int.fract a
    field_simp
    ring
  · intro j x hx
    have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ j.val := by positivity
    have hlo : (j.val : ℝ) ≤ j.val + x + 1 / 2 := by linarith [hx.1]
    have hhi : (j.val : ℝ) + x + 1 / 2 < j.val + 1 := by linarith [hx.2]
    have harg : R29.FanR29.coord n c j x - a = (j.val + x + 1 / 2) / (n : ℝ) := by
      unfold R29.FanR29.coord a
      ring
    have hbx : b (R29.FanR29.coord n c j x) = (j.val : ℝ) + x + 1 / 2 := by
      unfold b
      rw [harg, Int.fract_eq_self.mpr ⟨div_nonneg (hj0.trans hlo) hnR.le,
        (div_lt_one hnR).mpr (hhi.trans_le hj)⟩, mul_div_cancel₀ _ hnR.ne']
    have hkx : k (R29.FanR29.coord n c j x) = j := by
      apply Fin.ext
      change ⌊b (R29.FanR29.coord n c j x)⌋₊ = j.val
      rw [hbx]
      exact (Nat.floor_eq_iff (hj0.trans hlo)).mpr ⟨hlo, hhi⟩
    refine ⟨hkx, ?_⟩
    unfold t
    rw [hkx, hbx]
    ring

#print axioms grid

end Lemma05
end R30
end GoldbachBelowTwo.Hydra051.Independent
