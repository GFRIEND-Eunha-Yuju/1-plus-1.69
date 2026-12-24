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
namespace Lemma19
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open Packet60 Moments60 Projective59 OrbitRead59 SeedMeasure60 PairGcd60 ScalePair60 Axis53

/-- A common weight for all heat terms also bounds the entire packet numerator. -/
theorem packet {q : ℕ} [NeZero q] (i : IndexB q) (s : ℂ) {X : Type}
    (z : X → ℍ) (W : X → ℝ) (hw : ∀ x, 0 ≤ W x)
    (h : ∀ r : SeedMeasure60.Res q, ∃ C : ℝ, ∀ x, ‖HeatR33.U r (z x) s‖ ≤ C * W x) :
    ∃ C : ℝ, ∀ x, ‖Regular60.N i (z x) s‖ ≤ C * W x := by
  have hp : 0 < height i.1 := by exact_mod_cast (width_formula i).1
  have hp' : (height i.1 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hv : ∀ (w : ℍ) (t : HalfPlane),
      Packet60.num (height i.1) (coeff i) HeatR33.U w t.1 / Packet60.D q t.1 =
        Review205.heightSeries (seed i).val w t :=
    fun w t ↦ (Packet60.eval (H := (height i.1 : ℂ)) (coeff i) HeatR33.eval w t).trans
      (height_eq_packet i w t)
  rw [← R33.Lemma07.numerator_eq i _ (Packet60.entire_num (coeff i) hp' HeatR33.entire) hv]
  choose C hC using h
  refine ⟨‖Packet60.pref (height i.1) s‖ *
    (∑ r : SeedMeasure60.Res q, ∑ χ : Packet60.CharQ q,
      ‖coeff i r χ‖ * |C r| * ‖Packet60.adj χ s‖), ?_⟩
  intro x
  unfold Packet60.num
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
  rw [norm_mul, norm_mul, mul_right_comm _ ‖Packet60.adj χ s‖ (W x), mul_assoc _ |C r| (W x)]
  have hU : ‖HeatR33.U r (z x) s‖ ≤ |C r| * W x :=
    (hC r x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hw x))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (norm_nonneg (coeff i r χ)))
    (norm_nonneg (Packet60.adj χ s))

#print axioms packet

end Lemma19
end R35
end GoldbachBelowTwo.Hydra051.Independent
