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
namespace Cross22
open Review208
variable {q : ℕ} [NeZero q] {n : ℕ} {F H : ℝ → ℂ}

def cross (q : ℕ) [NeZero q] (n : ℕ) (F H : ℝ → ℂ) (z : ℍ) : ℂ :=
  Period21.series q 1 false F (Period21.chart q true • z) *
    conj (Cell29.G (Period21.shape H n true) (Kuz.signed true n) z)

theorem meas (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    Measurable (cross q n F H) := by
  have hm : Continuous (fun z : ℍ => Period21.chart q true • z) := continuous_const_smul _
  have hc := hh.1.continuous
  have hu : Continuous (Cell29.G (Period21.shape H n true) (Kuz.signed true n)) := by
    unfold Cell29.G Period21.shape eAdd
    simp only [↓reduceIte]
    fun_prop
  exact ((Series21.measurable (q := q) hf 1 false).comp hm.measurable).mul (Complex.continuous_conj.comp hu).measurable

theorem periodic (q : ℕ) [NeZero q] (n : ℕ) (F H : ℝ → ℂ) (k : ℤ) (z : ℍ) :
    cross q n F H ((ModularGroup.T ^ k) • z) = cross q n F H z := by
  unfold cross
  rw [Piece10.series_periodic, UpperHalfPlane.modular_T_zpow_smul, Cell29.G_periodic]

theorem term (i : Cosets (Period21.valid (q := q) true)) (z : ℍ) :
    cross q n F H (Cosets21.point i z) =
      Period21.series q 1 false F z * conj (Period21.term q n true H i z) := by
  unfold cross
  have e : Period21.chart q true • Cosets21.point i z = i.out.val • z := by
    unfold Cosets21.point
    rw [mul_smul,smul_inv_smul]
  rw [e,Series21.invariant i.out.property]
  rfl

theorem abs_term (i : Cosets (Period21.valid (q := q) true)) (z : ℍ) :
    ‖cross q n F H (Cosets21.point i z)‖ =
      ‖Period21.series q 1 false F z‖ * ‖Period21.term q n true H i z‖ := by
  simp [term]

theorem sum (z : ℍ) : (∑' i : Cosets (Period21.valid (q := q) true),
    cross q n F H (Cosets21.point i z)) =
      Period21.series q 1 false F z * conj (Period21.series q n true H z) := by
  simp_rw [term]
  rw [tsum_mul_left, ← Complex.conj_tsum]
  rfl

#print axioms meas
#print axioms periodic
#print axioms term
#print axioms sum
end Cross22
end R22
end GoldbachBelowTwo.Hydra051.Independent
