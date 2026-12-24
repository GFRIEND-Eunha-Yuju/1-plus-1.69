import T11
import Norm22
import Cross22
import Fold22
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
namespace Strip22
open Review208 Cross22 Measure22
variable {q : ℕ} [NeZero q] {n : ℕ} {F H : ℝ → ℂ}

theorem summable (hn : 0 < n) (F : ℝ → ℂ) (hh : FoldPairs.test H) (z : ℍ) :
    Summable (fun i : Cosets (Period21.valid (q := q) true) =>
        ‖cross q n F H (Cosets21.point i z)‖) := by
  simp_rw [abs_term]
  exact (Norm22.abs_sum hn hh true z).mul_left _

theorem bound (hn : 0 < n) (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    Integrable (fun z => ∑' i : Cosets (Period21.valid (q := q) true),
      ‖cross q n F H (Cosets21.point i z)‖) (areaAt q) := by
  simp_rw [abs_term,tsum_mul_left]
  exact Norm22.bound hn hf hh

theorem on_strip (hn : 0 < n) (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    IntegrableOn (cross q n F H) strip ∧
      Period21.pairing q n F H = ∫ z in strip, cross q n F H z := by
  have t := Fold22.unfold_integral (Period21.valid (q := q) true)
    (meas hf hh) (periodic q n F H) (summable hn F hh) (bound hn hf hh)
  simp_rw [Cross22.sum] at t
  exact t

def point (x y : ℝ) : ℍ := UpperHalfPlane.ofComplex (x + y * Complex.I)

def rect (q : ℕ) [NeZero q] (n : ℕ) (F H : ℝ → ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), (∫ x in Ico (0 : ℝ) 1,
      cross q n F H (point x y)) / (y : ℂ) ^ 2

theorem pairing (hn : 0 < n) (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    Period21.pairing q n F H = rect q n F H := by
  obtain ⟨hi,h⟩ := on_strip (q := q) hn hf hh
  exact h.trans (Piece11.strip_integral _ (meas hf hh) hi)

theorem integrable (hn : 0 < n) (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    IntegrableOn (fun p : ℝ × ℝ => cross q n F H (point p.1 p.2) / (p.2 : ℂ)^2)
      (Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) :=
  (Piece11.strip_integrableOn_iff _).mp (on_strip hn hf hh).1
#print axioms summable
#print axioms bound
#print axioms on_strip
#print axioms pairing
#print axioms integrable
end Strip22
end R22
end GoldbachBelowTwo.Hydra051.Independent
