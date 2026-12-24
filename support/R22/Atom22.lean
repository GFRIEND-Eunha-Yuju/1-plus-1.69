import Strip22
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
namespace Atom22
open Review208 Strip22

def atom (n : ℕ) (F H : ℝ → ℂ) (M : SL2R) (z : ℍ) :=
  Cell29.G (Period21.shape F 1 false) (Kuz.signed false 1) (M • z) *
    conj (Cell29.G (Period21.shape H n true) (Kuz.signed true n) z)

def prod (n : ℕ) (F H : ℝ → ℂ) (M : SL2R) (z : ℍ) :=
  (↑(Real.sqrt (M • z).im * Real.sqrt z.im) : ℂ) *
      (F (2 * Real.pi * (M • z).im) * H (2 * Real.pi * n * z.im)) *
      (eAdd (M • z).re * eAdd (n * z.re))

theorem conj_e (x : ℝ) : conj (eAdd (-x)) = eAdd x := by
  simp [eAdd,← Complex.exp_conj]
  rw [show (2:ℂ) = 1 + 1 by norm_num, map_add, map_one]

theorem atom_eq (n : ℕ) (F H : ℝ → ℂ) (M : SL2R) (z : ℍ) :
    atom n F H M z = prod n F H M z := by
  simp only [atom,Cell29.G,Period21.shape,Kuz.signed,prod,Bool.false_eq_true,↓reduceIte,
    Int.cast_neg,Int.cast_natCast,Nat.cast_one,Int.cast_one,mul_one,one_mul,neg_mul,
    map_mul,conj_e,Complex.conj_ofReal,Complex.conj_conj,Complex.ofReal_mul]
  ring

theorem coords {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (point x y).re = x ∧ (point x y).im = y := by
  have t : 0 < ((x:ℂ) + y * Complex.I).im := by simpa using hy
  rw [Strip22.point,UpperHalfPlane.ofComplex_apply_of_im_pos t]
  simp [UpperHalfPlane.re,UpperHalfPlane.im]

theorem expanded (q : ℕ) [NeZero q] (n : ℕ) (F H : ℝ → ℂ) (z : ℍ) :
    Cross22.cross q n F H z = ∑' i : Cosets (Period21.valid (q := q) false),
      atom n F H (i.out.val * fricke q (NeZero.pos q)) z := by
  unfold Cross22.cross Period21.series
  rw [← tsum_mul_right]
  apply tsum_congr
  intro i
  simp only [atom,mul_smul,Period21.term,Cosets21.point,Period21.chart,
    TwoCusps.chart,Bool.false_eq_true,↓reduceIte,inv_one,one_mul,Cell29.G]

#print axioms conj_e
#print axioms atom_eq
#print axioms coords
#print axioms expanded
end Atom22
end R22
end GoldbachBelowTwo.Hydra051.Independent
