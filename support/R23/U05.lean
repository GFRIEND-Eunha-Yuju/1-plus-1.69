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
namespace R23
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
namespace Part05

/-- The horizontal coefficient in strip coordinates, with the given spectral parameter. -/
theorem strip_mode {a : ℝ} {t : ℂ} {r : ℤ → ℂ} {f : ℍ → ℂ}
    (ha : 0 < a) (ht : 1 / 4 + t ^ 2 = (a : ℂ)) (hf : B9.Fourier t r f)
    {m : ℤ} (hm : m ≠ 0) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, f (R22.Strip22.point x y) * eAdd (-(m : ℝ) * x)) =
      r m * W0 (Complex.I * t) (4 * Real.pi * m.natAbs * y) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    B9.radial_eq ht]
  exact R10.G09.slice_eq_mul ha ht hf hm hy

/-- Read the positive mode at infinity or the negative mode in the Fricke chart. -/
theorem disc_mode {q : ℕ} [NeZero q] (A : R18.ClassicalTrace.Frame q true)
    (i n : ℕ) (hn : 0 < n) (b : Bool) (y : ℝ) (hy : 0 < y) :
    let m := Kuz.signed b n
    let f := fun z : ℍ ↦ A.C.form i (Period21.chart q b • z)
    (∫ x in Ico (0 : ℝ) 1, f (R22.Strip22.point x y) * eAdd (-(m : ℝ) * x)) =
      (if b then A.right i m else A.left i m) *
        W0 (Complex.I * A.t i) (4 * Real.pi * n * y) := by
  let r : ℤ → ℂ := if b then A.right i else A.left i
  have hf : B9.Fourier (A.t i) r (fun z : ℍ ↦ A.C.form i (Period21.chart q b • z)) := by
    cases b with
    | false => simpa only [r, Period21.chart, TwoCusps.chart, Bool.false_eq_true, ↓reduceIte,
        one_smul] using A.atI i
    | true => exact A.atB i
  have hm : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed, hn.ne']
  have habs : (Kuz.signed b n).natAbs = n := by cases b <;> simp [Kuz.signed]
  have h := strip_mode (A.C.positive i) (A.eig i) hf hm hy
  rw [habs] at h
  simpa only [r, ite_apply] using h

#print axioms strip_mode
#print axioms disc_mode
end Part05
end R23
end GoldbachBelowTwo.Hydra051.Independent
