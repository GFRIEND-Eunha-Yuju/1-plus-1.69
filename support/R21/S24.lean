import S08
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

namespace Cell24
open R18.ClassicalTrace
attribute [local instance] Incident.fin

/-- Only the left coefficient is conjugated. Both moments use the same order. -/
theorem coeff_mul (t X Y : ℂ) (F H : ℝ → ℂ) :
    (conj X * Opposite20.moment (Complex.I * t) F) *
      (Y * Opposite20.moment (Complex.I * t) H) =
    conj X * Y * Joint20.raw (fun u w ↦ F u * H w) t := by
  rw [Opposite20.tensor]
  exact mul_mul_mul_comm _ _ _ _

theorem mul_of_eq (t X Y : ℂ) (F H : ℝ → ℂ) {left right : ℂ}
    (hl : left = conj X * Opposite20.moment (Complex.I * t) F)
    (hr : right = Y * Opposite20.moment (Complex.I * t) H) :
    left * right = conj X * Y * Joint20.raw (fun u w ↦ F u * H w) t := by
  rw [hl, hr, coeff_mul]

variable {q : ℕ} [NeZero q]

def discLeft (A : Frame q true) (h : ℕ) (F : ℝ → ℂ) (i : ℕ) : ℂ :=
  conj (2 * (Real.sqrt h : ℂ) * A.left i h) * Opposite20.moment (Complex.I * A.t i) F

def discRight (A : Frame q true) (n : ℕ) (H : ℝ → ℂ) (i : ℕ) : ℂ :=
  (2 * (Real.sqrt n : ℂ) * A.right i (Kuz.signed true n)) * Opposite20.moment (Complex.I * A.t i) H

def contLeft (A : Frame q true) (h : ℕ) (F : ℝ → ℂ) (t : ℝ) (j : A.J.ι) : ℂ :=
  conj (2 * (Real.sqrt h : ℂ) * A.J.X t j (h : ℤ)) * Opposite20.moment (Complex.I * t) F

def contRight (A : Frame q true) (n : ℕ) (H : ℝ → ℂ) (t : ℝ) (j : A.J.ι) : ℂ :=
  (2 * (Real.sqrt n : ℂ) * A.J.Y t j (Kuz.signed true n)) * Opposite20.moment (Complex.I * t) H

variable (A : Frame q true) (h n : ℕ) (F H : ℝ → ℂ)

theorem disc_mul (i : ℕ) :
    discLeft A h F i * discRight A n H i =
      conj (2 * (Real.sqrt h : ℂ) * A.left i h) *
        (2 * (Real.sqrt n : ℂ) * A.right i (Kuz.signed true n)) *
        Joint20.raw (fun u w ↦ F u * H w) (A.t i) :=
  coeff_mul (A.t i) _ _ F H

theorem cont_mul (t : ℝ) (j : A.J.ι) :
    contLeft A h F t j * contRight A n H t j =
      conj (2 * (Real.sqrt h : ℂ) * A.J.X t j (h : ℤ)) *
        (2 * (Real.sqrt n : ℂ) * A.J.Y t j (Kuz.signed true n)) *
        Joint20.raw (fun u w ↦ F u * H w) t :=
  coeff_mul t _ _ F H

theorem disc_sum (N : ℕ) :
    (∑ i ∈ Finset.range N, discLeft A h F i * discRight A n H i) =
      ∑ i ∈ Finset.range N, conj (2 * (Real.sqrt h : ℂ) * A.left i h) *
        (2 * (Real.sqrt n : ℂ) * A.right i (Kuz.signed true n)) *
        Joint20.raw (fun u w ↦ F u * H w) (A.t i) :=
  Finset.sum_congr rfl fun i _ ↦ disc_mul A h n F H i

theorem cont_sum (t : ℝ) :
    (∑ j : A.J.ι, contLeft A h F t j * contRight A n H t j) =
      Cell08.cutoffIntegrand A h n (Joint20.raw (fun u w ↦ F u * H w)) t := by
  unfold Cell08.cutoffIntegrand
  exact Finset.sum_congr rfl fun j _ ↦ cont_mul A h n F H t j

/-- The mixed cutoff as two pairings, ready for separate Cauchy–Schwarz bounds. -/
theorem cutoff_eq (N : ℕ) :
    Fourier20.cutoff A h n (Joint20.raw (fun u w ↦ F u * H w)) N =
      (∑ i ∈ Finset.range N, discLeft A h F i * discRight A n H i) +
      (1 / (4 * Real.pi) : ℂ) * ∫ t in -(N : ℝ)..(N : ℝ),
        ∑ j : A.J.ι, contLeft A h F t j * contRight A n H t j := by
  simp only [Fourier20.cutoff, disc_sum, cont_sum, Cell08.cutoffIntegrand]

#print axioms coeff_mul
#print axioms mul_of_eq
#print axioms disc_mul
#print axioms cont_mul
#print axioms disc_sum
#print axioms cont_sum
#print axioms cutoff_eq

end Cell24
end R21
end GoldbachBelowTwo.Hydra051.Independent
