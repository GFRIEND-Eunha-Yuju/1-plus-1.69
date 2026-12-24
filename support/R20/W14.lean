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
namespace R20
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

namespace W14

variable {q : ℕ} [NeZero q]

/-- Positivity puts even the exceptional parameters strictly inside the strip. -/
theorem frame_cosh_ne {w : Bool} (A : R18.ClassicalTrace.Frame q w) (i : ℕ) :
    Complex.cosh (Real.pi * A.t i) ≠ 0 := by
  rw [R18.P06.branch_eq_spec (A.eig i) (A.branchRe i) (A.branchIm i)]
  exact EKLimit.cosh_ne (FoldPairs.EKBlock.strip_spec_pos (A.C.positive i))

/-- The opposite-sign summand in the mixed chart, at the frame's own parameter. -/
theorem term_true (A : R18.ClassicalTrace.Frame q true) (h n : ℕ) (g : ℝ → ℂ) (i : ℕ) :
    conj (A.left i h) * A.right i (Kuz.signed true n) *
      ((Real.sqrt ((h : ℝ) * n) : ℂ) / Complex.cosh (Real.pi * A.t i)) *
        R18.P05.K true g (A.t i) =
    conj (2 * (Real.sqrt h : ℂ) * A.left i h) *
      (2 * (Real.sqrt n : ℂ) * A.right i (Kuz.signed true n)) *
      (2 * ∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * A.t i) x * g x / (x : ℂ)) := by
  have hc := frame_cosh_ne A i
  simp only [R18.P05.K, ite_true, Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul,
    map_mul, map_ofNat, Complex.conj_ofReal]
  field_simp
  ring

/-- The finite mixed Maaß sum. The algebra works for all tests and at every cutoff. -/
theorem disc_true (A : R18.ClassicalTrace.Frame q true) (h n : ℕ) (g : ℝ → ℂ) (N : ℕ) :
    R18.ClassicalTrace.disc A true h n g N =
      ∑ i ∈ Finset.range N, conj (2 * (Real.sqrt h : ℂ) * A.left i h) *
        (2 * (Real.sqrt n : ℂ) * A.right i (Kuz.signed true n)) *
        (2 * ∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * A.t i) x * g x / (x : ℂ)) := by
  unfold R18.ClassicalTrace.disc
  exact Finset.sum_congr rfl fun i _ => term_true A h n g i

/-- For an admissible test the displayed integrals converge absolutely at every
index, including the central and exceptional parameters. -/
theorem disc_true_test (A : R18.ClassicalTrace.Frame q true) (h n : ℕ)
    {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    (∀ N : ℕ, R18.ClassicalTrace.disc A true h n g N =
      ∑ i ∈ Finset.range N, conj (2 * (Real.sqrt h : ℂ) * A.left i h) *
        (2 * (Real.sqrt n : ℂ) * A.right i (Kuz.signed true n)) *
        (2 * ∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * A.t i) x * g x / (x : ℂ))) ∧
    ∀ i : ℕ, IntegrableOn (fun x : ℝ => besselK (2 * Complex.I * A.t i) x * g x / (x : ℂ))
      (Ioi 0) :=
  ⟨disc_true A h n g, fun i => B16.transform_true_integrable hg (A.t i)⟩

#print axioms frame_cosh_ne
#print axioms term_true
#print axioms disc_true
#print axioms disc_true_test

end W14
end R20
end GoldbachBelowTwo.Hydra051.Independent
