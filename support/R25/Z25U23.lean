import CuspPatch24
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
namespace R25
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
namespace Lemma23

private theorem height_conj (y : ℝ) (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s = conj ((y : ℂ) ^ conj s) := by
  have ha : (y : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hy.le]
    exact Real.pi_pos.ne
  simpa only [Complex.conj_ofReal] using Complex.conj_cpow (y : ℂ) s ha

/-- Reflection of the incident Eisenstein series on its half-plane of convergence. -/
theorem half {q : ℕ} [NeZero q] (J : Article5.Incident q) (j : J.ι) (z : ℍ)
    (s : ℂ) (hs : 1 < s.re) : J.E j z s = conj (J.E j z (conj s)) := by
  have h₁ := (J.cont j z).2 ⟨s, hs⟩
  have h₂ := (J.cont j z).2 ⟨conj s, by simpa using hs⟩
  rw [← h₁.tsum_eq, ← h₂.tsum_eq, Complex.conj_tsum]
  refine tsum_congr fun c ↦ ?_
  refine Quotient.inductionOn c ?_
  intro γ
  dsimp [cosetTerm]
  exact height_conj _ (UpperHalfPlane.im_pos _) s

#print axioms half

end Lemma23
end R25
end GoldbachBelowTwo.Hydra051.Independent
