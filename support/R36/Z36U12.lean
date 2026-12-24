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
namespace R36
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
namespace Lemma12
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
theorem summable_term (q : ℕ) [NeZero q] {F : ℝ → ℂ} (hf : FoldPairs.test F) (z : ℍ) :
    Summable (fun i ↦ Period21.term q 1 false F i z) := by
  obtain ⟨a, d, ha, had, ht⟩ := Norm22.band hf
  obtain ⟨s, _, hs⟩ := Period21.finite (q := q) (n := 1) one_pos false ha had one_pos ht z
  exact summable_of_ne_finset_zero (s := s) hs

theorem smul (q : ℕ) [NeZero q] {H : ℝ → ℂ} (hh : FoldPairs.test H) (c : ℂ) :
    Period21.series q 1 false (c • H) = c • Period21.series q 1 false H := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  unfold Period21.series
  rw [← (summable_term q hh z).tsum_mul_left c]
  apply tsum_congr
  intro i
  simp only [Period21.term, Period21.shape, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem linear (q : ℕ) [NeZero q] {F H : ℝ → ℂ} (hf : FoldPairs.test F)
    (hh : FoldPairs.test H) (c : ℂ) :
    Period21.series q 1 false (F + c • H) =
      Space23.mix (Period21.series q 1 false F) (Period21.series q 1 false H) (conj c) := by
  funext z
  unfold Space23.mix Period21.series
  have h := summable_term q hh z
  rw [Complex.conj_conj, ← h.tsum_mul_left c, ← (summable_term q hf z).tsum_add (h.mul_left c)]
  apply tsum_congr
  intro i
  simp only [Period21.term, Period21.shape, Bool.false_eq_true, ↓reduceIte, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

#print axioms summable_term
#print axioms smul
#print axioms linear

end Lemma12
end R36
end GoldbachBelowTwo.Hydra051.Independent
