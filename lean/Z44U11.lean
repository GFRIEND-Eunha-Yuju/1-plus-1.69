import CommonR43
import Operator10
import SelectedR42
import PhaseR42
import PairedR41
import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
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
namespace R44
open R43
open R42
open R41
open R40
open R39
open R38
open R37
open R36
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
namespace Lemma11

/-- At each even weight the holomorphic block is independent of the Petersson basis. -/
theorem block_basis {q : ℕ} [NeZero q] (A B : HolData) (ha : B2.AreaHol q A)
    (hb : B2.AreaHol q B) (w b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) (j : ℕ) :
    R42.FormR42.block q A w b h n f (2*j+2) =
      R42.FormR42.block q B w b h n f (2*j+2) := by
  rw [R42.FormR42.block_eq ha w b hh hn f j, R42.FormR42.block_eq hb w b hh hn f j]
  let k := R17.N20.evenWeights j
  cases b
  · cases w
    · change R14.K16.block A k f h n = R14.K16.block B k f h n
      rw [R14.K16.block_eq_I A k f hh hn, R14.K16.block_eq_I B k f hh hn,
        R16.M05.kernel ha hb k h n]
    · -- The holomorphic entries of the table do not depend on its Maass component.
      let F : Maa := ⟨0, 0, 0⟩
      have phase (H : HolData) (d : Petersson (areaAt q) q H) :
          eAdd ((n : ℝ) / q) * (∑ i, Fricke64.wk q F H h n f k.val i) =
            ∑ i, hBook (table F H) q h n f k.val i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        unfold hBook Fricke64.wk
        rw [Fricke64.hshift (NeZero.pos q) hn d F k i]
        ring
      change (∑ i, Fricke64.wk q F A h n f k.val i) =
        ∑ i, Fricke64.wk q F B h n f k.val i
      apply mul_left_cancel₀ (show eAdd ((n : ℝ) / q) ≠ 0 from Complex.exp_ne_zero _)
      rw [phase A (B2.hol_of_area ha), phase B (B2.hol_of_area hb)]
      exact (B2.hol_of_area ha).block (B2.hol_of_area hb) (NeZero.pos q) F k hh hn f
  · rfl

theorem tail_eq {q : ℕ} [NeZero q] (A B : HolData) (ha : B2.AreaHol q A)
    (hb : B2.AreaHol q B) (w b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) :
    (∑' j : ℕ, R42.FormR42.block q A w b h n f (2*j+2)) =
      ∑' j : ℕ, R42.FormR42.block q B w b h n f (2*j+2) :=
  tsum_congr (block_basis A B ha hb w b hh hn f)

#print axioms block_basis
#print axioms tail_eq

end Lemma11
end R44
end GoldbachBelowTwo.Hydra051.Independent
