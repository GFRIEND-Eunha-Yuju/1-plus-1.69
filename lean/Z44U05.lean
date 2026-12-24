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
namespace Lemma05

theorem kinetic {ι : Type} (e : ι → ℝ) (h : R10.Resolution.Law e) (K : ℝ) :
    {i | ‖spec (e i)‖ ≤ K}.Finite := by
  refine (R10.Resolution.finite h (‖(1 / 4 : ℂ)‖ + K ^ 2)).subset ?_
  intro i hi
  change ‖spec (e i)‖ ≤ K at hi
  change e i ≤ _
  calc
    e i ≤ ‖(e i : ℂ)‖ := Complex.re_le_norm (e i : ℂ)
    _ = ‖1 / 4 + spec (e i) ^ 2‖ := by rw [spec_sq]
    _ ≤ ‖(1 / 4 : ℂ)‖ + ‖spec (e i) ^ 2‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_pow]
      exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hi 2)

#print axioms kinetic

theorem sum_window {ι : Type} (p : ℕ ≃ ι) (e : ι → ℝ) (K : ℝ) (s : Finset ℕ)
    (hs : ∀ j, j ∈ s ↔ ‖spec (e (p j))‖ ≤ K) (v : ι → ℝ) :
    ∑ j ∈ s, v (p j) = ∑' i : ι, if ‖spec (e i)‖ ≤ K then v i else 0 := by
  rw [← p.tsum_eq (fun i : ι => if ‖spec (e i)‖ ≤ K then v i else 0),
    tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun j hj => (ite_eq_left ((hs j).mp hj)).symm
  · exact fun j hj => ite_eq_right (mt (hs j).mpr hj)

#print axioms sum_window

end Lemma05
end R44
end GoldbachBelowTwo.Hydra051.Independent
