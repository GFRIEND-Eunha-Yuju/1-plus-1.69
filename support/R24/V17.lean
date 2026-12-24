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
namespace R24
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

namespace Unit17

/-- Reindex the mixed trace after removing the exceptional cosets on which the summand vanishes. -/
theorem sum {q : ℕ} [NeZero q] (f : SL2R → ℂ)
    (hz : ∀ M, ent M 1 0 = 0 → f M = 0)
    (hr : ∀ r : Orbital.Reps q true,
      f (Null22.realM (Select22.index q r).val) = f (r.val * TwoCusps.chart q true)) :
    (∑' i : Null22.Left q, f (Null22.realM i)) =
      ∑' r : Orbital.Reps q true, f (r.val * TwoCusps.chart q true) := by
  let g : Null22.Left q → ℂ := fun i ↦ f (Null22.realM i)
  have hs : Function.support g ⊆ (Null22.exceptional q)ᶜ := by
    intro i hi he
    exact hi (hz (Null22.realM i) he)
  calc
    (∑' i : Null22.Left q, f (Null22.realM i)) = ∑' i : Select22.Pos q, g i.val :=
      (tsum_subtype_eq_of_support_subset hs).symm
    _ = ∑' r : Orbital.Reps q true, g (Select22.index q r).val :=
      (Equiv.tsum_eq (Select22.index q) (fun i ↦ g i.val)).symm
    _ = ∑' r : Orbital.Reps q true, f (r.val * TwoCusps.chart q true) :=
      tsum_congr hr

#print axioms sum

end Unit17
end R24
end GoldbachBelowTwo.Hydra051.Independent
