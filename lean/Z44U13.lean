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
namespace Lemma13

/-- At the identity chart, either sign gives the sum over positive moduli divisible by q. -/
theorem both_geo (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    kloostermanSide q 1 (R13.TwoCusps.chart q false) h (Kuz.signed b n) f =
      ∑' c : ℕ, if 0 < c ∧ q ∣ c then
        kloosterman h (Kuz.signed b n) c / (c : ℂ) *
          f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / (c : ℝ)) else 0 := by
  rw [R17.N06.side]
  simp only [R13.TwoCusps.geometric, Bool.false_eq_true, ↓reduceIte]
  let g : ℕ → ℂ := fun c ↦ kloosterman h (Kuz.signed b n) c / (c : ℂ) *
    f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / (c : ℝ))
  refine (tsum_subtype {c : ℕ | 0 < c ∧ q ∣ c} g).trans ?_
  refine tsum_congr fun c ↦ ?_
  by_cases hc : 0 < c ∧ q ∣ c <;> simp [Set.indicator, hc, g]

/-- Enumerate the admissible moduli by j ↦ q * (j + 1). -/
def positiveMultiples (q : ℕ) [NeZero q] : ℕ ≃ E11.Moduli q where
  toFun j := ⟨q * (j + 1), Nat.mul_pos (NeZero.pos q) (Nat.succ_pos j), dvd_mul_right q _⟩
  invFun c := c.val / q - 1
  left_inv j := by
    change q * (j + 1) / q - 1 = j
    rw [Nat.mul_div_cancel_left _ (NeZero.pos q), Nat.add_sub_cancel]
  right_inv c := by
    apply Subtype.ext
    change q * (c.val / q - 1 + 1) = c.val
    have hp := Nat.div_pos (Nat.le_of_dvd c.property.1 c.property.2) (NeZero.pos q)
    rw [Nat.sub_add_cancel hp, Nat.mul_div_cancel' c.property.2]

/-- The same geometric side indexed by all natural numbers, starting with modulus q. -/
theorem both_geo_multiples (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    kloostermanSide q 1 (R13.TwoCusps.chart q false) h (Kuz.signed b n) f =
      ∑' j : ℕ, kloosterman h (Kuz.signed b n) (q * (j + 1)) / (↑(q * (j + 1)) : ℂ) *
        f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / (↑(q * (j + 1)) : ℝ)) := by
  rw [R17.N06.side]
  simp only [R13.TwoCusps.geometric, Bool.false_eq_true, ↓reduceIte]
  rw [← (positiveMultiples q).tsum_eq]
  rfl

#print axioms both_geo
#print axioms positiveMultiples
#print axioms both_geo_multiples

end Lemma13
end R44
end GoldbachBelowTwo.Hydra051.Independent
