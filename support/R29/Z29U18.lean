import GeoR29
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
namespace R29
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
namespace Lemma18

theorem segments (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f 1)
    (n : ℕ) (hn : 0 < n) (a : ℝ) :
    (∑ k : Fin n, ∫ x in (-(1/2 : ℝ))..(1/2), f (a + ((k.val : ℝ) + x) / n) / (n : ℂ)) =
      ∫ x in (0 : ℝ)..1, f x := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let b (k : ℕ) := a + ((k : ℝ) + -(1/2)) / n
  have hlast : b n = b 0 + 1 := by
    simp only [b, Nat.cast_zero, zero_add, add_div, div_self hnR]
    ring
  calc
    _ = ∑ k ∈ Finset.range n, ∫ x in b k..b (k + 1), f x := by
      rw [Finset.sum_range (fun k ↦ ∫ x in b k..b (k + 1), f x)]
      refine Finset.sum_congr rfl ?_
      intro k _
      have hright : b (k.val + 1) = a + ((k.val : ℝ) + 1/2) / n := by
        simp only [b, Nat.cast_add, Nat.cast_one]
        ring
      rw [hright, intervalIntegral.integral_div,
        intervalIntegral.integral_comp_add_left (fun y : ℝ ↦ f (a + y / n)) (k.val : ℝ),
        intervalIntegral.integral_comp_add_div f hnR a, Complex.real_smul,
        Complex.ofReal_natCast, mul_div_cancel_left₀ _ hnC]
    _ = ∫ x in b 0..b n, f x :=
      intervalIntegral.sum_integral_adjacent_intervals (a := b)
        (fun k _ ↦ hf.intervalIntegrable _ _)
    _ = ∫ x in (0 : ℝ)..1, f x := by
      rw [hlast, hp.intervalIntegral_add_eq (b 0) 0, zero_add]

#print axioms segments

end Lemma18
end R29
end GoldbachBelowTwo.Hydra051.Independent
