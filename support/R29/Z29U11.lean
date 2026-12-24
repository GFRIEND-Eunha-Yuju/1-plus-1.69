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
namespace Lemma11

theorem pair_cancel {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (f : ι → ℝ → ℂ)
    (h : ∀ i x, x ∈ Set.Icc (-(1/2 : ℝ)) (1/2) → f i x = -f (e i) (-x)) :
    (∑ i, (∫ x in (-(1/2 : ℝ))..(1/2), f i x)) = 0 := by
  let A (i : ι) := ∫ x in (-(1/2 : ℝ))..(1/2), f i x
  have hA (i : ι) : A i = -A (e i) := by
    calc
      A i = ∫ x in (-(1/2 : ℝ))..(1/2), -f (e i) (-x) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)]
        exact fun x hx => h i x hx
      _ = -A (e i) := by
        simp only [A, intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_neg (f (e i)), neg_neg]
  have hs := Fintype.sum_equiv e A (fun i => -A i) hA
  rw [Finset.sum_neg_distrib] at hs
  exact CharZero.eq_neg_self_iff.mp hs

#print axioms pair_cancel

theorem sum_diff {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (a b : ι → ℂ)
    (h : ∀ i, a i = b (e i)) : (∑ i, (a i - b i)) = 0 := by
  rw [Finset.sum_sub_distrib, Fintype.sum_equiv e a b h, sub_self]

#print axioms sum_diff

end Lemma11
end R29
end GoldbachBelowTwo.Hydra051.Independent
