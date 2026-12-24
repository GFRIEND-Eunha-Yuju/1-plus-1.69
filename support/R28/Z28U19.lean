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
namespace R28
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
namespace Lemma19

theorem cross_limit {f g a b : ℕ → ℂ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0))
    (ha : R27.LimitPairR27.Bdd a) (hb : R27.LimitPairR27.Bdd b) :
    Tendsto (fun n ↦ a n * conj (g n) + f n * conj (b n)) atTop (𝓝 0) := by
  obtain ⟨A, _, hA⟩ := ha
  obtain ⟨B, _, hB⟩ := hb
  have hlim : Tendsto (fun n ↦ A * ‖g n‖ + ‖f n‖ * B) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero, zero_mul, add_zero] using
      (hg.norm.const_mul A).add (hf.norm.mul_const B)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  exact add_le_add (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _))

theorem cross_limit_add {f g a b h : ℕ → ℂ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0))
    (ha : R27.LimitPairR27.Bdd a) (hb : R27.LimitPairR27.Bdd b)
    (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ a n * conj (g n) + f n * conj (b n) + h n) atTop (𝓝 0) := by
  simpa only [add_zero] using (cross_limit hf hg ha hb).add hh

#print axioms cross_limit
#print axioms cross_limit_add

end Lemma19
end R28
end GoldbachBelowTwo.Hydra051.Independent
