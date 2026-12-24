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
namespace R37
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
namespace Lemma04
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem gram {q : ℕ} [NeZero q] {α : Type} (s : Finset α) (φ : α → ℍ → ℂ) (a : α → ℂ)
    (h : ∀ i, R25.CuspR25.Smooth q (φ i))
    (g : ∀ i j, (∫ z, φ i z * conj (φ j z) ∂areaAt q) = if i = j then 1 else 0) :
    MemLp (fun z => ∑ i ∈ s, a i * φ i z) 2 (areaAt q) ∧
      (∫ z, ‖∑ i ∈ s, a i * φ i z‖ ^ 2 ∂areaAt q) = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  let f (i : α) (z : ℍ) := a i * φ i z
  have hf (i : α) : MemLp (f i) 2 (areaAt q) := (h i).mem.const_mul (a i)
  refine ⟨memLp_finsetSum s (f := f) (fun i _ => hf i), ?_⟩
  let pair (i j : α) (z : ℍ) := f i z * conj (f j z)
  have hp (i j : α) : Integrable (pair i j) (areaAt q) :=
    (hf i).integrable_mul (hf j).star
  have pair_integral (i j : α) : (∫ z, pair i j z ∂areaAt q) =
      a i * conj (a j) * (if i = j then 1 else 0) := by
    have he (z : ℍ) : pair i j z =
        a i * conj (a j) * (φ i z * conj (φ j z)) := by
      simp only [pair, f, map_mul]
      ring
    simp_rw [he]
    rw [integral_const_mul, g]
  have expand (z : ℍ) : (↑(‖∑ i ∈ s, f i z‖ ^ 2) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, pair i j z := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, pair]
  change (∫ z, ‖∑ i ∈ s, f i z‖ ^ 2 ∂areaAt q) = ∑ i ∈ s, ‖a i‖ ^ 2
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [expand]
  rw [integral_finsetSum s (f := fun i z => ∑ j ∈ s, pair i j z)
    (fun i _ => integrable_finsetSum s (f := pair i) (fun j _ => hp i j))]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [integral_finsetSum s (f := pair i) (fun j _ => hp i j)]
  simp_rw [pair_integral]
  simp [hi, Complex.mul_conj, Complex.sq_norm]

#print axioms gram

end Lemma04
end R37
end GoldbachBelowTwo.Hydra051.Independent
