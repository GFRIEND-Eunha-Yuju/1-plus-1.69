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
namespace R38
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
namespace Lemma15
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem spectral {ι : Type} [Fintype ι] (a b : ℕ → ℂ) (u v : ℝ → ι → ℂ)
    (ha : Summable fun i => ‖a i‖^2)
    (hb : Summable fun i => ‖b i‖^2)
    (hu : ∀ j, MemLp (fun t => u t j) 2 volume)
    (hv : ∀ j, MemLp (fun t => v t j) 2 volume) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, conj (a i) * b i) +
      (1/(4*Real.pi) : ℂ) * (∫ t in Icc (-(N : ℝ)) N, ∑ j, conj (u t j) * v t j))
      atTop (𝓝 ((∑' i, conj (a i) * b i) +
        (1/(4*Real.pi) : ℂ) * (∫ t : ℝ, ∑ j, conj (u t j) * v t j))) := by
  have hab : Summable (fun i => conj (a i) * b i) := by
    refine Summable.of_norm_bounded (ha.add hb) ?_
    intro i
    change ‖conj (a i) * b i‖ ≤ ‖a i‖^2 + ‖b i‖^2
    rw [norm_mul, Complex.norm_conj]
    linarith only [two_mul_le_add_sq ‖a i‖ ‖b i‖, mul_nonneg (norm_nonneg (a i)) (norm_nonneg (b i))]
  have huv : Integrable (fun t => ∑ j, conj (u t j) * v t j) volume := by
    refine integrable_finsetSum (f := fun j t => conj (u t j) * v t j) Finset.univ ?_
    intro j _
    exact (hu j).star.integrable_mul (hv j)
  let s : ℕ → Set ℝ := fun N => Icc (-(N : ℝ)) (N : ℝ)
  have hmono : Monotone s := by
    intro m n h
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
    exact Icc_subset_Icc (neg_le_neg hmn) hmn
  have hall : (⋃ n, s n) = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn.le⟩
  have h := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hmono huv.integrableOn
  rw [hall, setIntegral_univ] at h
  exact hab.hasSum.tendsto_sum_nat.add (h.const_mul (1/(4*Real.pi) : ℂ))

#print axioms spectral

end Lemma15
end R38
end GoldbachBelowTwo.Hydra051.Independent
