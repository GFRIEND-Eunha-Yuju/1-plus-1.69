import K15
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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Truncated
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Kuz R10.Journal Pairing ClassicalSeries
attribute [local instance] Incident.fin
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}


theorem integrable_K (J : Incident q) (w b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    Integrable (pairK J w b h n f (fun _ => 1)) := by
  have hw : Integrable (pairW J w b h n f) := by
    cases w
    · exact (K15.integral_eq Proven.topa J b hf h n).1
    · exact H12.weighted_integrable J b h n (kernel151 b f)
        (H12.term_integrable J b Proven.topa hf h n)
  refine (hw.const_mul (4:ℂ)).congr (Eventually.of_forall fun t => ?_)
  exact (Pairing.four J w b h n f (fun _ => 1) t (by simp)).symm

def window (N : ℕ) : Set ℝ := Icc (-(N:ℝ)) (N:ℝ)

theorem limit_integral (J : Incident q) (w b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    Tendsto (fun N : ℕ => ∫ t in window N, pairK J w b h n f (fun _ => 1) t)
      atTop (𝓝 (∫ t : ℝ, pairK J w b h n f (fun _ => 1) t)) := by
  have hm : Monotone window := by
    intro i j hij
    have a : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact Icc_subset_Icc (neg_le_neg a) a
  have hu : (⋃ i : ℕ, window i) = univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    obtain ⟨i,hi⟩ := exists_nat_ge |t|
    exact mem_iUnion.mpr ⟨i,abs_le.mp hi⟩
  have z := tendsto_setIntegral_of_monotone (s := window) (fun i => measurableSet_Icc) hm
    (integrable_K J w b h n hf).integrableOn
  rw [hu,setIntegral_univ] at z
  exact z

#print axioms integrable_K
#print axioms limit_integral
end Truncated
end R17
end GoldbachBelowTwo.Hydra051.Independent
