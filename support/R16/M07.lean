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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace M07
open R10.Kuz R13.TwoCusps R14.SameM
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1 Reverse64.Phase

variable {q h n : ℕ} [NeZero q] {f g : ℝ → ℂ}

/-- Recover the central value of the J transform by continuity. -/
private theorem extend_zero {F G : ℂ → ℂ} (hF : ContinuousAt F 0) (hG : ContinuousAt G 0)
    (e : ∀ z : ℂ, z ≠ 0 → F z = G z) (t : ℂ) : F t = G t := by
  by_cases ht : t = 0
  · subst t
    refine tendsto_nhds_unique (continuousAt_iff_punctured_nhds.mp hF) ?_
    refine (continuousAt_iff_punctured_nhds.mp hG).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (e z hz).symm
  exact e t ht

private theorem kernel_add (b : Bool) (hf : FoldPairs.test f) (hg : FoldPairs.test g) (t : ℂ) :
    kernel151 b (f + g) t = kernel151 b f t + kernel151 b g t := by
  cases b
  · refine extend_zero (cont_zero (B15.test_add hf hg)) ((cont_zero hf).add (cont_zero hg)) ?_ t
    intro z hz
    simpa only [Pi.add_apply, kernel151, Z216.Fold.Print.T17.transform, Bool.false_eq_true,
      ite_false, ite_eq_right hz] using B15.transform_add hf hg hz
  · exact B16.transform_true_add hf hg t

private theorem kernel_smul (b : Bool) (a : ℂ) (hf : FoldPairs.test f) (t : ℂ) :
    kernel151 b (a • f) t = a * kernel151 b f t := by
  cases b
  · refine extend_zero (cont_zero (B15.test_smul hf a))
      ((continuousAt_const (y := a)).mul (cont_zero hf)) ?_ t
    intro z hz
    simpa only [Pi.mul_apply, kernel151, Z216.Fold.Print.T17.transform, Bool.false_eq_true,
      ite_false, ite_eq_right hz] using B15.transform_smul f a hz
  · exact B16.transform_true_smul a f t

private theorem disc_sum (s : R7.Published.Sieve) (C : Spatial.CuspBasis q) (b : Bool)
    (h n : ℕ) (hf : FoldPairs.test f) :
    HasSum (K18.term C b h n (Kuz.transform b f)) (TwoCusps.discrete C false b h n f) := by
  rw [SameM.exact_sum]
  exact (R14.K18.summable C Proven.topa s b h n hf).hasSum

/-- Additivity of the discrete contribution at the infinity cusp. -/
theorem disc_add (s : R7.Published.Sieve) (C : Spatial.CuspBasis q) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    TwoCusps.discrete C false b h n (f + g) =
      TwoCusps.discrete C false b h n f + TwoCusps.discrete C false b h n g := by
  refine (disc_sum s C b h n (B15.test_add hf hg)).unique ?_
  refine ((disc_sum s C b h n hf).add (disc_sum s C b h n hg)).congr_fun fun i ↦ ?_
  simp only [K18.term_eq_pair C b hh hn, kernel_add b hf hg, mul_add]

/-- Complex homogeneity of the discrete contribution at the infinity cusp. -/
theorem disc_smul (s : R7.Published.Sieve) (C : Spatial.CuspBasis q) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (a : ℂ) (hf : FoldPairs.test f) :
    TwoCusps.discrete C false b h n (a • f) = a * TwoCusps.discrete C false b h n f := by
  refine (disc_sum s C b h n (B15.test_smul hf a)).unique ?_
  refine ((disc_sum s C b h n hf).mul_left a).congr_fun fun i ↦ ?_
  simp only [K18.term_eq_pair C b hh hn, kernel_smul b a hf]
  ring

#print axioms disc_add
#print axioms disc_smul
end M07
end R16
end GoldbachBelowTwo.Hydra051.Independent
