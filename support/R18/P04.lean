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
namespace R18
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
namespace P04

variable (q : ℕ) [NeZero q] (w b : Bool) {h n : ℕ} {f : ℝ → ℂ}

/-- The integrand of the geometric sum, with the casts of `kloostermanSide`. -/
def summand (h n : ℕ) (f : ℝ → ℂ) (γ : modulusSet q 1 (TwoCusps.chart q w)) : ℂ :=
  ((1 / γ.val : ℝ) : ℂ) * kloostermanSum q 1 (TwoCusps.chart q w) h (signed b n) γ.val *
    f (4 * Real.pi * Real.sqrt |((h : ℤ) : ℝ) * (signed b n : ℝ)| / γ.val)

theorem finite_support (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    (Function.support (summand q w b h n f)).Finite := by
  have hA : 0 < 4 * Real.pi * Real.sqrt |((h : ℤ) : ℝ) * (signed b n : ℝ)| := by
    rw [show signed b n = Review101.idx b n by cases b <;> rfl,
      Z216.Fold.Print.T17.idx_abs]
    positivity
  obtain ⟨_, v, _, hv⟩ := R17.N15.support_control hA hf
  refine (R17.N05.small q w (v ^ 2)).subset ?_
  intro γ hγ
  change summand q w b h n f γ ≠ 0 at hγ
  unfold summand at hγ
  have hc := R17.N05.val_pos q w γ
  exact pow_le_pow_left₀ hc.le (hv γ.val hc (right_ne_zero_of_mul hγ)).2 2

/-- One natural cutoff includes every nonzero term, simultaneously. -/
theorem cutoff_eventually_eq (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    ∀ᶠ N : ℕ in atTop, (∑' γ : modulusSet q 1 (TwoCusps.chart q w),
      if γ.val ≤ (N : ℝ) then summand q w b h n f γ else 0) =
        kloostermanSide q 1 (TwoCusps.chart q w) h (signed b n) f := by
  obtain ⟨R, hR⟩ := ((finite_support q w b hh hn hf).image Subtype.val).bddAbove
  obtain ⟨M, hM⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop M] with N hN
  unfold kloostermanSide
  refine tsum_congr fun γ => ?_
  change (if γ.val ≤ (N : ℝ) then summand q w b h n f γ else 0) = summand q w b h n f γ
  by_cases hz : summand q w b h n f γ = 0
  · simp only [hz, ite_self]
  · exact ite_eq_left ((hR (Set.mem_image_of_mem Subtype.val hz)).trans
      (hM.le.trans (Nat.cast_le.mpr hN)))

/-- Cut off the actual real modulus in either chart and for either sign. -/
theorem tendsto_cutoff (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (fun N : ℕ => ∑' γ : modulusSet q 1 (TwoCusps.chart q w),
      if γ.val ≤ (N : ℝ) then
        ((1 / γ.val : ℝ) : ℂ) * kloostermanSum q 1 (TwoCusps.chart q w) h (signed b n) γ.val *
          f (4 * Real.pi * Real.sqrt |((h : ℤ) : ℝ) * (signed b n : ℝ)| / γ.val)
      else 0) atTop (𝓝 (kloostermanSide q 1 (TwoCusps.chart q w) h (signed b n) f)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [cutoff_eventually_eq q w b hh hn hf] with N e using e.symm

#print axioms tendsto_cutoff

end P04
end R18
end GoldbachBelowTwo.Hydra051.Independent
