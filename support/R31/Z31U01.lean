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
namespace R31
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
namespace Lemma01

/-- Along the vertical spectral line, a pole of order `k` has leading coefficient
scaled by the inverse of `I ^ k`. All other germs are bounded from the right. -/
lemma dichotomy (f : ℂ → ℂ) (hf : MeromorphicAt f (spectral 0)) :
    (∃ B : ℝ, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖f (spectral t)‖ ≤ B) ∨
    ∃ k : ℕ, 0 < k ∧ ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun t : ℝ => (t : ℂ) ^ k * f (spectral t)) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  have hd (t : ℝ) : spectral t - spectral 0 = (t : ℂ) * Complex.I := by
    simp only [spectral, Complex.ofReal_zero, zero_mul, add_zero, add_sub_cancel_left]
  have hs : Continuous spectral := by unfold spectral; fun_prop
  have hs0 : Tendsto spectral (𝓝[>] (0 : ℝ)) (𝓝 (spectral 0)) :=
    (hs.tendsto 0).mono_left nhdsWithin_le_nhds
  have hp : Tendsto spectral (𝓝[>] (0 : ℝ)) (𝓝[≠] (spectral 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change spectral t ≠ spectral 0
    rw [← sub_ne_zero, hd]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from ht))) Complex.I_ne_zero
  rcases le_or_gt 0 (meromorphicOrderAt f (spectral 0)) with ho | ho
  · left
    obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf ho
    refine ⟨‖c‖ + 1, ?_⟩
    exact ((hc.comp hp).norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))).mono
      (fun _ h => le_of_lt h)
  · right
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ho.ne_top
    have hmneg : m < 0 := by simpa [← hm] using ho
    obtain ⟨g, hg, hg0, heq⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hm.symm
    let k := (-m).toNat
    have hk : 0 < k := by omega
    have hm' : m = -(k : ℤ) := by omega
    refine ⟨k, hk, (Complex.I ^ k)⁻¹ * g (spectral 0),
      mul_ne_zero (inv_ne_zero (pow_ne_zero _ Complex.I_ne_zero)) hg0, ?_⟩
    have hlim : Tendsto (fun t : ℝ => (Complex.I ^ k)⁻¹ * g (spectral t))
        (𝓝[>] (0 : ℝ)) (𝓝 ((Complex.I ^ k)⁻¹ * g (spectral 0))) :=
      tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp hs0)
    apply hlim.congr'
    filter_upwards [hp.eventually heq, self_mem_nhdsWithin] with t hft ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from ht))
    rw [hft, smul_eq_mul, hd, hm', zpow_neg, zpow_natCast, mul_pow, mul_inv,
      ← mul_assoc ((t : ℂ) ^ k), ← mul_assoc ((t : ℂ) ^ k),
      mul_inv_cancel₀ (pow_ne_zero k ht0), one_mul]

#print axioms dichotomy

end Lemma01
end R31
end GoldbachBelowTwo.Hydra051.Independent
