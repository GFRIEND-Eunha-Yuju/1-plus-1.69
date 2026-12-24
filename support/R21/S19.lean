import S08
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
namespace R21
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
namespace Cell19
open R18.ClassicalTrace

variable {q : ℕ} [NeZero q] (A : Frame q true) (h n : ℕ) (P : ℂ → ℂ)

/-- One discrete summand of the mixed Fourier cutoff. -/
def discTerm (i : ℕ) : ℂ :=
  conj (2 * (Real.sqrt h : ℂ) * A.left i h) *
    (2 * (Real.sqrt n : ℂ) * A.right i (Kuz.signed true n)) * P (A.t i)

/-- The same unweighted absolute mass controls both the mixed cutoff and the
continuous mass on every symmetric truncation. -/
theorem cutoff_bounds {C : ℝ}
    (hd : Summable fun i ↦ ‖discTerm A h n P i‖)
    (hc : Integrable (Cell08.cutoffIntegrand A h n P))
    (hC : (∑' i, ‖discTerm A h n P i‖) +
      (∫ t : ℝ, ‖Cell08.cutoffIntegrand A h n P t‖) ≤ C) :
    ∀ N : ℕ, ‖Fourier20.cutoff A h n P N‖ ≤ C ∧
      (∫ t in Icc (-(N : ℝ)) N, ‖Cell08.cutoffIntegrand A h n P t‖) ≤ C := by
  intro N
  have hmass : (∫ t in Icc (-(N : ℝ)) N, ‖Cell08.cutoffIntegrand A h n P t‖) ≤
      ∫ t : ℝ, ‖Cell08.cutoffIntegrand A h n P t‖ :=
    setIntegral_le_integral hc.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hsum : ‖∑ i ∈ Finset.range N, discTerm A h n P i‖ ≤ ∑' i, ‖discTerm A h n P i‖ :=
    (norm_sum_le _ _).trans (hd.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
  have hscale : ‖(1 / (4 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, div_le_iff₀ (by positivity)]
    linarith [Real.two_le_pi]
  have hint : ‖(1 / (4 * Real.pi) : ℂ) *
      ∫ t in -(N : ℝ)..(N : ℝ), Cell08.cutoffIntegrand A h n P t‖ ≤
      ∫ t : ℝ, ‖Cell08.cutoffIntegrand A h n P t‖ := by
    rw [intervalIntegral.integral_of_le (neg_le_self (Nat.cast_nonneg N)),
      ← integral_Icc_eq_integral_Ioc, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hscale).trans
      ((norm_integral_le_integral_norm _).trans hmass)
  constructor
  · exact (norm_add_le _ _).trans ((add_le_add hsum hint).trans hC)
  · exact hmass.trans ((le_add_of_nonneg_left (tsum_nonneg fun _ ↦ norm_nonneg _)).trans hC)

/-- Absolute summability and integrability give the full mixed pairing. -/
theorem tendsto_cutoff
    (hd : Summable fun i ↦ ‖discTerm A h n P i‖)
    (hc : Integrable (Cell08.cutoffIntegrand A h n P)) :
    Tendsto (Fourier20.cutoff A h n P) atTop
      (𝓝 ((∑' i, discTerm A h n P i) +
        (1 / (4 * Real.pi) : ℂ) * ∫ t : ℝ, Cell08.cutoffIntegrand A h n P t)) := by
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := intervalIntegral_tendsto_integral hc (tendsto_neg_atTop_atBot.comp ht) ht
  exact hd.of_norm.hasSum.tendsto_sum_nat.add (hi.const_mul (1 / (4 * Real.pi) : ℂ))

#print axioms cutoff_bounds
#print axioms tendsto_cutoff
end Cell19
end R21
end GoldbachBelowTwo.Hydra051.Independent
