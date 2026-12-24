import Phase21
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
namespace Range21
open Phase21
def domain (b : ℝ) : Set Phase21.E :=
  Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (b*Real.exp 1) ×ˢ
    Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (Real.sqrt (b*Real.exp 1))

theorem compact (b : ℝ) : IsCompact (domain b) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem ypos (k : ℤ) : 0 < Phase21.scale k := Real.exp_pos _
theorem yle (k : ℤ) : Phase21.scale k ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))

theorem membership {k : ℤ} {b u : ℝ} (hu : 0 ≤ u) (he : u ≤ b / Real.exp ((k:ℝ)-1)) :
    Phase21.par k u ∈ domain b := by
  have hu' : u * Real.exp k ≤ b * Real.exp 1 := by
    have h := (le_div_iff₀ (Real.exp_pos _)).mp he
    rw [Real.exp_sub,← mul_div_assoc] at h
    exact (div_le_iff₀ (Real.exp_pos _)).mp h
  have y₁ : Phase21.scale k * u ≤ b * Real.exp 1 := by
    refine le_trans ?_ hu'
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [neg_le_abs (k:ℝ)])) hu
  have y₂ : Phase21.scale k * Real.exp k ≤ 1 := by
    rw [Phase21.scale,← Real.exp_add,Real.exp_le_one_iff]
    linarith [le_abs_self (k:ℝ)]
  exact ⟨⟨(ypos k).le,yle k⟩,⟨mul_nonneg (ypos k).le hu,y₁⟩,
    ⟨(mul_pos (ypos k) (Real.exp_pos _)).le,y₂⟩,Real.sqrt_nonneg _,Real.sqrt_le_sqrt hu'⟩

theorem decay_of_bound {s c M a x : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hw : c ≤ s^6 * (1 + |x|^6)) (ha : 0 ≤ a)
    (h : (1 + |x|^6) * (s^3 * a) ≤ M) : a ≤ M / c * s^3 := by
  have w := mul_le_mul_of_nonneg_right hw ha
  have m := mul_le_mul_of_nonneg_left h (show 0 ≤ s^3 by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [w,m]
#print axioms membership
#print axioms decay_of_bound
end Range21
end R21
end GoldbachBelowTwo.Hydra051.Independent
