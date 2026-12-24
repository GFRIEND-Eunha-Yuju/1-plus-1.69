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

namespace Cell25

variable {F : ℝ → ℂ} {M a b T : ℝ}

private lemma zero_off_support_set {s : Set ℝ} (hs : Function.support F ⊆ s)
    (u : ℝ) (hu : u ∉ s) : ‖F u‖ ^ 2 / u = 0 := by
  have hz : F u = 0 := by
    by_contra h
    exact hu (hs (Function.mem_support.mpr h))
  simp [hz]

/-- A test function has finite weighted square integral on the positive ray. -/
theorem integrableOn_norm_sq_div (hF : FoldPairs.test F) :
    IntegrableOn (fun u : ℝ => ‖F u‖ ^ 2 / u) (Ioi (0 : ℝ)) := by
  have hc : ContinuousOn (fun u : ℝ => ‖F u‖ ^ 2 / u) (tsupport F) :=
    (hF.1.continuous.norm.pow 2).continuousOn.div continuousOn_id
      (fun u hu => (show 0 < u from hF.2.2 hu).ne')
  have hi : IntegrableOn (fun u : ℝ => ‖F u‖ ^ 2 / u) (tsupport F) :=
    hc.integrableOn_compact hF.2.1
  exact (hi.integrable_of_forall_notMem_eq_zero
    (zero_off_support_set (subset_tsupport F))).integrableOn

/-- The weighted square integral over a dilated positive band is independent
of the scale in its upper bound. -/
theorem integral_norm_sq_div_le (hF : FoldPairs.test F) (hM : 0 ≤ M)
    (hbound : ∀ u, ‖F u‖ ≤ M) (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T)
    (hs : Function.support F ⊆ Icc (a * T) (b * T)) :
    (∫ u in Ioi (0 : ℝ), ‖F u‖ ^ 2 / u) ≤ Real.log (b / a) * M ^ 2 := by
  have haT := mul_pos ha hT
  have habT := mul_le_mul_of_nonneg_right hab hT.le
  have hsub : Icc (a * T) (b * T) ⊆ Ioi (0 : ℝ) :=
    fun _ hu => haT.trans_le hu.1
  have hi := (integrableOn_norm_sq_div hF).mono_set hsub
  have hc : ContinuousOn (fun u : ℝ => (1 / u) * M ^ 2) (Icc (a * T) (b * T)) :=
    (continuousOn_const.div continuousOn_id
      (fun u (hu : u ∈ Icc (a * T) (b * T)) => (haT.trans_le hu.1).ne')).mul continuousOn_const
  have hj : IntegrableOn (fun u : ℝ => (1 / u) * M ^ 2) (Icc (a * T) (b * T)) :=
    hc.integrableOn_compact isCompact_Icc
  calc
    _ = ∫ u : ℝ, ‖F u‖ ^ 2 / u :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (zero_off_support_set (hs.trans hsub))
    _ = ∫ u in Icc (a * T) (b * T), ‖F u‖ ^ 2 / u :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (zero_off_support_set hs)).symm
    _ ≤ ∫ u in Icc (a * T) (b * T), (1 / u) * M ^ 2 := by
      refine setIntegral_mono_on hi hj measurableSet_Icc ?_
      intro u hu
      rw [div_mul_eq_mul_div, one_mul]
      apply div_le_div_of_nonneg_right _ (haT.trans_le hu.1).le
      rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM]
      exact hbound u
    _ = Real.log (b / a) * M ^ 2 := by
      rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le habT, integral_one_div_of_pos haT (haT.trans_le habT),
        mul_div_mul_right b a hT.ne']

#print axioms zero_off_support_set
#print axioms integrableOn_norm_sq_div
#print axioms integral_norm_sq_div_le

end Cell25
end R21
end GoldbachBelowTwo.Hydra051.Independent
