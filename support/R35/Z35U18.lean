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
namespace R35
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
namespace Lemma18
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The Mellin integral on the upper ray is bounded by the inverse-square majorant. -/
theorem mellin {F : ℝ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ t : ℝ, 1 ≤ t → ‖F t‖ ≤ C * t⁻¹ ^ 2) {s : ℂ} (hs : s.re ≤ 1) :
    ‖∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * F t‖ ≤ C := by
  have hexp : (-2 : ℝ) < -1 := by norm_num
  calc
    _ ≤ ∫ t in Ioi (1 : ℝ), C * t ^ (-2 : ℝ) := by
      refine norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall ?_)
      intro t ht
      have ht1 : 1 ≤ t := (mem_Ioi.mp ht).le
      have ht0 : 0 < t := zero_lt_one.trans_le ht1
      have hw : ‖(t : ℂ) ^ (s - 1)‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (sub_nonpos.mpr hs)
      rw [norm_mul, Real.rpow_neg ht0.le, Real.rpow_two, ← inv_pow]
      exact (mul_le_mul_of_nonneg_left (h t ht1) (norm_nonneg _)).trans
        (mul_le_of_le_one_left (mul_nonneg hc (sq_nonneg _)) hw)
    _ = C := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
      norm_num

#print axioms mellin

end Lemma18
end R35
end GoldbachBelowTwo.Hydra051.Independent
