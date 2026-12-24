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

namespace Cell02

/-- Complex lift of the radius-(1,2) cutoff from `EKTest`. -/
def χ (s : ℝ) : ℂ := (EKTest.χ s : ℂ)

theorem χ_smooth : ContDiff ℝ ∞ χ :=
  Complex.ofRealCLM.contDiff.comp EKTest.χ_smooth

theorem χ_eq_one {s : ℝ} (hs : |s| ≤ 1) : χ s = 1 := by
  rw [χ, EKTest.χ_eq_one hs, Complex.ofReal_one]

theorem χ_eq_zero {s : ℝ} (hs : 2 ≤ |s|) : χ s = 0 := by
  rw [χ, EKTest.χ_eq_zero hs, Complex.ofReal_zero]

theorem norm_χ_le (s : ℝ) : ‖χ s‖ ≤ 1 := by
  rw [χ, Complex.norm_of_nonneg (EKTest.χ_mem s).1]
  exact (EKTest.χ_mem s).2

/-- The localized Fourier mode in log coordinates, extended by zero. -/
def H (k l : ℤ) (w : ℝ) : ℂ :=
  if 0 < w then
    χ (Real.log w - k) *
      Complex.exp (((2 * Real.pi * (l : ℝ) * ((Real.log w - k) / 4) : ℝ) : ℂ) * Complex.I)
  else 0

theorem H_pos (k l : ℤ) {w : ℝ} (hw : 0 < w) :
    H k l w = χ (Real.log w - k) *
      Complex.exp (((2 * Real.pi * (l : ℝ) * ((Real.log w - k) / 4) : ℝ) : ℂ) * Complex.I) :=
  ite_eq_left hw

theorem H_nonpos (k l : ℤ) {w : ℝ} (hw : w ≤ 0) : H k l w = 0 :=
  ite_eq_right hw.not_gt

theorem norm_H_le (k l : ℤ) (w : ℝ) : ‖H k l w‖ ≤ 1 := by
  by_cases hw : 0 < w
  · rw [H_pos k l hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact norm_χ_le _
  · rw [H_nonpos k l (le_of_not_gt hw), norm_zero]
    exact zero_le_one

theorem support_H (k l : ℤ) : Function.support (H k l) ⊆
    Ioo (Real.exp ((k : ℝ) - 2)) (Real.exp ((k : ℝ) + 2)) := by
  intro w hw
  change H k l w ≠ 0 at hw
  have hp : 0 < w := lt_of_not_ge fun h ↦ hw (H_nonpos k l h)
  have hs : |Real.log w - k| < 2 := by
    by_contra! h
    exact hw (by rw [H_pos k l hp, χ_eq_zero h, zero_mul])
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hs
  exact ⟨(Real.lt_log_iff_exp_lt hp).mp (by linarith only [hlo]),
    (Real.log_lt_iff_lt_exp hp).mp (by linarith only [hhi])⟩

theorem H_eq_zero (k l : ℤ) {w : ℝ}
    (hw : w ∉ Icc (Real.exp ((k : ℝ) - 2)) (Real.exp ((k : ℝ) + 2))) : H k l w = 0 :=
  Classical.byContradiction fun h ↦ hw (Ioo_subset_Icc_self (support_H k l h))

theorem tsupport_H (k l : ℤ) : tsupport (H k l) ⊆
    Icc (Real.exp ((k : ℝ) - 2)) (Real.exp ((k : ℝ) + 2)) :=
  closure_minimal ((support_H k l).trans Ioo_subset_Icc_self) isClosed_Icc

theorem tsupport_H_pos (k l : ℤ) : tsupport (H k l) ⊆ Ioi 0 :=
  fun _ hw ↦ (Real.exp_pos _).trans_le (tsupport_H k l hw).1

theorem H_smooth (k l : ℤ) : ContDiff ℝ ∞ (H k l) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : 0 < w
  · have hs : ContDiffAt ℝ ∞ (fun y : ℝ ↦ Real.log y - k) w :=
      (Real.contDiffAt_log.mpr hw.ne').sub contDiffAt_const
    have ha : ContDiffAt ℝ ∞
        (fun y : ℝ ↦ 2 * Real.pi * (l : ℝ) * ((Real.log y - k) / 4)) w :=
      contDiffAt_const.mul (hs.div_const 4)
    have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp w ha
    apply ((χ_smooth.contDiffAt.comp w hs).mul
      ((hc.mul (contDiffAt_const (c := Complex.I))).cexp)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hw] with y hy using H_pos k l hy
  · have ht : w ∉ tsupport (H k l) := fun h ↦ hw (tsupport_H_pos k l h)
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp ht)

theorem test_H (k l : ℤ) : FoldPairs.test (H k l) :=
  ⟨H_smooth k l, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_H k l),
    tsupport_H_pos k l⟩

#print axioms χ_smooth
#print axioms χ_eq_one
#print axioms χ_eq_zero
#print axioms norm_χ_le
#print axioms H_pos
#print axioms H_nonpos
#print axioms norm_H_le
#print axioms support_H
#print axioms H_eq_zero
#print axioms tsupport_H
#print axioms tsupport_H_pos
#print axioms H_smooth
#print axioms test_H

end Cell02
end R21
end GoldbachBelowTwo.Hydra051.Independent
