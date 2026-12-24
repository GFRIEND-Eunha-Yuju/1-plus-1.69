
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
namespace R20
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
namespace Angle20
open Real
/-- A height-dependent test in the angular coordinate, cut away from the
missing point of the Cayley chart. -/
def liftAngle (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  if |t| < 1/2 then F (Real.tan (Real.pi*t)) else 0

theorem vanish (F : ℝ → ℂ) {t : ℝ} (h : 1/2 ≤ |t|) :
    liftAngle F t = 0 := ite_eq_right (not_lt.mpr h)

theorem quarter (F : ℝ → ℂ) (hz : ∀ s, s ≤ -1 ∨ 1 ≤ s → F s = 0)
    {t : ℝ} (h : 1/4 ≤ |t|) : liftAngle F t = 0 := by
  by_cases k : |t| < 1/2
  · rw [liftAngle,ite_eq_left k]
    apply hz
    have p := Real.pi_pos
    obtain ⟨a,b⟩ := abs_lt.mp k
    have i : Real.pi*t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
      ⟨by nlinarith,by nlinarith⟩
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h
      right
      rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith,by linarith⟩ i (by nlinarith)
    · rw [abs_of_nonpos ht] at h
      left
      rw [← Real.tan_pi_div_four,← Real.tan_neg]
      exact Real.strictMonoOn_tan.monotoneOn i ⟨by linarith,by linarith⟩ (by nlinarith)
  exact vanish F (le_of_not_gt k)

theorem smooth (F : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hz : ∀ s, s ≤ -1 ∨ 1 ≤ s → F s = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (liftAngle F) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : |t| < 1/2
  · have ev : liftAngle F =ᶠ[𝓝 t] (fun v => F (Real.tan (Real.pi*v))) := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with x hx
      exact ite_eq_left hx
    have hcos : 0 < Real.cos (Real.pi*t) := by
      apply Real.cos_pos_of_mem_Ioo
      obtain ⟨a,b⟩ := abs_lt.mp ht
      have p := Real.pi_pos
      exact ⟨by nlinarith,by nlinarith⟩
    have ht' : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : ℝ => Real.tan (Real.pi*v)) t := by
      simp_rw [Real.tan_eq_sin_div_cos]
      exact ContDiffAt.div (by fun_prop) (by fun_prop) hcos.ne'
    exact (hf.contDiffAt.comp t ht').congr_of_eventuallyEq ev
  · have k : 1/4 < |t| := by linarith
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds k)] with x hx
    exact quarter F hz (le_of_lt hx)

theorem value (F : ℝ → ℂ) (s : ℝ) :
    liftAngle F (Real.arctan s / Real.pi) = F s := by
  have p := Real.pi_pos
  have h : |Real.arctan s / Real.pi| < 1/2 := by
    rw [abs_div,abs_of_pos p,div_lt_iff₀ p]
    exact abs_lt.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan s],
      by linarith [Real.arctan_lt_pi_div_two s]⟩
  rw [liftAngle,ite_eq_left h,mul_div_cancel₀ _ p.ne',Real.tan_arctan]

#print axioms value
#print axioms smooth
end Angle20
end R20
end GoldbachBelowTwo.Hydra051.Independent
