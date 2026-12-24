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
namespace R24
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
namespace Unit09

private theorem eta_bounds {t : ℝ} (ht : N12.η t ≠ 0) : -1 < t ∧ t < 1 :=
  ⟨lt_of_not_ge (fun h => ht (N12.η_zero (Or.inl h))),
   lt_of_not_ge (fun h => ht (N12.η_zero (Or.inr h)))⟩

/-- The two nonzero cutoff factors confine the positive trace variable to a fixed interval. -/
theorem trace_w_mem_Icc {x w s : ℝ} (hx : 0 < x) (hw : 0 < w)
    (hs : N12.η s ≠ 0)
    (hu : N12.η ((1/2 : ℝ) * Real.log
      (w / Jacobian19.lower (x / Real.sqrt (1+s^2)) w)) ≠ 0) :
    w ∈ Icc (x / (4 * Real.exp 1)) (x * Real.exp 1) := by
  obtain ⟨hs₁, hs₂⟩ := eta_bounds hs
  have hsq : s ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs₁.le) (sub_nonneg.mpr hs₂.le)]
  let d := Real.sqrt (1 + s ^ 2)
  have hd : 0 < d := by unfold d; positivity
  have hd₂ : d ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hdlo : 1 ≤ d := by nlinarith only [hd, hd₂, sq_nonneg s]
  have hdhi : d ≤ 2 := by nlinarith only [hd, hd₂, hsq]
  let r := x / d
  have hr : 0 < r := div_pos hx hd
  have hrlo : x / 2 ≤ r :=
    div_le_div_of_nonneg_left hx.le hd hdhi
  have hrhi : r ≤ x := (div_le_iff₀ hd).mpr (by nlinarith only [hx, hdlo])
  have heq : (1/2 : ℝ) * Real.log (w / Jacobian19.lower r w) =
      Real.log (2 * w / r) := by
    have hratio : w / Jacobian19.lower r w = (2 * w / r) ^ 2 := by
      unfold Jacobian19.lower
      field_simp
      ring
    rw [hratio, Real.log_pow]
    ring
  change N12.η ((1/2 : ℝ) * Real.log (w / Jacobian19.lower r w)) ≠ 0 at hu
  rw [heq] at hu
  obtain ⟨hu₁, hu₂⟩ := eta_bounds hu
  have hp : 0 < 2 * w / r := by positivity
  have hlo := Real.exp_le_exp.mpr hu₁.le
  have hhi := Real.exp_le_exp.mpr hu₂.le
  rw [Real.exp_log hp, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hr] at hlo
  rw [Real.exp_log hp, div_le_iff₀ hr] at hhi
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, ?_⟩
  · linarith only [hrlo, hlo]
  · linarith only [hw, hhi, mul_le_mul_of_nonneg_left hrhi (Real.exp_pos 1).le]

#print axioms trace_w_mem_Icc

end Unit09
end R24
end GoldbachBelowTwo.Hydra051.Independent
