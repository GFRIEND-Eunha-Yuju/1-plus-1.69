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
namespace Unit11

/-- For fixed positive parameters the trace is continuous and vanishes outside [-y, y]. -/
theorem compact (g : ℝ → ℂ) {x w y : ℝ} (hx : 0 < x) (hw : 0 < w) (hy : 0 < y) :
    let f := fun t : ℝ ↦ N12.η ((1 / 2 : ℝ) * Real.log
      (w / Jacobian19.lower (x / Real.sqrt (1 + (t / y)^2)) w)) * (N12.η (t / y) * g x)
    Continuous f ∧ HasCompactSupport f := by
  dsimp only
  constructor
  · have hη := N12.smooth_η.continuous
    have ht : Continuous (fun t : ℝ ↦ t / y) := continuous_id.div_const y
    have hs : Continuous (fun t : ℝ ↦ Real.sqrt (1 + (t / y)^2)) :=
      (continuous_const.add (ht.pow 2)).sqrt
    have hr : Continuous (fun t : ℝ ↦ x / Real.sqrt (1 + (t / y)^2)) :=
      continuous_const.div hs (fun t ↦ by positivity)
    have hd : Continuous (fun t : ℝ ↦ Jacobian19.lower (x / Real.sqrt (1 + (t / y)^2)) w) :=
      (hr.pow 2).div_const (4 * w)
    have hp (t : ℝ) : 0 < Jacobian19.lower (x / Real.sqrt (1 + (t / y)^2)) w := by
      unfold Jacobian19.lower
      positivity
    have hlog := ((continuous_const (y := w)).div hd (fun t ↦ (hp t).ne')).log
      (fun t ↦ (div_pos hw (hp t)).ne')
    exact (hη.comp ((continuous_const (y := (1 / 2 : ℝ))).mul hlog)).mul
      ((hη.comp ht).mul (continuous_const (y := g x)))
  · refine HasCompactSupport.intro (isCompact_Icc (a := -y) (b := y)) ?_
    intro t ht
    have hz : N12.η (t / y) = 0 := by
      apply N12.η_zero
      rw [div_le_iff₀ hy, le_div_iff₀ hy, neg_one_mul, one_mul]
      by_cases h : t ≤ -y
      · exact Or.inl h
      · exact Or.inr (le_of_not_ge fun h' ↦ ht ⟨le_of_not_ge h, h'⟩)
    simp only [hz, zero_mul, mul_zero]

#print axioms compact

end Unit11
end R24
end GoldbachBelowTwo.Hydra051.Independent
