import SeedR33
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
namespace R33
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
namespace ContinueR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open SeedR33
set_option maxHeartbeats 620000
theorem extend {J : Incident q} (h : Seed J) (j l : J.ι) (y : ℝ) (hy : 0 < y)
    (s : ℂ) (hD : Packet60.D q s ≠ 0) :
    val J j l y s = delta j l * powY y s + (val J j l 0 s - delta j l) * powY y (1 - s) := by
  let R : ℂ → ℂ := fun w =>
    delta j l * powY y w * Packet60.D q w +
      (num J j l 0 w - delta j l * Packet60.D q w) * powY y (1-w)
  have hr : Differentiable ℂ R := by
    have hp : Differentiable ℂ (powY y) :=
      (differentiable_id.const_mul _).cexp
    have hn : Differentiable ℂ (fun w => powY y (1-w)) :=
      hp.comp (differentiable_const _ |>.sub differentiable_id)
    exact ((hp.const_mul _).mul (Packet60.entire_D q)).add
      (((entire J j l 0).sub ((Packet60.entire_D q).const_mul _)).mul hn)
  have e : num J j l y = R := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (2 : ℂ))
      (fun w _ ↦ (entire J j l y).analyticAt w) (fun w _ ↦ hr.analyticAt w) ?_
    have hU : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hU.mem_nhds (show 1 < (2 : ℂ).re by norm_num)] with w hw
    have a := h j l y hy ⟨w,hw⟩
    rw [← half, ← half] at a
    have hd := Packet60.D_ne q hw
    simp only [val] at a
    dsimp only [R]
    field_simp [hd] at a
    linear_combination a
  unfold val
  rw [e]
  dsimp only [R]
  field_simp [hD]

theorem mean_eq {J : Incident q} (h : Seed J) (j l : J.ι) (y t : ℝ) (hy : 0 < y) :
    ExplicitR33.mean J j l y t = PlaneR32.wave0 (ExplicitR33.coeff J) j l t y := by
  have a := extend h j l y hy (spectral t) (Regular60.denominator q t)
  rw [axis_val,axis_val,(pow_axis y t).1,(pow_axis y t).2] at a
  rw [a]
  unfold PlaneR32.wave0 PlaneR32.value ExplicitR33.coeff
  ring
#print axioms extend
#print axioms mean_eq
end ContinueR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
