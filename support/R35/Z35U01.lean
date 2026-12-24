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
namespace Lemma01
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A lower bound on the second derivative bounds the midpoint difference. -/
theorem quadratic {f g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (h : ∀ x, HasDerivAt f (g x) x)
    (d : ∀ x ∈ Icc a b, ∃ r, HasDerivAt g r x ∧ c ≤ r) :
    c * (b - a) ^ 2 ≤ 4 * (f a + f b - 2 * f ((a + b) / 2)) := by
  let F : ℝ → ℝ := fun x ↦ f x - c * x ^ 2 / 2
  have hF (x : ℝ) : HasDerivAt F (g x - c * x) x := by
    have hq : HasDerivAt (fun y : ℝ ↦ c * y ^ 2 / 2) (c * x) x := by
      convert (((hasDerivAt_id' x).fun_pow 2).const_mul c).div_const 2 using 1
      norm_num
      ring
    exact (h x).sub hq
  have hF' : deriv F = fun x ↦ g x - c * x := funext fun x ↦ (hF x).deriv
  have hF'' (x : ℝ) (hx : x ∈ interior (Icc a b)) :
      ∃ s, HasDerivAt (deriv F) s x ∧ 0 ≤ s := by
    obtain ⟨r, hr, hcr⟩ := d x (interior_subset hx)
    refine ⟨r - c, ?_, sub_nonneg.mpr hcr⟩
    rw [hF']
    exact hr.sub (by simpa only [mul_one] using (hasDerivAt_id' x).const_mul c :
      HasDerivAt (fun y : ℝ ↦ c * y) c x)
  have hconv : ConvexOn ℝ (Icc a b) F := by
    apply convexOn_of_deriv2_nonneg (convex_Icc a b)
    · exact fun x _ ↦ (hF x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (hF x).differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨s, hs, _⟩ := hF'' x hx
      exact hs.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨s, hs, hs0⟩ := hF'' x hx
      change 0 ≤ deriv (deriv F) x
      exact hs.deriv.symm ▸ hs0
  have hj := hconv.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hj
  rw [show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring] at hj
  dsimp only [F] at hj
  linear_combination 8 * hj

#print axioms quadratic

end Lemma01
end R35
end GoldbachBelowTwo.Hydra051.Independent
