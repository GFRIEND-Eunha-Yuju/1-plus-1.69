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

namespace R27

/-- Angular coordinate in turns on the open interval (-1/2, 1/2). -/
def angle (s : ℝ) : ℝ := Real.arctan s / Real.pi

/-- Cayley transform of a real parameter. -/
def cayley (s : ℝ) : ℂ := ((s : ℂ) - Complex.I) / ((s : ℂ) + Complex.I)

theorem abs_angle_lt_half (s : ℝ) : |angle s| < 1 / 2 := by
  rw [angle, abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos,
    show 1 / 2 * Real.pi = Real.pi / 2 by ring, abs_lt]
  exact Real.arctan_mem_Ioo s

private theorem cayley_phase (s : ℝ) :
    (-1 : ℂ) * cayley s = Complex.exp
      ((Real.arctan s : ℂ) * Complex.I - (-(Real.arctan s : ℂ)) * Complex.I) := by
  have hd : (s : ℂ) + Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  have hs : Real.sin (Real.arctan s) = s * Real.cos (Real.arctan s) := by
    rw [Real.sin_arctan, Real.cos_arctan, ← mul_div_assoc, mul_one]
  rw [cayley, ← mul_div_assoc, Complex.exp_sub,
    div_eq_div_iff hd (Complex.exp_ne_zero _), Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs]
  apply Complex.ext <;> simp <;> ring

/-- Integer angular modes, including zero and negative frequencies. -/
theorem cayley_zpow_eq_exp (s : ℝ) (p : ℤ) :
    (-1 : ℂ) ^ p * cayley s ^ p =
      Complex.exp (((2 * Real.pi * (p : ℝ) * angle s : ℝ) : ℂ) * Complex.I) := by
  have h : 2 * Real.pi * (p : ℝ) * angle s = 2 * (p : ℝ) * Real.arctan s := by
    unfold angle
    field_simp [Real.pi_ne_zero]
  rw [← mul_zpow, cayley_phase, ← Complex.exp_int_mul, h]
  congr 1
  push_cast
  ring

/-- The half-turn contributes precisely the parity factor. -/
theorem exp_half_eq_neg_one_zpow (p : ℤ) :
    Complex.exp (((2 * Real.pi * (p : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) =
      (-1 : ℂ) ^ p := by
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

#print axioms abs_angle_lt_half
#print axioms cayley_zpow_eq_exp
#print axioms exp_half_eq_neg_one_zpow

end R27
end R20
end GoldbachBelowTwo.Hydra051.Independent
