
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
namespace Kernel20
/-- Whole-line integrand, with an arbitrary complex order. -/
def E (ν : ℂ) (x t : ℝ) : ℂ := Complex.exp (-(x:ℂ) * Real.cosh t + ν*t)

def wave (d v : ℝ) : ℂ := Complex.exp (Complex.I * d * Real.sinh v)

def oscillatory (ν : ℂ) (r d : ℝ) (z : ℝ × ℝ) : ℂ :=
  wave d z.2 * E (2*ν) (r * Real.cosh z.2) z.1

def products (ν : ℂ) (u w : ℝ) (z : ℝ × ℝ) : ℂ :=
  E ν u (z.1+z.2) * E ν w (z.1-z.2)

theorem wave_norm (d v : ℝ) : ‖wave d v‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem exp_norm (ν : ℂ) (x t : ℝ) :
    ‖E ν x t‖ = Real.exp (-x * Real.cosh t + ν.re * t) := by
  simp [E, Complex.norm_exp]

theorem major (ν : ℂ) {r : ℝ} (hr : 0 < r) (d : ℝ) (z : ℝ × ℝ) :
    ‖oscillatory ν r d z‖ ≤
      ‖E (2*ν) (r/2) z.1 * E 0 (r/2) z.2‖ := by
  rw [oscillatory,norm_mul,wave_norm,one_mul,norm_mul,exp_norm,exp_norm,exp_norm,
    ← Real.exp_add,Real.exp_le_exp]
  have a := Real.one_le_cosh z.1
  have b := Real.one_le_cosh z.2
  rw [Complex.zero_re]
  nlinarith [mul_nonneg hr.le (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)),
    mul_nonneg hr.le (sub_nonneg.mpr a),mul_nonneg hr.le (sub_nonneg.mpr b)]

theorem separated (ν : ℂ) (u w h v : ℝ) :
    products ν u w (h,v) = Complex.exp (2*ν*h) *
      Complex.exp (-(u * Real.cosh (h+v) + w * Real.cosh (h-v) : ℝ) : ℂ) := by
  simp only [products,E,← Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  congr 1
  ring

theorem phase (ν : ℂ) (r d h v : ℝ) :
    oscillatory ν r d (h,v) = Complex.exp (2*ν*h) *
      Complex.exp (-((r * Real.cosh h:ℝ):ℂ) * Real.cosh v + Complex.I*d*Real.sinh v) := by
  simp only [oscillatory,E,wave,← Complex.exp_add,Complex.ofReal_mul]
  congr 1
  ring

theorem integrable (ν : ℂ) {r : ℝ} (hr : 0 < r) (d : ℝ)
    (e : ∀ (a : ℂ) (x : ℝ), 0 < x → Integrable (E a x)) :
    Integrable (oscillatory ν r d) := by
  have b := (e (2*ν) _ (half_pos hr)).mul_prod (e 0 _ (half_pos hr))
  have c : Continuous (oscillatory ν r d) := by unfold oscillatory wave E; fun_prop
  have i : Integrable (fun z : ℝ × ℝ => E (2*ν) (r/2) z.1 * E 0 (r/2) z.2) := b
  exact i.mono c.aestronglyMeasurable (Eventually.of_forall (major ν hr d))

#print axioms integrable
#print axioms separated
#print axioms phase
end Kernel20
end R20
end GoldbachBelowTwo.Hydra051.Independent
